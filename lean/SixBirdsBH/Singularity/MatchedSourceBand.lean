import SixBirdsBH.Singularity.MatchedSourceFronts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Replay
/-- P(y) is p_*(T-y), on the padded band in the actual chart. -/
structure Band where
  T : ℝ
  c : ℝ
  l : ℝ
  pos : 0 < l
  U : ℝ → ℝ
  D : ℝ → ℝ
  D₂ : ℝ → ℝ
  P : ℝ → ℝ
  hu : ∀ s ∈ Icc (c-l) (c+l), HasDerivAt U (D s) s
  hd : ∀ s ∈ Icc (c-l) (c+l), HasDerivAt D (D₂ s) s
  cont : ContinuousOn D₂ (Icc (c-l) (c+l))
  speed : ∀ s ∈ Icc (c-l) (c+l), 997/1000 < D s ∧ D s < 1004/1000
  back : ∀ s ∈ Icc (c-l) (c+l), P (T-U s) = s
  range : MapsTo P (Icc (T-U (c+l)) (T-U (c-l))) (Icc (c-l) (c+l))
  localInv : ∀ y ∈ Icc (T-U (c+l)) (T-U (c-l)), (U ∘ P) =ᶠ[𝓝 y] fun x => T-x
  diff : ∀ y ∈ Icc (T-U (c+l)) (T-U (c-l)), DifferentiableAt ℝ P y
end Replay

namespace Replay
namespace Band
variable (B : Band)
def a := B.T-B.U (B.c+B.l)
def b := B.T-B.U (B.c-B.l)
def u (y : ℝ) := (B.P y-B.c)/B.l
def u₁ (y : ℝ) := -1/(B.l*B.D (B.P y))
def u₂ (y : ℝ) := -B.D₂ (B.P y)/(B.l*B.D (B.P y)^3)

theorem endpoints : B.a < B.b ∧ B.u B.a = 1 ∧ B.u B.b = -1 := by
  have hp := B.pos
  have hs : B.c-B.l < B.c+B.l := by linarith
  have h := strictMonoOn_of_deriv_pos (convex_Icc (B.c-B.l) (B.c+B.l))
    (f:=B.U) (fun s h => (B.hu s h).continuousAt.continuousWithinAt) (by
      intro s h
      rw [(B.hu s (interior_subset h)).deriv]
      linarith [(B.speed s (interior_subset h)).1])
  have ha := left_mem_Icc.mpr hs.le
  have hb := right_mem_Icc.mpr hs.le
  refine ⟨sub_lt_sub_left (h ha hb hs) _,?_,?_⟩
  · rw [u,a,B.back _ hb,add_sub_cancel_left,div_self hp.ne']
  · rw [u,b,B.back _ ha]
    field_simp
    ring

theorem jets (y : ℝ) (hy : y ∈ Icc B.a B.b) :
    HasDerivAt B.u (B.u₁ y) y ∧ HasDerivAt B.u₁ (B.u₂ y) y ∧
    1000/(1004*B.l) < -B.u₁ y ∧ -B.u₁ y < 1000/(997*B.l) := by
  have hy' := B.range hy
  obtain ⟨hl,hh⟩ := B.speed _ hy'
  have hD : 0 < B.D (B.P y) := by linarith
  have hL := B.pos
  have hp := (B.diff y hy).hasDerivAt
  have hu := B.hu _ hy'
  have hf := inverse (c:=B.c) hu hp (B.localInv y hy) hl hh hL
  have h₀ : B.D (B.P y)*deriv B.P y = -1 :=
    ((hu.comp y hp).congr_of_eventuallyEq (B.localInv y hy).symm).unique
      ((hasDerivAt_id' y).const_sub B.T)
  refine ⟨hf.1,?_,by simpa only [u₁,neg_div,neg_neg] using hf.2⟩
  have hv := ((B.hd _ hy').comp y hp).const_mul B.l
  convert (hasDerivAt_const y (-1:ℝ)).div hv (by positivity) using 1
  unfold u₂
  simp only [Function.comp_apply]
  field_simp
  linear_combination -B.D₂ (B.P y)*h₀

theorem jet_cont : ContinuousOn B.u₂ (Icc B.a B.b) := by
  have hp : ContinuousOn B.P (Icc B.a B.b) :=
    fun y hy => (B.diff y hy).continuousAt.continuousWithinAt
  have hd : ContinuousOn B.D (Icc (B.c-B.l) (B.c+B.l)) :=
    fun s hs => (B.hd s hs).continuousAt.continuousWithinAt
  refine (B.cont.comp hp B.range).neg.div (continuousOn_const.mul
    ((hd.comp hp B.range).pow 3)) ?_
  intro y hy
  have h₁ := B.pos
  have h₂ : 0 < B.D (B.P y) := by linarith [(B.speed _ (B.range hy)).1]
  exact (mul_pos h₁ (pow_pos h₂ 3)).ne'

end Band
end Replay

#print axioms Replay.Band.endpoints
#print axioms Replay.Band.jets
#print axioms Replay.Band.jet_cont
end SixBirdsBH.Singularity.MatchedSource
