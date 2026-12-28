import SixBirdsBH.Singularity.MatchedSourceCalibration

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Replay
namespace Band
variable (B : Band)

def delayed : Band where
  T := B.T+800
  c := B.c
  l := B.l
  pos := B.pos
  U := fun p => B.U p+800
  D := B.D
  D₂ := B.D₂
  P := B.P
  hu p h := (B.hu p h).add_const 800
  hd := B.hd
  cont := B.cont
  speed := B.speed
  back p h := by simpa only [add_sub_add_right_eq_sub] using B.back p h
  range := by simpa only [add_sub_add_right_eq_sub] using B.range
  localInv := by
    intro y h
    simp only [add_sub_add_right_eq_sub] at h
    filter_upwards [B.localInv y h] with x hx
    change B.U (B.P x) = B.T-x at hx
    change B.U (B.P x)+800 = B.T+800-x
    rw [hx]
    ring
  diff := by simpa only [add_sub_add_right_eq_sub] using B.diff

theorem same :
    B.delayed.T = B.T+800 ∧ B.delayed.a = B.a ∧ B.delayed.b = B.b ∧
    B.delayed.u = B.u ∧ B.delayed.u₁ = B.u₁ ∧ B.delayed.u₂ = B.u₂ := by
  refine ⟨rfl,?_,?_,rfl,rfl,rfl⟩ <;> simp only [a,b,delayed,add_sub_add_right_eq_sub]

/-- Pull the outgoing optical chart back to the original material label.
The phase equation on a padded neighborhood is the release equation,
with L=M A_c. No identification at equal *unshifted* optical time. -/
theorem release (E : ℝ → ℝ) (L σ : ℝ) (hL : 0 < L)
    (phase : ∀ p ∈ Icc (B.c-B.l) (B.c+B.l), ∀ᶠ z in 𝓝 p,
      L*(B.U (E z)+65)+σ = L*(B.U z+65)+σ+800*L)
    (p : ℝ) (hp : p ∈ Icc (B.c-B.l) (B.c+B.l)) :
    (B.U ∘ E) =ᶠ[𝓝 p] B.delayed.U ∧ HasDerivAt (B.U ∘ E) (B.D p) p ∧
    B.delayed.T-B.U (E p) = B.T-B.U p ∧ B.delayed.P (B.delayed.T-B.U (E p)) = p := by
  have he : (B.U ∘ E) =ᶠ[𝓝 p] B.delayed.U := by
    filter_upwards [phase p hp] with z hz
    change B.U (E z) = B.U z+800
    apply mul_left_cancel₀ hL.ne'
    linarith
  have ht : B.delayed.T-B.U (E p) = B.T-B.U p := by
    have hc : B.U (E p) = B.U p+800 := he.eq_of_nhds
    change B.T+800-B.U (E p) = _
    rw [hc,add_sub_add_right_eq_sub]
  exact ⟨he,(B.delayed.hu p hp).congr_of_eventuallyEq he,ht,ht.symm ▸ B.back p hp⟩

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Y : Ω → ℝ} {ε : ℝ}

/-- The two physical rows have the same reflection sign and real
angular factor. Integration uses the annulus's canonical area momentum. -/
def raw (μ : Measure Ω) (Y : Ω → ℝ) (ε : ℝ) :=
  ∫ w, ∫ y in B.a..B.b,
    (ε*Y w*q B.u y)*(ε*Y w*momentumR B.u B.u₁ (B.c/B.l) y) -
    (ε*Y w*r B.u (B.c/B.l) y)*(ε*Y w*momentumQ B.u B.u₁ y) ∂MeasureTheory.volume ∂μ

theorem unit (hraw : (∫ x in (-1:ℝ)..1, cubic x ^ 2) = 151/630)
    (hY : (∫ w, Y w ^ 2 ∂μ) = 1) (he : ε^2 = 1) :
    B.raw μ Y ε = 1 := by
  obtain ⟨hl,ha,hb⟩ := B.endpoints
  have hh := oriented hraw hl.le ha hb
    (fun s h => (B.jets s h).1)
    (fun s h => (B.jets s h).2.1.continuousAt.continuousWithinAt) (B.c/B.l)
  refine Eq.trans ?_ hY
  apply integral_congr_ae
  filter_upwards with w
  have factor (a b c d : ℝ) : (ε*Y w*a)*(ε*Y w*b) - (ε*Y w*c)*(ε*Y w*d)
      = Y w^2*(a*b-c*d) := by
    calc
      _ = ε^2*(Y w^2*(a*b-c*d)) := by ring
      _ = _ := by rw [he,one_mul]
  simp only [factor,intervalIntegral.integral_const_mul,hh,mul_one]

theorem installed (hraw : (∫ x in (-1:ℝ)..1, cubic x ^ 2) = 151/630)
    (hY : (∫ w, Y w ^ 2 ∂μ) = 1) (he : ε^2 = 1)
    {φ φ' : ℝ → ℝ} (hφ : ∀ x ∈ Icc B.a B.b, HasDerivAt φ (φ' x) x)
    (ht : ContinuousOn φ' (Icc B.a B.b)) :
    ∀ A ∈ ({B,B.delayed} : Set Band), A.a = B.a ∧ A.b = B.b ∧
      A.paired (q A.u) (momentumQ A.u A.u₁)
        (fun y => -two (fun _ => scale) (fun _ => 0) (fun _ => 0) A.u A.u₁ A.u₂ y) φ φ' ∧
      A.paired (r A.u (A.c/A.l)) (momentumR A.u A.u₁ (A.c/A.l))
        (fun y => -two A.z A.z₁ A.z₂ A.u A.u₁ A.u₂ y) φ φ' ∧
      A.raw μ Y ε = 1 := by
  intro A h
  have hs : A.a = B.a ∧ A.b = B.b := by
    rcases (show A = B ∨ A = B.delayed from h) with rfl | rfl
    · exact ⟨rfl,rfl⟩
    · exact ⟨B.same.2.1,B.same.2.2.1⟩
  have h₁ := A.calibrated (φ:=φ) (φ':=φ') hraw
    (by rwa [hs.1,hs.2]) (by rwa [hs.1,hs.2])
  exact ⟨hs.1,hs.2,h₁.2.1,h₁.2.2.1,A.unit hraw hY he⟩
end Band
end Replay

#print axioms Replay.Band.same
#print axioms Replay.Band.release
#print axioms Replay.Band.unit
#print axioms Replay.Band.installed
end SixBirdsBH.Singularity.MatchedSource
