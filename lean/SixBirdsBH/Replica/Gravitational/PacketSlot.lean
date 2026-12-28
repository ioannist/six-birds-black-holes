import SixBirdsBH.Replica.Gravitational.PacketLeftClock
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A clock slot fits any prescribed signed primitive into a strictly
positive duration. Its strength is zero on both outer thirds. The
charge is uniform in the energy list and the coupling draw. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000


open CanonicalFormationBall CanonicalPacketFrame EulerRayJets Matrix
open scoped Matrix.Norms.L2Operator
namespace Realized

variable {J : Type} [Fintype J] [DecidableEq J]

def position (s h t : ℝ) := 3 * ((t-s)/h) - 1

def ramp (s h a t : ℝ) := a * Real.smoothTransition (position s h t)

theorem shape (s h a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ramp s h a) := by
  apply contDiff_const.mul
  apply Real.smoothTransition.contDiff.comp
  unfold position
  fun_prop

theorem endpoints {h : ℝ} (hh : 0 < h) (s a : ℝ) :
    ramp s h a s = 0 ∧ ramp s h a (s+h) = a := by
  simp only [ramp,position,sub_self,zero_div,mul_zero,zero_sub,add_sub_cancel_left,
    div_self hh.ne']
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num : -(1:ℝ) ≤ 0),
    Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 3*1-1)]
  simp

theorem rise (s h a t : ℝ) : HasDerivAt (ramp s h a)
    (a * (deriv Real.smoothTransition (position s h t) * (3/h))) t := by
  have hp : HasDerivAt (position s h) (3/h) t := by
    unfold position
    simpa [div_eq_mul_inv] using
      ((((hasDerivAt_id' t).sub_const s).div_const h).const_mul 3).sub_const 1
  have hh : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact ((hh.differentiable_one _).hasDerivAt.comp t hp).const_mul a

theorem off_slot {h : ℝ} (hh : 0 < h) (s a t : ℝ)
    (ht : t ≤ s ∨ s+h ≤ t) : deriv (ramp s h a) t = 0 := by
  have hc : Continuous (position s h) := by unfold position; fun_prop
  rcases ht with ht|ht
  · have hn : position s h t < 0 := by
      unfold position
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hh.le]
    have he : ramp s h a =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hn)] with u hu
      simp only [ramp,Real.smoothTransition.zero_of_nonpos (le_of_lt hu),mul_zero]
    rw [he.deriv_eq,deriv_const]
  · have ht' : 1 ≤ (t-s)/h := (le_div_iff₀ hh).mpr (by linarith)
    have hn : 1 < position s h t := by unfold position; linarith
    have he : ramp s h a =ᶠ[nhds t] fun _ => a := by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hn)] with u hu
      simp only [ramp,Real.smoothTransition.one_of_one_le (le_of_lt hu),mul_one]
    rw [he.deriv_eq,deriv_const]

theorem uniform_strength : ∃ B : ℝ, 0 < B ∧ ∀ (s a t h : ℝ), 0 < h →
    |deriv (ramp s h a) t| ≤ B * |a| / h := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    hc.continuous_deriv_one.continuousOn
  refine ⟨3*(|C|+1),by positivity,?_⟩
  intro s a t h hh
  by_cases ht : t ≤ s ∨ s+h ≤ t
  · rw [off_slot hh s a t ht,abs_zero]
    positivity
  push Not at ht
  have hz : position s h t ∈ Set.Icc (-1:ℝ) 2 := by
    have hl := div_nonneg (sub_nonneg.mpr ht.1.le) hh.le
    have hu : (t-s)/h ≤ 1 := (div_le_iff₀ hh).mpr (by linarith [ht.2])
    unfold position
    constructor <;> linarith
  have hb : |deriv Real.smoothTransition (position s h t)| ≤ |C|+1 := by
    rw [← Real.norm_eq_abs]
    exact (hC _ hz).trans (by linarith [le_abs_self C])
  rw [(rise s h a t).deriv,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)/h)]
  calc
    _ ≤ |a| * ((|C|+1) * (3/h)) := by gcongr
    _ = _ := by ring

#print axioms shape
#print axioms endpoints
#print axioms rise
#print axioms off_slot
#print axioms uniform_strength

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
