import SixBirdsBH.Replica.Gravitational.SoftClockScaled
import SixBirdsBH.Replica.Gravitational.SoftClockNeck
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000

open Real SixBirdsBH.Replica BohrThermalEmissionContinuumReturn

variable {l a : ℝ} {D : ℕ}

def diagPoint (h : 0 < l) (a : ℝ) (hd : 0 < D) (i : Fin D) (b : ℝ) :=
  window a b * amplitude * (cotan (b/2) * (-(wave (scaledCell h hd i sinWeight) b).im)
     - (wave (scaledCell h hd i cosWeight) b).re)

def diagCap (l a : ℝ) := neckCost a * (2*π * (sigmaCap l)^2 + 2*π * (sigmaCap l)^2)

theorem diagCap_nn (l a : ℝ) : 0 ≤ diagCap l a :=
  mul_nonneg (neckCost_nn a) (by positivity)

theorem diag_point_estimate (h : 0 < l) (ha : 0 < a) (hd : 0 < D) (i : Fin D) :
    MemLp (diagPoint h a hd i) 2 ∧
    (∫ b, diagPoint h a hd i b ^ 2) ≤ diagCap l a := by
  obtain ⟨hf,hi,hx⟩ := scale_estimate h hd i small_sin
  obtain ⟨hg,hj,hy⟩ := scale_estimate h hd i small_cos
  have hm : Measurable (diagPoint h a hd i) := by
    have hu := (wave_cont hf).measurable
    have hv := (wave_cont hg).measurable
    have hw := window_meas ha
    unfold diagPoint cotan
    fun_prop
  have hh := (hi.add hj).const_mul (neckCost a)
  have he (b : ℝ) := neck_price ha b (wave (scaledCell h hd i sinWeight) b)
    (wave (scaledCell h hd i cosWeight) b)
  have ht : Integrable (fun b => diagPoint h a hd i b ^ 2) :=
    hh.mono' (hm.aestronglyMeasurable.pow 2) (Eventually.of_forall fun b =>
      (Real.norm_of_nonneg (sq_nonneg _)).trans_le (he b))
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ht,
    (integral_mono ht hh he).trans ?_⟩
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hj]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (neckCost_nn a)

def diagonalVector (h : 0 < l) (ha : 0 < a) (hd : 0 < D) (i : Fin D) :=
  (diag_point_estimate h ha hd i).1.toLp (diagPoint h a hd i)

theorem diag_inner (h : 0 < l) (ha : 0 < a) (hd : 0 < D) (i j : Fin D) :
    inner ℝ (diagonalVector h ha hd i) (diagonalVector h ha hd j) =
      ∫ b, diagPoint h a hd i b * diagPoint h a hd j b := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(diag_point_estimate h ha hd i).1.coeFn_toLp,
    (diag_point_estimate h ha hd j).1.coeFn_toLp] with b hi hj
  simp [diagonalVector,hi,hj,mul_comm]

theorem diagonal_le (h : 0 < l) (ha : 0 < a) (hd : 0 < D) (i : Fin D) :
    ‖diagonalVector h ha hd i‖^2 ≤ diagCap l a := by
  rw [← real_inner_self_eq_norm_sq,diag_inner]
  simp_rw [← sq]
  exact (diag_point_estimate h ha hd i).2

#print axioms diagCap_nn
#print axioms diag_point_estimate
#print axioms diag_inner
#print axioms diagonal_le
end SixBirdsBH.Replica.Gravitational.SoftClock
