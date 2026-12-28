import SixBirdsBH.Replica.Gravitational.SoftClockCell
import SixBirdsBH.Replica.Gravitational.SoftClockAngular
import SixBirdsBH.Replica.Gravitational.SoftClockLeg

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000

open Real SixBirdsBH.Replica BohrThermalEmissionContinuumReturn

variable {l a : ℝ} {D : ℕ}

def scaledCell (h : 0 < l) (hd : 0 < D) (i : Fin D) (m : ℝ → ℝ) (u : ℝ) :=
  m u * chartCell h hd i u

def small (m : ℝ → ℝ) := Continuous m ∧ ∀ u, |m u| ≤ 1

theorem small_sin : small sinWeight := by
  constructor
  · unfold sinWeight
    exact continuous_const.div (by fun_prop) (fun u => by positivity)
  · intro u
    rw [sinWeight,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_one (by positivity)]
    exact abs_le_sqrt (by nlinarith [sq_nonneg (2*u)])

theorem small_cos : small cosWeight := by
  constructor
  · unfold cosWeight
    exact (by fun_prop : Continuous (fun u : ℝ => 2*u)).div (by fun_prop) (fun u => by positivity)
  · intro u
    rw [cosWeight,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_one (by positivity)]
    exact abs_le_sqrt (by linarith)

theorem small_mul {f m : ℝ → ℝ} (hf : Integrable f) (hm : small m) :
    Integrable fun u => m u * f u :=
  hf.bdd_mul (c := 1) hm.1.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hm.2 u)

theorem scale_estimate (h : 0 < l) (hd : 0 < D) (i : Fin D) {m : ℝ → ℝ} (hm : small m) :
    Integrable (scaledCell h hd i m) ∧ Integrable (fun b => ‖wave (scaledCell h hd i m) b‖^2) ∧
    (∫ b, ‖wave (scaledCell h hd i m) b‖^2) ≤ 2*π * (sigmaCap l)^2 := by
  let f := scaledCell h hd i m
  have hf : Integrable f := small_mul (cell_int h hd i) hm
  obtain ⟨hl,hu⟩ := cell_sq h hd i
  have he (u : ℝ) : f u ^ 2 ≤ chartCell h hd i u ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hm.2 u) 2
    rw [sq_abs,one_pow] at hh
    rw [show f u = m u * chartCell h hd i u from rfl,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hh
  have hj := (memLp_two_iff_integrable_sq hl.aestronglyMeasurable).mp hl
  have hi : Integrable (fun u => f u ^ 2) := hj.mono'
    (hf.aestronglyMeasurable.pow 2) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact he u)
  obtain ⟨ha,hb⟩ := wave_price hf ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi)
  exact ⟨hf,ha,hb.le.trans (mul_le_mul_of_nonneg_left ((integral_mono hi hj he).trans hu)
    (by positivity))⟩

#print axioms small_sin
#print axioms small_cos
#print axioms small_mul
#print axioms scale_estimate
end SixBirdsBH.Replica.Gravitational.SoftClock
