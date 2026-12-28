import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

/-- The real integral for x K_{2ik}(x), x = 2p/sinh α. -/
def leg (x k : ℝ) :=
  ∫ u in Ioi (0 : ℝ), x * exp (-(x * cosh u)) * cos (2 * k * u)

theorem sinh_growth : Tendsto Real.sinh atTop atTop :=
  tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact self_le_sinh_iff.mpr hx) tendsto_id

theorem leg_bound {x : ℝ} (hx : 0 < x) (k : ℝ) : |leg x k| ≤ 1 := by
  let f (u : ℝ) := -exp (-(x*sinh u))
  let p (u : ℝ) := exp (-(x*sinh u)) * (x*cosh u)
  have hd : ∀ u ∈ Ici (0:ℝ), HasDerivAt f (p u) u := by
    intro u _
    unfold f p
    convert (((Real.hasDerivAt_sinh u).const_mul x).neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  have hn : ∀ u ∈ Ioi (0:ℝ), 0 ≤ p u := fun u _ =>
    mul_nonneg (exp_pos _).le (mul_nonneg hx.le (cosh_pos u).le)
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [f, neg_zero, Function.comp_def] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (sinh_growth.const_mul_atTop hx))).neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd hn ht
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht
  simp only [f,sinh_zero,mul_zero,neg_zero,exp_zero,sub_neg_eq_add,zero_add] at he
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun u => ?_)).trans he.le
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hx,abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
  have hsc : sinh u ≤ cosh u := sub_nonneg.mp ((cosh_sub_sinh u).symm ▸ (exp_pos (-u)).le)
  rw [mul_comm]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsc hx.le)))
    (le_mul_of_one_le_right hx.le (one_le_cosh _)) hx.le (exp_pos _).le

theorem leg_meas : Measurable (fun z : ℝ × ℝ => leg z.1 z.2) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      z.1.1 * exp (-(z.1.1 * cosh z.2)) * cos (2 * z.1.2 * z.2)) := by fun_prop
  exact hc.stronglyMeasurable.integral_prod_right.measurable

#print axioms sinh_growth
#print axioms leg_bound
#print axioms leg_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
