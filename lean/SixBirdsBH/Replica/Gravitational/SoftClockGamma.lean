import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

def gammaRay (x : ℝ) : ℂ := 2 + x * Complex.I
def frequency (b : ℝ) (n : ℕ) := 2 * π * n / b

@[simp] theorem re_gammaRay (x : ℝ) : (gammaRay x).re = 2 := by simp [gammaRay]
@[simp] theorem im_gammaRay (x : ℝ) : (gammaRay x).im = x := by simp [gammaRay]

theorem gamma_continuous : Continuous (fun x : ℝ => Complex.Gamma (gammaRay x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : ∀ n : ℕ, gammaRay x ≠ -(n:ℂ) := by
    intro n h
    have hr := congrArg Complex.re h
    simp only [re_gammaRay,Complex.neg_re,Complex.natCast_re] at hr
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact (Complex.continuousAt_Gamma _ hh).comp (show ContinuousAt gammaRay x by
    unfold gammaRay
    fun_prop)

theorem gamma_est {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Complex.GammaIntegral,Real.Gamma_eq_integral hz]
  refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul,Complex.norm_of_nonneg (exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx _]
  simp

/-- A summable price needs only one use of the Gamma recurrence. -/
theorem ray_bound (x : ℝ) :
    ‖Complex.Gamma (gammaRay x)‖ ≤ 1 ∧ |x| * ‖Complex.Gamma (gammaRay x)‖ ≤ 2 := by
  have ha := gamma_est (z := gammaRay x) (by simp)
  have he : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  have hf : Real.Gamma 3 = 2 := by
    convert Real.Gamma_nat_eq_factorial 2 using 1; norm_num [Nat.factorial]
  have hb := gamma_est (z := gammaRay x+1) (by simp; norm_num)
  have hn : gammaRay x ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [re_gammaRay,he] at ha
  rw [Complex.Gamma_add_one _ hn,norm_mul,Complex.add_re,re_gammaRay,
    Complex.one_re,show (2:ℝ)+1=3 by norm_num,hf] at hb
  have him := Complex.abs_im_le_norm (gammaRay x)
  rw [im_gammaRay] at him
  exact ⟨ha,(mul_le_mul_of_nonneg_right him (norm_nonneg _)).trans hb⟩

theorem gamma_frequency {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) (n : ℕ) :
    ‖Complex.Gamma (gammaRay (frequency b n))‖ ≤ (1+B/π) / (n+1 : ℝ) := by
  let m := ‖Complex.Gamma (gammaRay (frequency b n))‖
  obtain ⟨ha,hc⟩ := ray_bound (frequency b n)
  have hn : 0 ≤ frequency b n := by unfold frequency; positivity
  rw [abs_of_nonneg hn] at hc
  have ho : m * (n:ℝ) ≤ B/π := by
    have he : m * (n:ℝ) = b/(2*π) * (frequency b n * m) := by
      unfold frequency
      field_simp
    rw [he]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ b/(2*π))).trans ?_
    rw [show b/(2*π)*2=b/π by field_simp]
    exact div_le_div_of_nonneg_right hB pi_pos.le
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)+1),mul_add,mul_one]
  exact (add_le_add ho ha).trans_eq (add_comm _ _)

#print axioms gamma_continuous
#print axioms gamma_est
#print axioms ray_bound
#print axioms gamma_frequency
end SixBirdsBH.Replica.Gravitational.SoftClock
