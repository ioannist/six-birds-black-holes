import SixBirdsBH.Closure.Smoothness.KernelBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Earned derivative bounds for the actual collapse characteristic.
On the physical inverse-ray branch x in [-1/4,1/4], the independently
derived p_s,p_ss,p_sss have these explicit bounds. The second-derivative
bound here is slightly coarser than the written monotonicity argument;
it still gives eta_s*M²<1. No desired Gaussian covariance is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace SixBirdsBH.Closure.Smoothness.CanonicalGeometry
open KernelBounds

private theorem exp_quarter : Real.exp (1/4 : ℝ) ≤ 4/3 := by
  have h := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)<1)
  norm_num at h ⊢
  exact h

theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1/4) :
    (3/4 : ℝ) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 4/3 := by
  have hb := abs_le.mp hx
  constructor
  · have hh := Real.add_one_le_exp (-x)
    linarith
  · exact (Real.exp_le_exp.mpr (by linarith)).trans exp_quarter

theorem jacobian_bounds {x : ℝ} (hx : |x| ≤ 1/4) :
    (3/5 : ℝ) ≤ pastJacobian x ∧ pastJacobian x ≤ 16/9 := by
  have hb := abs_le.mp hx
  have he := exp_bounds hx
  have hp : 0 < 1+x := by linarith
  unfold pastJacobian
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith
  · apply (div_le_iff₀ hp).mpr
    nlinarith

private theorem exp_two {x : ℝ} (hx : |x| ≤ 1/4) : Real.exp (-2*x) ≤ 16/9 := by
  have he := exp_bounds hx
  have hh : Real.exp (-2*x)=Real.exp (-x)^2 := by
    rw [show -2*x=(-x)+(-x) by ring,Real.exp_add,pow_two]
  rw [hh]
  nlinarith [Real.exp_pos (-x)]

private theorem exp_three {x : ℝ} (hx : |x| ≤ 1/4) : Real.exp (-3*x) ≤ 64/27 := by
  have he := exp_bounds hx
  have hpow := pow_le_pow_left₀ (Real.exp_pos (-x)).le he.2 3
  have hh : Real.exp (-3*x)=Real.exp (-x)^3 := by
    rw [show -3*x=(-x)+((-x)+(-x)) by ring,Real.exp_add,Real.exp_add]
    ring
  rw [hh]
  norm_num at hpow ⊢
  exact hpow

/-- Direct absolute estimate; multiplied by M to retain dimensional units. -/
theorem second_scaled_bound {M x : ℝ} (hM : 0 < M) (hx : |x| ≤ 1/4) :
    |M*pastSecond M x| ≤ 64/27 := by
  have hb := abs_le.mp hx
  have hp : 0 < 1+x := by linarith
  have hn : 0 ≤ x+2 := by linarith
  have he := exp_two hx
  have hpow : (3/4:ℝ)^3 ≤ (1+x)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hnum : Real.exp (-2*x)*(x+2) ≤ (16/9:ℝ)*(9/4) :=
    mul_le_mul he (by linarith) hn (by norm_num)
  have heq : M*pastSecond M x=Real.exp (-2*x)*(x+2)/(4*(1+x)^3) := by
    unfold pastSecond
    field_simp
  rw [heq,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<4*(1+x)^3)).mpr
  norm_num at hpow hnum ⊢
  nlinarith

theorem third_scaled_bound {M x : ℝ} (hM : 0 < M) (hx : |x| ≤ 1/4) :
    |M^2*pastThird M x| ≤ 45568/6561 := by
  have hb := abs_le.mp hx
  have hp : 0 < 1+x := by linarith
  have hs : x^2 ≤ (1/4:ℝ)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (by norm_num)).mpr hx
  have hpoly : 2*x^2+8*x+9 ≤ (89/8:ℝ) := by nlinarith
  have hpoly0 : 0 ≤ 2*x^2+8*x+9 := by nlinarith [sq_nonneg (x+2)]
  have hnum : Real.exp (-3*x)*(2*x^2+8*x+9) ≤ (64/27:ℝ)*(89/8) :=
    mul_le_mul (exp_three hx) hpoly hpoly0 (by norm_num)
  have hpow : (3/4:ℝ)^5 ≤ (1+x)^5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 5
  have heq : M^2*pastThird M x=
      Real.exp (-3*x)*(2*x^2+8*x+9)/(16*(1+x)^5) := by
    unfold pastThird
    field_simp
  rw [heq,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<16*(1+x)^5)).mpr
  norm_num at hpow hnum ⊢
  nlinarith

def normalizedKernelBound : ℝ :=
  ((16/9)*(45568/6561)/6+(64/27)^2/4)/((3/5)^2*(4*Real.pi))

/-- Substitution in the checked kernel remainder, using a slightly larger
M2 than the written source proof, still earns eta_s<1/M². -/
theorem normalized_kernel_bound : normalizedKernelBound < 1 := by
  unfold normalizedKernelBound
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<(3/5)^2*(4*Real.pi))).mpr
  have hp := Real.pi_gt_three
  norm_num at hp ⊢
  linarith

theorem concrete_source_error : 8*(525/302:ℝ)*(1/1000)^2 < 1/35 := by norm_num

#print axioms exp_bounds
#print axioms jacobian_bounds
#print axioms second_scaled_bound
#print axioms third_scaled_bound
#print axioms normalizedKernelBound
#print axioms normalized_kernel_bound
#print axioms concrete_source_error

end SixBirdsBH.Closure.Smoothness.CanonicalGeometry
