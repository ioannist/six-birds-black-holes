import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The two literal sine trials for the beta-two stochastic Airy
quadratic form on the finite interval of the original edge test. -/
noncomputable section
open Real MeasureTheory Set

namespace SixBirdsBH.Replica.Gravitational

def bohrAiryBump (a x : ℝ) : ℝ := √2 * sin (π * (x - a))

def bohrAiryBumpDerivative (a x : ℝ) : ℝ := √2 * π * cos (π * (x - a))

private theorem bohr_airy_sine_derivative (a x : ℝ) :
    HasDerivAt (bohrAiryBump a) (bohrAiryBumpDerivative a x) x := by
  have h := ((hasDerivAt_id x).sub_const a).const_mul π
  convert h.sin.const_mul (√2) using 1
  simp only [bohrAiryBumpDerivative, id_eq, mul_one]
  ring

private theorem bohr_airy_sine_integrals (a : ℝ) :
    (∫ x in a..a + 1, (bohrAiryBump a x) ^ 2) = 1 ∧
      (∫ x in a..a + 1, (bohrAiryBumpDerivative a x) ^ 2) = π ^ 2 := by
  let θ (x : ℝ) := π * (x - a)
  let s (x : ℝ) := sin (2 * θ x) / (2 * π)
  have hp : π ≠ 0 := pi_pos.ne'
  have hs (x : ℝ) : HasDerivAt s (cos (2 * θ x)) x := by
    have h := (((hasDerivAt_id x).sub_const a).const_mul π).const_mul 2
    convert h.sin.div_const (2 * π) using 1
    simp [θ, hp, mul_comm]
  have hmass (x : ℝ) : HasDerivAt (fun x => x - s x) (bohrAiryBump a x ^ 2) x := by
    convert (hasDerivAt_id x).sub (hs x) using 1
    simp only [bohrAiryBump, θ]
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (π * (x - a))]
  have hgrad (x : ℝ) : HasDerivAt (fun x => π ^ 2 * (x + s x))
      (bohrAiryBumpDerivative a x ^ 2) x := by
    convert ((hasDerivAt_id x).add (hs x)).const_mul (π ^ 2) using 1
    simp only [bohrAiryBumpDerivative, θ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.cos_two_mul]
    ring
  have hs₀ : s a = 0 := by simp [s, θ]
  have hs₁ : s (a + 1) = 0 := by simp [s, θ, add_sub_cancel_left, Real.sin_two_mul]
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hmass x)]
    · rw [hs₀, hs₁]; ring
    · exact (show Continuous (fun x => bohrAiryBump a x ^ 2) by unfold bohrAiryBump; fun_prop).intervalIntegrable _ _
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hgrad x)]
    · rw [hs₀, hs₁]; ring
    · exact (show Continuous (fun x => bohrAiryBumpDerivative a x ^ 2) by
        unfold bohrAiryBumpDerivative; fun_prop).intervalIntegrable _ _

private theorem bohr_airy_drift_integral (a : ℝ) :
    (∫ x in a..a + 1, x * bohrAiryBump a x * bohrAiryBumpDerivative a x) = -1 / 2 := by
  let f := bohrAiryBump a
  let F (x : ℝ) := f x ^ 2 / 2
  have hF (x : ℝ) : HasDerivAt F (f x * bohrAiryBumpDerivative a x) x := by
    convert ((bohr_airy_sine_derivative a x).pow 2).div_const 2 using 1
    ring
  have h₀ : F a = 0 := by simp [F, f, bohrAiryBump]
  have h₁ : F (a + 1) = 0 := by simp [F, f, bohrAiryBump, add_sub_cancel_left]
  have hi : (∫ x in a..a + 1, F x) = 1 / 2 := by
    simp [F, f, intervalIntegral.integral_div, (bohr_airy_sine_integrals a).1]
  have hFc : Continuous F := by unfold F f bohrAiryBump; fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := a + 1) continuous_id.continuousOn hFc.continuousOn
    (fun x _ => hasDerivAt_id x) (fun x _ => hF x) (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x => f x * bohrAiryBumpDerivative a x) by
      unfold f bohrAiryBump bohrAiryBumpDerivative; fun_prop).intervalIntegrable _ _)
  simpa only [f, neg_div, id_eq, ← mul_assoc, one_mul, h₀, h₁, mul_zero, sub_self, zero_sub, hi]
    using hparts

def bohrAiryBumpForm (b : ℝ → ℝ) (a : ℝ) : ℝ :=
  (∫ x in a..a + 1, bohrAiryBumpDerivative a x ^ 2) +
    (∫ x in a..a + 1, x * bohrAiryBump a x ^ 2) -
    2 * √2 * (∫ x in a..a + 1, b x * bohrAiryBump a x * bohrAiryBumpDerivative a x)

private theorem bohr_airy_trial_numeric : π ^ 2 + 2 - 20 * √2 + 3 * √2 * π < -1 := by
  have hp : π < 22 / 7 := by linarith [Real.pi_lt_d4]
  have hs : (7 / 5 : ℝ) < √2 := by
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 7 / 5) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    norm_num
  have hp₂ := pow_lt_pow_left₀ hp Real.pi_pos.le (by decide : (2 : ℕ) ≠ 0)
  have hv : 3 * π - 20 < -(74 / 7 : ℝ) := by linarith
  have hfirst := mul_lt_mul_of_pos_left hv (lt_trans (by norm_num) hs)
  have hsecond := mul_lt_mul_of_neg_right hs (by norm_num : -(74 / 7 : ℝ) < 0)
  nlinarith only [hp₂, hfirst, hsecond]

/-- Every continuous path in the declared finite drift tube gives both
normalized disjoint sine trials a Rayleigh form below minus one. -/
theorem bohr_airy_bump_form_tube (b : ℝ → ℝ) (hb : Continuous b)
    (htube : ∀ x ∈ Icc (0 : ℝ) 2, |b x + 20 * x| ≤ 3 / 2)
    (a : ℝ) (ha : 0 ≤ a) (ha₁ : a + 1 ≤ 2) :
    bohrAiryBumpForm b a < -1 := by
  let f := bohrAiryBump a
  let g := bohrAiryBumpDerivative a
  let e (x : ℝ) := b x + 20 * x
  have hf : Continuous f := by unfold f bohrAiryBump; fun_prop
  have hg : Continuous g := by unfold g bohrAiryBumpDerivative; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have hab : a ≤ a + 1 := by linarith
  have hfg (x : ℝ) : f x * g x = π * sin (2 * (π * (x - a))) := by
    have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [f, g, bohrAiryBump, bohrAiryBumpDerivative, Real.sin_two_mul]
    linear_combination (π * sin (π * (x - a)) * cos (π * (x - a))) * h
  have hpot : (∫ x in a..a + 1, x * f x ^ 2) ≤ 2 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab
      ((continuous_id.mul (hf.pow 2)).intervalIntegrable a (a + 1))
      (((continuous_const : Continuous (fun _ : ℝ => (2 : ℝ))).mul
        (hf.pow 2)).intervalIntegrable a (a + 1))
      (fun x hx => mul_le_mul_of_nonneg_right (hx.2.trans ha₁) (sq_nonneg (f x)))
    simpa [f, intervalIntegral.integral_const_mul, (bohr_airy_sine_integrals a).1] using h
  have herr : -(3 / 2 : ℝ) * π ≤ ∫ x in a..a + 1, e x * (f x * g x) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab
      ((continuous_const : Continuous (fun _ : ℝ => -(3 / 2 : ℝ) * π)).intervalIntegrable a (a + 1))
      ((he.mul (hf.mul hg)).intervalIntegrable a (a + 1)) (fun x hx => by
        have hi := htube x ⟨ha.trans hx.1, hx.2.trans ha₁⟩
        have hprod : |e x * (f x * g x)| ≤ 3 / 2 * π := by
          rw [abs_mul, hfg, abs_mul, abs_of_nonneg Real.pi_pos.le]
          calc
            _ ≤ (3 / 2) * (π * 1) := mul_le_mul hi
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) Real.pi_pos.le)
              (by positivity) (by norm_num)
            _ = _ := by ring
        simpa only [neg_mul] using (abs_le.mp hprod).1)
    simpa [intervalIntegral.integral_const] using h
  have hnoise : (∫ x in a..a + 1, b x * f x * g x) =
      10 + ∫ x in a..a + 1, e x * (f x * g x) := by
    have hpt (x : ℝ) : b x * f x * g x = (-20 : ℝ) * (x * f x * g x) + e x * (f x * g x) := by
      dsimp [e]; ring
    have hi₀ : IntervalIntegrable (fun x => (-20 : ℝ) * (x * f x * g x)) volume a (a + 1) :=
      (continuous_const.mul ((continuous_id.mul hf).mul hg)).intervalIntegrable _ _
    have hi₁ : IntervalIntegrable (fun x => e x * (f x * g x)) volume a (a + 1) :=
      (he.mul (hf.mul hg)).intervalIntegrable _ _
    simp_rw [hpt]
    rw [intervalIntegral.integral_add hi₀ hi₁]
    norm_num [intervalIntegral.integral_const_mul, f, g, bohr_airy_drift_integral]
  unfold bohrAiryBumpForm
  change (∫ x in a..a + 1, g x ^ 2) + (∫ x in a..a + 1, x * f x ^ 2) -
    2 * √2 * (∫ x in a..a + 1, b x * f x * g x) < -1
  rw [(bohr_airy_sine_integrals a).2, hnoise]
  nlinarith only [hpot, mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * √2),
    bohr_airy_trial_numeric]

#print axioms bohr_airy_bump_form_tube

end SixBirdsBH.Replica.Gravitational
