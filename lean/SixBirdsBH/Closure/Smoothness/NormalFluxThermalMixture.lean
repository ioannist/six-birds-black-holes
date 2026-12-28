import SixBirdsBH.Closure.Smoothness.NormalFluxProgramme
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Spectral calculation for the field-OFF Gaussian mixture. The thermal
label ranges over all occupation numbers. The continuum inputs at the
last step are the normal heterodyne disintegration and the spectral
resolution of the full output state, including the correlated rest. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalFluxThermalMixture
open MeasureTheory Set
open scoped ENNReal

/-- Here x is the squared coherent amplitude and n is the mean thermal
occupation. The radial exponential law is averaged against the probability
of the k-th number outcome of a coherent state. -/
theorem thermal_radial_weight {n : ℝ} (hn : 0 < n) (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), (n⁻¹ * Real.exp (-x/n)) *
      (Real.exp (-x) * x^k / (k.factorial : ℝ))) =
      (n+1)⁻¹ * (n/(n+1))^k := by
  let b := (n+1)/n
  have hb : 0 < b := by dsimp [b]; positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (k:ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) hb
  have ev : (∫ x in Ioi (0:ℝ), x^k * Real.exp (-b*x)) =
      (b^(k+1))⁻¹ * (k.factorial : ℝ) := by
    simp only [div_one, Real.rpow_one, Real.rpow_natCast, mul_one,
      Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le] at h
    rw [show (k : ℝ) + 1 = ((k+1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h
    exact h
  calc
    _ = ∫ x in Ioi (0:ℝ), (n⁻¹ / (k.factorial : ℝ)) * (x^k * Real.exp (-b*x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      have hx : -b*x = -x/n + -x := by dsimp [b]; field_simp; ring
      dsimp only
      rw [hx, Real.exp_add]; ring
    _ = _ := by
      rw [integral_const_mul, ev]
      dsimp [b]
      rw [div_pow, div_pow, pow_succ, pow_succ]
      field_simp

/-- For every rank-one unit-vector test, expand that vector in the
displaced mode basis and the conditional rest eigenbasis. The squared
coordinates sum to one at each readout. The conditional rest eigenvalues
may depend on that same readout. -/
theorem displaced_mixture_ceiling {Z J : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {N : ℝ} (hN : 1 ≤ N)
    (rest : Z → J → ℝ≥0∞) (coord : Z → ℕ × J → ℝ≥0∞)
    (htrace : (∫⁻ z, ∑' j, rest z j ∂μ) = 1)
    (hunit : ∀ z, ∑' i, coord z i = 1) :
    (∫⁻ z, ∑' i : ℕ × J, ENNReal.ofReal (N⁻¹ * ((N-1)/N)^i.1) *
      rest z i.2 * coord z i ∂μ) ≤ ENNReal.ofReal N⁻¹ := by
  have hn : 0 < N := by linarith
  have hr : 0 ≤ (N-1)/N := div_nonneg (sub_nonneg.mpr hN) hn.le
  have hr1 : (N-1)/N ≤ 1 := (div_le_one hn).mpr (by linarith)
  have therm (k : ℕ) : ENNReal.ofReal (N⁻¹ * ((N-1)/N)^k) ≤ ENNReal.ofReal N⁻¹ := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (inv_nonneg.mpr hn.le) (pow_le_one₀ hr hr1)
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal N⁻¹ * (∑' j, rest z j) ∂μ := by
      apply lintegral_mono
      intro z
      calc
        _ ≤ ∑' i : ℕ × J, (ENNReal.ofReal N⁻¹ * (∑' j, rest z j)) * coord z i :=
          ENNReal.tsum_le_tsum fun i => mul_le_mul_left (mul_le_mul' (therm _) (ENNReal.le_tsum _)) _
        _ = _ := by rw [ENNReal.tsum_mul_left, hunit z, mul_one]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htrace, mul_one]

/-- The entropy may be infinite. A normalized countable spectrum with the
field-OFF ceiling gives this lower bound without any finite cutoff or
entropy integrability assumption. The entropy is in nats. -/
theorem field_entropy_floor {J : Type*} (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hprob : HasSum p 1) {N : ℝ} (hN : 1 ≤ N) (hc : ∀ j, p j ≤ N⁻¹) :
    ENNReal.ofReal (Real.log N) ≤ ∑' j, ENNReal.ofReal (Real.negMulLog (p j)) := by
  have hn : 0 < N := by linarith
  have hnlog := Real.log_nonneg hN
  have tot : (∑' j, ENNReal.ofReal (p j)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hprob.summable, hprob.tsum_eq]; simp
  calc
    _ = ∑' j, ENNReal.ofReal (Real.log N) * ENNReal.ofReal (p j) := by
      rw [ENNReal.tsum_mul_left, tot, mul_one]
    _ ≤ _ := ENNReal.tsum_le_tsum fun j => by
      rw [← ENNReal.ofReal_mul hnlog]
      apply ENNReal.ofReal_le_ofReal
      rcases (hp j).eq_or_lt with hz | hz
      · simp [← hz, Real.negMulLog]
      · have hlog := Real.log_le_log hz (hc j)
        rw [Real.log_inv] at hlog
        unfold Real.negMulLog
        nlinarith [mul_le_mul_of_nonneg_right hlog (hp j)]

/-- The diagonal of the actual heterodyne disintegration in each output
eigenvector suffices for the complete (possibly infinite) entropy.
No spectral ceiling is supplied by the caller. -/
theorem field_off_mixture_entropy {Z J E : Type*} [MeasurableSpace Z]
    (μ : Measure Z) {N : ℝ} (hN : 1 ≤ N)
    (p : E → ℝ) (hp : ∀ i, 0 ≤ p i) (hprob : HasSum p 1)
    (rest : Z → J → ℝ≥0∞) (coord : E → Z → ℕ × J → ℝ≥0∞)
    (htrace : (∫⁻ z, ∑' j, rest z j ∂μ) = 1)
    (hunit : ∀ i z, ∑' a, coord i z a = 1)
    (hstate : ∀ i, ENNReal.ofReal (p i) = ∫⁻ z, ∑' a : ℕ × J,
      ENNReal.ofReal (N⁻¹ * ((N-1)/N)^a.1) * rest z a.2 * coord i z a ∂μ) :
    ENNReal.ofReal (Real.log N) ≤ ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) := by
  apply field_entropy_floor p hp hprob hN
  intro i
  have hc := displaced_mixture_ceiling μ hN rest (coord i) htrace (hunit i)
  rw [← hstate i] at hc
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hc

/-- The selected capture and squeezing budgets can hold on the same
member. The first entry in the budget prices the normalized CCR error. -/
theorem squeeze_calibration {ν v c e₁ e₂ v₁ v₂ : ℝ} (hν : 0 < ν)
    (hsmall : ν ≤ 1/256) (hv : (8*ν)⁻¹ ≤ v)
    (hCCR : |c-1| ≤ 2*(e₁*v₂ + v₁*e₂ + e₁*e₂))
    (hprofiles : 2*(e₁*v₂ + v₁*e₂ + e₁*e₂) ≤ 1/2) :
    16 ≤ c*v := by
  have hc : 1/2 ≤ c := by linarith [(abs_le.mp (hCCR.trans hprofiles)).1]
  have hv32 : 32 ≤ v := by
    apply le_trans _ hv
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  calc (16:ℝ) = (1/2) * 32 := by norm_num
       _ ≤ c*v := mul_le_mul hc hv32 (by norm_num) (by linarith)

open SixBirdsQGGR
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder in
/-- Feed the finite matrix variant of the spectral mixture directly into
the Loewner-order premise of the existing entropy separator. -/
theorem finite_field_off_operator_ceiling {I Z J : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Z] (μ : Measure Z) (ρ : Density I) {N : ℝ} (hN : 1 ≤ N)
    (rest : Z → J → ℝ≥0∞) (coord : I → Z → ℕ × J → ℝ≥0∞)
    (htrace : (∫⁻ z, ∑' j, rest z j ∂μ) = 1)
    (hunit : ∀ i z, ∑' a, coord i z a = 1)
    (hstate : ∀ i, ENNReal.ofReal (ρ.positive.1.eigenvalues i) = ∫⁻ z, ∑' a : ℕ × J,
      ENNReal.ofReal (N⁻¹ * ((N-1)/N)^a.1) * rest z a.2 * coord i z a ∂μ) :
    (((N⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ) - ρ.matrix).PosSemidef := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hc : ρ.matrix ≤ algebraMap ℝ (Matrix I I ℂ) N⁻¹ := by
    refine le_algebraMap_of_spectrum_le ?_ ρ.positive.isHermitian
    intro x hx
    obtain ⟨i,rfl⟩ := ρ.positive.1.spectrum_real_eq_range_eigenvalues ▸ hx
    have le := displaced_mixture_ceiling μ hN rest (coord i) htrace (hunit i)
    rw [← hstate i] at le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp le
  apply Matrix.nonneg_iff_posSemidef.mp
  rw [sub_nonneg]
  rw [Algebra.algebraMap_eq_smul_one] at hc
  exact hc

#print axioms squeeze_calibration
#print axioms finite_field_off_operator_ceiling
#print axioms field_off_mixture_entropy
#print axioms thermal_radial_weight
#print axioms displaced_mixture_ceiling
#print axioms field_entropy_floor
end SixBirdsBH.Closure.Smoothness.NormalFluxThermalMixture
