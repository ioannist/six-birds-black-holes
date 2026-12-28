import SixBirdsBH.Replica.CanonicalQJacobi
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourier coefficients of the actual finite-q one-bank density.
The factor one half accounts for using the full angle circle. -/
noncomputable section
open MeasureTheory AddCircle Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

def canonicalQJacobiAmplitude (lam : ℝ) (m : ℤ) : ℂ :=
  (-1)^m*(canonicalHeatQ lam : ℂ)^(canonicalQJacobiExponent m)

private theorem jacobi_amplitude_norm (lam : ℝ) (m : ℤ) :
    ‖canonicalQJacobiAmplitude lam m‖ = (canonicalHeatQ lam)^(canonicalQJacobiExponent m) := by
  have hq : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
  simp only [canonicalQJacobiAmplitude,norm_mul,norm_zpow,norm_neg,norm_one,one_zpow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,one_mul]

def canonicalQCircleWeight {T : ℝ} (lam : ℝ) (θ : AddCircle T) : ℂ :=
  let z := fourier 2 θ
  (canonicalHeatPochhammer lam : ℂ)/2 * canonicalComplexQPochhammer (canonicalHeatQ lam) z *
    canonicalComplexQPochhammer (canonicalHeatQ lam) z⁻¹

private theorem norm_fourier_value {T : ℝ} (n : ℤ) (θ : AddCircle T) : ‖fourier n θ‖ = 1 :=
  Circle.norm_coe _

theorem canonical_fourier_zpow_at {T : ℝ} (n m : ℤ) (θ : AddCircle T) :
    (fourier n θ)^m = fourier (m*n) θ := by
  simp only [fourier_apply,← Circle.coe_zpow,← toCircle_zsmul,mul_zsmul]

private theorem integral_fourier_unit {T : ℝ} [Fact (0 < T)] (j : ℤ) :
    (∫ θ : AddCircle T, fourier j θ ∂haarAddCircle) = if j = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := T) j) 0
  simpa [fourierCoeff,Pi.single_apply,eq_comm] using h

private def qCircleFourierTerm {T : ℝ} (lam : ℝ) (h m : ℤ) (θ : AddCircle T) : ℂ :=
  canonicalQJacobiAmplitude lam m * (fourier (2*m+h) θ-fourier (2*m+h-2) θ)

private theorem qCircleFourierTerm_bound {T : ℝ} (lam : ℝ) (h m : ℤ) (θ : AddCircle T) :
    ‖qCircleFourierTerm lam h m θ‖ ≤ 2*(canonicalHeatQ lam)^(canonicalQJacobiExponent m) := by
  have ht := norm_sub_le (fourier (2*m+h) θ) (fourier (2*m+h-2) θ)
  rw [norm_fourier_value,norm_fourier_value] at ht
  unfold qCircleFourierTerm
  rw [norm_mul,jacobi_amplitude_norm,mul_comm (2 : ℝ),show (2 : ℝ) = 1+1 by norm_num]
  exact mul_le_mul_of_nonneg_left ht (zpow_nonneg (Real.exp_pos _).le _)

private theorem weight_fourier_expansion {T : ℝ} (lam : ℝ) (hlam : 0 < lam)
    (h : ℤ) (θ : AddCircle T) :
    canonicalQCircleWeight lam θ * fourier h θ = (1/2 : ℂ)*
      ∑' m : ℤ, qCircleFourierTerm lam h m θ := by
  let z := fourier 2 θ
  let q := canonicalHeatQ lam
  let B := (canonicalHeatPochhammer lam : ℂ)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz : ‖z‖ = 1 := norm_fourier_value 2 θ
  have hp : canonicalComplexQPochhammer q z⁻¹ =
      (1-z⁻¹)*canonicalComplexQPochhammer q (z⁻¹*(q : ℂ)) := by
    have hmul := canonical_complex_q_multipliable hq₀ hq₁ (z⁻¹*(q : ℂ))
    have hn (j : ℕ) : 1-z⁻¹*(q : ℂ)^(j+1) = 1-(z⁻¹*(q : ℂ))*(q : ℂ)^j := by
      rw [pow_succ]
      ring
    have hmul' : Multipliable (fun j : ℕ => 1-z⁻¹*(q : ℂ)^(j+1)) := by simpa only [hn] using hmul
    simpa only [canonicalComplexQPochhammer,pow_zero,mul_one,hn] using
      (tprod_eq_zero_mul' (f := fun j : ℕ => 1-z⁻¹*(q : ℂ)^j) hmul')
  have hJ := canonical_q_jacobi_unit lam hlam z hz
  change B*canonicalComplexQPochhammer q z*canonicalComplexQPochhammer q (z⁻¹*(q : ℂ)) = _ at hJ
  change B/2*canonicalComplexQPochhammer q z*canonicalComplexQPochhammer q z⁻¹*fourier h θ = _
  have hr (b a c d e : ℂ) : b/2*a*((1-c)*d)*e = (1/2 : ℂ)*((1-c)*e)*(b*a*d) := by ring
  rw [hp,hr,hJ,mul_assoc,← tsum_mul_left]
  apply congrArg ((1/2 : ℂ)*·)
  apply tsum_congr
  intro m
  have hz' : z⁻¹ = fourier (-2) θ := by
    simpa [z] using (canonical_fourier_zpow_at 2 (-1) θ)
  have hm : z^m = fourier (2*m) θ := by
    simpa [z,mul_comm m 2] using canonical_fourier_zpow_at 2 m θ
  unfold qCircleFourierTerm canonicalQJacobiAmplitude
  rw [show -z = (-1 : ℂ)*z by ring,mul_zpow,hm,hz']
  rw [fourier_add,show 2*m+h-2 = (2*m+h)+(-2) by ring,fourier_add,fourier_add]
  ring

theorem canonical_q_circle_weight_continuous {T : ℝ} (lam : ℝ) (hlam : 0 < lam) :
    Continuous (canonicalQCircleWeight (T := T) lam) := by
  have hC (m : ℤ) : Continuous (qCircleFourierTerm (T := T) lam 0 m) :=
    continuous_const.mul ((fourier _).continuous.sub (fourier _).continuous)
  have hs := (canonical_q_jacobi_exponent_summable lam hlam).mul_left 2
  have h := (continuous_const (y := (1/2 : ℂ))).mul
    (continuous_tsum hC hs (qCircleFourierTerm_bound (T := T) lam 0))
  convert h using 1
  ext θ
  simpa only [fourier_zero,mul_one] using weight_fourier_expansion lam hlam 0 θ

private theorem weight_fourier_integral {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (h : ℤ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * fourier h θ ∂haarAddCircle) =
      (1/2 : ℂ)*∑' m : ℤ, canonicalQJacobiAmplitude lam m *
        ((if 2*m+h = 0 then 1 else 0)-(if 2*m+h-2 = 0 then 1 else 0)) := by
  have hX (j : ℤ) : Integrable (fun θ : AddCircle T => fourier j θ) haarAddCircle :=
    (fourier j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF (m : ℤ) : Integrable (qCircleFourierTerm lam h m) (haarAddCircle (T := T)) :=
    ((hX _).sub (hX _)).const_mul _
  have hs : Summable (fun m => ∫ θ, ‖qCircleFourierTerm lam h m θ‖ ∂(haarAddCircle : Measure (AddCircle T))) := by
    apply ((canonical_q_jacobi_exponent_summable lam hlam).mul_left 2).of_nonneg_of_le
    · exact fun _ => integral_nonneg (fun _ => norm_nonneg _)
    · intro m
      have h := integral_mono (hF m).norm (integrable_const _) (qCircleFourierTerm_bound lam h m)
      simpa using h
  simp_rw [weight_fourier_expansion lam hlam h]
  rw [integral_const_mul,← integral_tsum_of_summable_integral_norm hF hs]
  congr 1
  apply tsum_congr
  intro m
  unfold qCircleFourierTerm
  rw [integral_const_mul,integral_sub (hX _) (hX _),integral_fourier_unit,integral_fourier_unit]

theorem canonical_q_circle_even_moment {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (m : ℤ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * fourier (-2*m) θ ∂haarAddCircle) =
      (canonicalQJacobiAmplitude lam m-canonicalQJacobiAmplitude lam (m+1))/2 := by
  rw [weight_fourier_integral lam hlam]
  have h₀ (j : ℤ) : 2*j + -2*m = 0 ↔ j = m := by omega
  have h₁ (j : ℤ) : 2*j + -2*m-2 = 0 ↔ j = m+1 := by omega
  simp_rw [h₀,h₁]
  rw [tsum_eq_sum (s := ({m,m+1} : Finset ℤ)) (fun j hj => by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp [hj.1,hj.2]),Finset.sum_insert (by simp),Finset.sum_singleton]
  simp [show m ≠ m+1 by omega,show m+1 ≠ m by omega]
  ring

theorem canonical_q_circle_odd_moment {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (m : ℤ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * fourier (2*m+1) θ ∂haarAddCircle) = 0 := by
  rw [weight_fourier_integral lam hlam]
  simp only [show ∀ j : ℤ, ¬2*j+(2*m+1) = 0 by omega,
    show ∀ j : ℤ, ¬2*j+(2*m+1)-2 = 0 by omega,if_false,sub_self,mul_zero,tsum_zero]

theorem canonical_q_circle_normalized {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ ∂haarAddCircle) = 1 := by
  have h := canonical_q_circle_even_moment (T := T) lam hlam 0
  norm_num [canonicalQJacobiAmplitude,canonicalQJacobiExponent] at h
  exact h

#print axioms canonical_q_circle_even_moment
#print axioms canonical_q_circle_odd_moment
#print axioms canonical_q_circle_normalized

end SixBirdsBH.Replica
