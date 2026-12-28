import SixBirdsBH.Replica.CanonicalQWeightFourier
import SixBirdsBH.Replica.CanonicalHalfKernelLimit

/-! The Fourier carrier and the positive half-angle q-Hermite
density use the same product and normalization. -/
noncomputable section
open Function
open scoped BigOperators

namespace SixBirdsBH.Replica

theorem canonical_q_circle_weight_at_scaled_angle (lam u : ℝ) (hlam : 0 < lam) :
    canonicalQCircleWeight lam (↑(lam*u) : AddCircle (2*Real.pi)) =
      ((Real.pi/lam)*canonicalQEdgeProbabilityDensity lam u : ℝ) := by
  let θ := (↑(lam*u) : AddCircle (2*Real.pi))
  let q := canonicalHeatQ lam
  let z := fourier 2 θ
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz : z = Complex.exp (((2*lam*u : ℝ) : ℂ)*Complex.I) := by
    unfold z θ
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  have hzconj : starRingEnd ℂ z⁻¹ = z := by
    unfold z
    rw [fourier_apply,← Circle.coe_inv,← Circle.coe_inv_eq_conj]
    simp
  have hm (n : ℕ) : (1-z*(q : ℂ)^n)*(1-z⁻¹*(q : ℂ)^n) =
      (canonicalQFactorModSq lam 0 (2*u) n : ℂ) := by
    have hn : (q : ℂ)^n = Complex.exp (-(lam : ℂ)*n) := by
      unfold q canonicalHeatQ
      rw [Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_nat_mul,mul_comm]
    have he : z⁻¹*(q : ℂ)^n =
        Complex.exp (-(lam : ℂ)*((n : ℂ)+(0 : ℝ)+((2*u : ℝ) : ℂ)*Complex.I)) := by
      rw [hz,hn,← Complex.exp_neg,← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hconj : starRingEnd ℂ (1-z⁻¹*(q : ℂ)^n) = 1-z*(q : ℂ)^n := by
      simp [map_sub,map_mul,map_pow,hzconj]
    rw [canonical_q_factor_mod_sq,← he,← Complex.mul_conj,hconj,mul_comm]
  have hM : Multipliable (fun n : ℕ => canonicalQFactorModSq lam 0 (2*u) n) := by
    have ht (n : ℕ) : canonicalQFactorModSq lam 0 (2*u) (n+1) = canonicalQFactorModSq lam 1 (2*u) n := by
      simp [canonicalQFactorModSq,Nat.cast_succ]
    apply Multipliable.comp_nat_add (k := 1)
    simpa only [ht] using canonical_q_factor_mod_multipliable lam 1 (2*u) hlam one_pos
  have hP : canonicalComplexQPochhammer q z * canonicalComplexQPochhammer q z⁻¹ =
      ((∏' n : ℕ, canonicalQFactorModSq lam 0 (2*u) n : ℝ) : ℂ) := by
    have h₀ := (canonical_complex_q_multipliable hq₀ hq₁ z).hasProd
    have h₁ := (canonical_complex_q_multipliable hq₀ hq₁ z⁻¹).hasProd
    change _ = Complex.ofRealHom (∏' n : ℕ, canonicalQFactorModSq lam 0 (2*u) n)
    rw [hM.map_tprod Complex.ofRealHom Complex.continuous_ofReal]
    have h := (h₀.mul h₁).tprod_eq
    simpa only [canonicalComplexQPochhammer,hm] using h.symm
  change (canonicalHeatPochhammer lam : ℂ)/2 * canonicalComplexQPochhammer q z *
    canonicalComplexQPochhammer q z⁻¹ = _
  rw [mul_assoc,hP]
  unfold canonicalQEdgeProbabilityDensity
  push_cast
  field_simp [hlam.ne',Real.pi_ne_zero]

#print axioms canonical_q_circle_weight_at_scaled_angle

end SixBirdsBH.Replica
