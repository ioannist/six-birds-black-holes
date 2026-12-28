import SixBirdsBH.Replica.CanonicalQMehlerEigen
import SixBirdsBH.Replica.CanonicalHalfKernelLimit

/-! Identification of the circle Mehler operator with the two
modulus-square products in the physical half-dimension clock. -/
noncomputable section
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

private def qMehlerPhase (lam a t : ℝ) : ℂ := Complex.exp (-(lam : ℂ)*((a : ℂ)+(t : ℂ)*Complex.I))

private theorem q_mehler_angular_factor (lam a t : ℝ) (hlam : 0 < lam) (ha : 0 < a) :
    canonicalComplexQPochhammer (canonicalHeatQ lam) (qMehlerPhase lam a t) *
      canonicalComplexQPochhammer (canonicalHeatQ lam) (qMehlerPhase lam a (-t)) =
      ((∏' n : ℕ, canonicalQFactorModSq lam a t n : ℝ) : ℂ) := by
  let q := canonicalHeatQ lam
  let z := qMehlerPhase lam a t
  let w := qMehlerPhase lam a (-t)
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hzw : starRingEnd ℂ z = w := by
    unfold z w qMehlerPhase
    rw [← Complex.exp_conj]
    simp [map_mul,map_add,Complex.conj_I]
  have hfactor (n : ℕ) : (1-z*(q : ℂ)^n)*(1-w*(q : ℂ)^n) = (canonicalQFactorModSq lam a t n : ℂ) := by
    have hn : (q : ℂ)^n = Complex.exp (-(lam : ℂ)*n) := by
      unfold q canonicalHeatQ
      rw [Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_nat_mul,mul_comm]
    have he : z*(q : ℂ)^n =
        Complex.exp (-(lam : ℂ)*((n : ℂ)+(a : ℂ)+(t : ℂ)*Complex.I)) := by
      unfold z qMehlerPhase
      rw [hn,← Complex.exp_add]
      congr 1
      ring
    have hnconj : starRingEnd ℂ (1-z*(q : ℂ)^n) = 1-w*(q : ℂ)^n := by simp [hzw]
    rw [canonical_q_factor_mod_sq,← he,← Complex.mul_conj,hnconj]
  have hm := canonical_q_factor_mod_multipliable lam a t hlam ha
  change _ = Complex.ofRealHom (∏' n : ℕ, canonicalQFactorModSq lam a t n)
  rw [hm.map_tprod Complex.ofRealHom Complex.continuous_ofReal]
  have h := ((canonical_complex_q_multipliable hq₀ hq₁ z).hasProd.mul
    (canonical_complex_q_multipliable hq₀ hq₁ w).hasProd).tprod_eq
  simpa only [canonicalComplexQPochhammer,hfactor] using h.symm

private theorem scaled_fourier_value (lam s : ℝ) (k : ℤ) :
    fourier k (↑(lam*s) : AddCircle (2*Real.pi)) = Complex.exp (((lam*s*k : ℝ) : ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem canonical_q_circle_half_mehler_calibration (lam u v : ℝ) (hlam : 0 < lam) :
    canonicalQCircleMehler lam ((canonicalHeatQ lam)^(1/2 : ℝ))
      (↑(lam*u) : AddCircle (2*Real.pi)) (↑(lam*v) : AddCircle (2*Real.pi)) =
      (canonicalQHalfMehler lam u v : ℂ) := by
  let q := canonicalHeatQ lam
  let r := q^(1/2 : ℝ)
  let x := (↑(lam*u) : AddCircle (2*Real.pi))
  let y := (↑(lam*v) : AddCircle (2*Real.pi))
  let P (t : ℂ) := canonicalComplexQPochhammer q t
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr : r = Real.exp (-(lam/2)) := by
    unfold r q canonicalHeatQ
    rw [← Real.exp_mul]
    congr 1
    ring
  have hr₂ : (r : ℂ)^2 = (q : ℂ) := by
    rw [hr,Complex.ofReal_exp,← Complex.exp_nat_mul]
    unfold q canonicalHeatQ
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hP : P (q : ℂ) = (canonicalHeatPochhammer lam : ℂ) := by
    have hg : Summable (fun n : ℕ => -(q^(n+1))) := by
      simpa only [pow_succ] using ((summable_geometric_of_lt_one hq₀ hq₁).mul_right q).neg
    have hm : Multipliable (fun n : ℕ => 1-q^(n+1)) := by
      simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hg
    have h := hm.map_tprod Complex.ofRealHom Complex.continuous_ofReal
    simpa only [P,canonicalComplexQPochhammer,canonicalHeatPochhammer,q,Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,pow_succ',Complex.ofReal_mul] using h.symm
  have hF (j k : ℤ) : (r : ℂ)*fourier j x*fourier k y =
      qMehlerPhase lam (1/2) (-(u*j+v*k : ℝ)) := by
    rw [hr,Complex.ofReal_exp,scaled_fourier_value,scaled_fourier_value,← Complex.exp_add,← Complex.exp_add]
    unfold qMehlerPhase
    congr 1
    push_cast
    ring
  let ap := qMehlerPhase lam (1/2) (u+v)
  let am := qMehlerPhase lam (1/2) (-(u+v))
  let bp := qMehlerPhase lam (1/2) (u-v)
  let bm := qMehlerPhase lam (1/2) (-(u-v))
  have he₀ : (r : ℂ)*fourier (-1) x*fourier (-1) y = ap := by rw [hF]; congr 2; ring
  have he₁ : (r : ℂ)*fourier (-1) x*fourier 1 y = bp := by rw [hF]; congr 2; ring
  have he₂ : (r : ℂ)*fourier 1 x*fourier (-1) y = bm := by rw [hF]; congr 2; ring
  have he₃ : (r : ℂ)*fourier 1 x*fourier 1 y = am := by rw [hF]; congr 2; ring
  have ha : P ap*P am = ((∏' n : ℕ, canonicalQFactorModSq lam (1/2) (u+v) n : ℝ) : ℂ) :=
    q_mehler_angular_factor lam (1/2) (u+v) hlam (by norm_num)
  have hb : P bp*P bm = ((∏' n : ℕ, canonicalQFactorModSq lam (1/2) (u-v) n : ℝ) : ℂ) :=
    q_mehler_angular_factor lam (1/2) (u-v) hlam (by norm_num)
  change P ((r : ℂ)^2) * ((P ((r : ℂ)*fourier (-1) x*fourier (-1) y))⁻¹ *
      (P ((r : ℂ)*fourier (-1) x*fourier 1 y))⁻¹) *
      ((P ((r : ℂ)*fourier 1 x*fourier (-1) y))⁻¹ * (P ((r : ℂ)*fourier 1 x*fourier 1 y))⁻¹) = _
  rw [hr₂,hP,he₀,he₁,he₂,he₃]
  have hperm (a b c d B : ℂ) : B*(a⁻¹*b⁻¹)*(c⁻¹*d⁻¹) = B/((a*d)*(b*c)) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hperm,ha,hb]
  simp only [canonicalQHalfMehler,Complex.ofReal_div,Complex.ofReal_mul]

#print axioms canonical_q_circle_half_mehler_calibration

end SixBirdsBH.Replica
