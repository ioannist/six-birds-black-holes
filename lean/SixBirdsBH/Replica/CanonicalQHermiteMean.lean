import SixBirdsBH.Replica.CanonicalQWeightFourier

/-! The continuous q-Hermite polynomials have the vacuum mean on
the literal q-product spectral density. -/
noncomputable section
open Finset MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalCircleQHermite {T : ℝ} (lam : ℝ) (n : ℕ) (θ : AddCircle T) : ℂ :=
  ∑ j ∈ range (n+1), (canonicalQChoose (canonicalHeatQ lam) n j : ℂ)*fourier ((n : ℤ)-2*j) θ

private theorem q_alternating_sum_zero (lam : ℝ) (hlam : 0 < lam) (n r : ℕ) (hr : r < n) :
    (∑ j ∈ range (n+1), (canonicalQChoose (canonicalHeatQ lam) n j : ℂ)*
      canonicalQJacobiAmplitude lam ((j : ℤ)-r)) = 0 := by
  let q := canonicalHeatQ lam
  let a := (q : ℂ)
  let t := (-1 : ℂ)/a^r
  let c := (-1 : ℂ)^(-(r : ℤ))*a^((r+1).choose 2)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have ha : a ≠ 0 := by
    change (q : ℂ) ≠ 0
    exact_mod_cast hq₀.ne'
  have hb : ∑ j ∈ range (n+1), a^(j.choose 2)*(canonicalQChoose q n j : ℂ)*t^j = 0 := by
    have h := canonical_q_binomial_eval Complex.ofRealHom hq₀.le hq₁ n t
    change (∏ j ∈ range n, (1+a^j*t)) =
      ∑ j ∈ range (n+1), a^(j.choose 2)*(canonicalQChoose q n j : ℂ)*t^j at h
    rw [← h]
    apply prod_eq_zero (mem_range.mpr hr)
    unfold t
    field_simp [ha]
    ring
  calc
    _ = c*(∑ j ∈ range (n+1), a^(j.choose 2)*(canonicalQChoose q n j : ℂ)*t^j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold canonicalQJacobiAmplitude canonicalQJacobiExponent
      change (canonicalQChoose q n j : ℂ)*((-1 : ℂ)^((j : ℤ)-r)*
        a^(((j : ℤ)-r)*((j : ℤ)-r-1)/2)) =
        c*(a^(j.choose 2)*(canonicalQChoose q n j : ℂ)*t^j)
      rw [← canonical_q_bilateral_exponent,zpow_sub₀ ha,zpow_add₀ ha,
        sub_eq_add_neg,zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      simp only [← Nat.cast_mul (α := ℤ),zpow_natCast]
      unfold c t
      rw [div_pow]
      field_simp [ha]
      ring
    _ = 0 := by rw [hb,mul_zero]

theorem canonical_q_hermite_circle_mean {T : ℝ} [Fact (0 < T)] (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    (∫ θ : AddCircle T, canonicalQCircleWeight lam θ * canonicalCircleQHermite lam n θ ∂haarAddCircle) =
      if n = 0 then 1 else 0 := by
  have hX (k : ℤ) : Integrable (fun θ : AddCircle T => canonicalQCircleWeight lam θ*fourier k θ)
      haarAddCircle :=
    ((canonical_q_circle_weight_continuous lam hlam).mul (fourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold canonicalCircleQHermite
  simp_rw [mul_sum,mul_left_comm (canonicalQCircleWeight lam _)]
  rw [integral_finset_sum _ (fun j _ => (hX _).const_mul _)]
  simp_rw [integral_const_mul]
  rcases Nat.even_or_odd n with ⟨r,hr⟩ | ⟨r,hr⟩
  · have hn : n = 2*r := by omega
    subst n
    rw [hn]
    have hμ (j : ℕ) :
        (∫ θ : AddCircle T, canonicalQCircleWeight lam θ*fourier ((↑(2*r : ℕ) : ℤ)-2*(j : ℤ)) θ ∂haarAddCircle) =
          (canonicalQJacobiAmplitude lam ((j : ℤ)-r)-canonicalQJacobiAmplitude lam (((j : ℤ)-r)+1))/2 := by
      have he : ((2*r : ℕ) : ℤ)-2*j = -2*((j : ℤ)-r) := by push_cast; ring
      rw [he,canonical_q_circle_even_moment lam hlam]
    simp_rw [hμ]
    cases r with
    | zero =>
      norm_num [canonicalQChoose,canonicalQPochhammerPrefix,canonicalQJacobiAmplitude,canonicalQJacobiExponent]
    | succ r =>
      simp only [show 2*(r+1) ≠ 0 by omega,if_false]
      have hf (a b c : ℂ) : a*((b-c)/2) = (a*b-a*c)/2 := by ring
      simp_rw [hf,← sum_div,sum_sub_distrib]
      have h₀ := q_alternating_sum_zero lam hlam (2*(r+1)) (r+1) (by omega)
      have h₁ := q_alternating_sum_zero lam hlam (2*(r+1)) r (by omega)
      simp_rw [show ∀ j : ℕ, (j : ℤ) - ↑(r+1) + 1 = (j : ℤ)-r by intro j; omega]
      rw [h₀,h₁,sub_self,zero_div]
  · have hn : n = 2*r+1 := by omega
    subst n
    have hμ (j : ℕ) :
        (∫ θ : AddCircle T, canonicalQCircleWeight lam θ*fourier ((↑(2*r+1 : ℕ) : ℤ)-2*(j : ℤ)) θ ∂haarAddCircle) = 0 := by
      have he : ((2*r+1 : ℕ) : ℤ)-2*j = 2*((r : ℤ)-j)+1 := by push_cast; ring
      rw [he,canonical_q_circle_odd_moment lam hlam]
    simp only [hμ,mul_zero,sum_const_zero,show 2*r+1 ≠ 0 by omega,if_false]

#print axioms canonical_q_hermite_circle_mean

end SixBirdsBH.Replica
