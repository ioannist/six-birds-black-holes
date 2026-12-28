import SixBirdsBH.Replica.CanonicalQBinomial
import Mathlib.Data.Complex.Basic

/-! Bilateral finite product for the q-Hermite spectral density. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

private theorem q_power_sum (n : ℕ) : ∑ j ∈ range n, (j+1) = (n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih]
    simpa [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ (n+1) 1).symm

private theorem twice_choose_two (k : ℕ) : 2*((k.choose 2 : ℕ) : ℤ) = (k : ℤ)*((k : ℤ)-1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : (k+1).choose 2 = k.choose 2 + k := by
      simpa [Nat.choose_one_right,add_comm] using Nat.choose_succ_succ k 1
    rw [h]
    push_cast
    nlinarith

theorem canonical_q_bilateral_exponent (n k : ℕ) :
    ((k.choose 2 : ℕ) : ℤ) + (((n+1).choose 2 : ℕ) : ℤ) - (n : ℤ)*k =
      ((k : ℤ)-n)*((k : ℤ)-n-1)/2 := by
  have h := twice_choose_two k
  have h' := twice_choose_two (n+1)
  push_cast at h'
  have he : 2 * (((k.choose 2 : ℕ) : ℤ) + (((n+1).choose 2 : ℕ) : ℤ) - (n : ℤ)*k) =
      ((k : ℤ)-n)*((k : ℤ)-n-1) := by nlinarith
  rw [← he]
  omega

/-- The finite Jacobi product, including all bilateral Fourier
coefficients before taking any infinite-product limit. -/
theorem canonical_q_jacobi_finite {q : ℝ} (h₀ : 0 < q) (h₁ : q < 1)
    (n : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (∏ j ∈ range n, (1-z*(q : ℂ)^j)*(1-z⁻¹*(q : ℂ)^(j+1))) =
      ∑ k ∈ range (2*n+1), (-z)^((k : ℤ)-n) *
        (q : ℂ)^(((k : ℤ)-n)*((k : ℤ)-n-1)/2) * (canonicalQChoose q (2*n) k : ℂ) := by
  let a := (q : ℂ)
  let t := -z/a^n
  let m := (n+1).choose 2
  let P := ∏ j ∈ range n, (1-z*a^j)*(1-z⁻¹*a^(j+1))
  have ha : a ≠ 0 := by
    change (q : ℂ) ≠ 0
    exact_mod_cast h₀.ne'
  have hscale : (-z)^n/a^m ≠ 0 := div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz)) (pow_ne_zero _ ha)
  have hleft : (∏ j ∈ range n, (1+a^j*t)) =
      (∏ j ∈ range n, (1-z⁻¹*a^(j+1)))*((-z)^n/a^m) := by
    rw [← prod_range_reflect (fun j => 1+a^j*t) n]
    calc
      _ = ∏ j ∈ range n, (1-z⁻¹*a^(j+1))*(-z/a^(j+1)) := by
        apply prod_congr rfl
        intro j hj
        have h : n-1-j+(j+1)=n := by have := mem_range.mp hj; omega
        have ha' : a^n = a^(n-1-j)*a^(j+1) := by rw [← pow_add,h]
        unfold t
        rw [ha']
        field_simp [ha,hz]
        ring
      _ = _ := by
        rw [prod_mul_distrib,prod_div_distrib,prod_const,card_range,prod_pow_eq_pow_sum]
        rw [q_power_sum]
  have hright : (∏ j ∈ range n, (1+a^(n+j)*t)) = ∏ j ∈ range n, (1-z*a^j) := by
    apply prod_congr rfl
    intro j _
    unfold t
    rw [pow_add]
    field_simp [ha]
    ring
  have hsplit : (∏ j ∈ range (2*n), (1+a^j*t)) = P*((-z)^n/a^m) := by
    rw [two_mul,prod_range_add,hleft,hright]
    unfold P
    rw [prod_mul_distrib]
    ac_rfl
  have he := canonical_q_binomial_eval Complex.ofRealHom h₀.le h₁ (2*n) t
  change (∏ j ∈ range (2*n), (1+a^j*t)) =
    ∑ k ∈ range (2*n+1), a^(k.choose 2)*(canonicalQChoose q (2*n) k : ℂ)*t^k at he
  rw [hsplit] at he
  change P = _
  rw [← eq_div_iff hscale] at he
  rw [he, sum_div]
  apply sum_congr rfl
  intro k _
  let b := -z
  have hb : b ≠ 0 := neg_ne_zero.mpr hz
  change (a^(k.choose 2)*(canonicalQChoose q (2*n) k : ℂ)*(b/a^n)^k)/(b^n/a^m) =
    b^((k : ℤ)-n)*a^(((k : ℤ)-n)*((k : ℤ)-n-1)/2)*(canonicalQChoose q (2*n) k : ℂ)
  rw [← canonical_q_bilateral_exponent, zpow_natCast_sub_natCast₀ hb, zpow_sub₀ ha, zpow_add₀ ha]
  norm_cast
  rw [div_pow]
  field_simp [ha,hb]
  ring

#print axioms canonical_q_jacobi_finite

end SixBirdsBH.Replica
