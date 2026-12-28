import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Finite q-binomial coefficients for the q-Hermite probability
measure and its Mehler transform. -/
noncomputable section
open Finset Polynomial
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalQPochhammerPrefix (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, (1-q^(j+1))

private theorem qPoch_zero (q : ℝ) : canonicalQPochhammerPrefix q 0 = 1 := by
  simp [canonicalQPochhammerPrefix]

theorem canonical_q_pochhammer_prefix_succ (q : ℝ) (n : ℕ) :
    canonicalQPochhammerPrefix q (n+1) = canonicalQPochhammerPrefix q n * (1-q^(n+1)) := by
  exact prod_range_succ _ _

theorem canonical_q_pochhammer_prefix_pos {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n : ℕ) :
    0 < canonicalQPochhammerPrefix q n :=
  prod_pos fun j _ => sub_pos.mpr (pow_lt_one₀ h₀ h₁ (by omega))

def canonicalQChoose (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then canonicalQPochhammerPrefix q n /
    (canonicalQPochhammerPrefix q k * canonicalQPochhammerPrefix q (n-k)) else 0

theorem canonical_q_choose_zero {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n : ℕ) :
    canonicalQChoose q n 0 = 1 := by
  simp [canonicalQChoose,qPoch_zero,(canonical_q_pochhammer_prefix_pos h₀ h₁ n).ne']

private theorem qChoose_self {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n : ℕ) :
    canonicalQChoose q n n = 1 := by
  simp [canonicalQChoose,qPoch_zero,(canonical_q_pochhammer_prefix_pos h₀ h₁ n).ne']

theorem canonical_q_pascal {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n k : ℕ) :
    canonicalQChoose q (n+1) (k+1) =
      canonicalQChoose q n (k+1) + q^(n-k)*canonicalQChoose q n k := by
  by_cases hk : k+1 ≤ n
  · let j := n-(k+1)
    have hn : n = k+1+j := by dsimp [j]; omega
    have hj₁ : n+1-(k+1) = j+1 := by omega
    have hj₂ : n-k = j+1 := by omega
    have hP (m : ℕ) := (canonical_q_pochhammer_prefix_pos h₀ h₁ m).ne'
    have hpow (m : ℕ) : (1-q^(m+1)) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ h₀ h₁ (by omega))).ne'
    unfold canonicalQChoose
    rw [if_pos (by omega : k+1 ≤ n+1),if_pos hk,if_pos (by omega : k ≤ n),hj₁,hj₂]
    change _ = _ + q^(j+1)*(_ / (canonicalQPochhammerPrefix q k * canonicalQPochhammerPrefix q (j+1)))
    rw [canonical_q_pochhammer_prefix_succ q n,canonical_q_pochhammer_prefix_succ q k,
      canonical_q_pochhammer_prefix_succ q j]
    simp only [show n-(k+1) = j from rfl]
    have he : n+1 = (k+1)+(j+1) := by omega
    rw [he,pow_add]
    field_simp [hP,hpow]
    ring
  · by_cases he : k = n
    · subst k
      have h : canonicalQChoose q n (n+1) = 0 := by simp [canonicalQChoose]
      rw [qChoose_self h₀ h₁,h,qChoose_self h₀ h₁]
      simp
    · have hlt : n < k := by omega
      simp [canonicalQChoose,not_le.mpr hlt,
        show ¬k+1 ≤ n by omega,show ¬k+1 ≤ n+1 by omega]

def canonicalQBinomialPolynomial (q : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ j ∈ range n, (1+C (q^j)*X)

/-- Coefficients of the finite product in the actual Pochhammer
normalization. In particular this identity includes zero outside the degree. -/
theorem canonical_q_binomial_coeff {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n k : ℕ) :
    (canonicalQBinomialPolynomial q n).coeff k = q^(k.choose 2)*canonicalQChoose q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [canonicalQBinomialPolynomial,canonical_q_choose_zero h₀ h₁]
    | succ k => simp [canonicalQBinomialPolynomial,canonicalQChoose,coeff_one]
  | succ n ih =>
    have hP : canonicalQBinomialPolynomial q (n+1) =
        canonicalQBinomialPolynomial q n + C (q^n)*(canonicalQBinomialPolynomial q n * X) := by
      unfold canonicalQBinomialPolynomial
      rw [prod_range_succ,mul_add,mul_one]
      ring
    rw [hP,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [ih,canonical_q_choose_zero h₀ h₁]
    | succ k =>
      rw [coeff_mul_X,ih,ih,canonical_q_pascal h₀ h₁,mul_add,add_left_cancel_iff,← mul_assoc,← pow_add]
      by_cases hk : k ≤ n
      · rw [← mul_assoc,← pow_add]
        congr 2
        rw [show (k+1).choose 2 = k.choose 2 + k by
          simpa [Nat.choose_one_right,add_comm] using Nat.choose_succ_succ k 1]
        omega
      · simp [canonicalQChoose,hk]

theorem canonical_q_binomial_eval {R : Type*} [CommRing R] (f : ℝ →+* R)
    {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q < 1) (n : ℕ) (z : R) :
    (∏ j ∈ range n, (1+f q^j*z)) =
      ∑ k ∈ range (n+1), f q^(k.choose 2)*f (canonicalQChoose q n k)*z^k := by
  have hD : (canonicalQBinomialPolynomial q n).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [canonical_q_binomial_coeff h₀ h₁,canonicalQChoose,if_neg (not_le.mpr hk),mul_zero]
  have h := congrArg (Polynomial.eval₂ f z)
    ((canonicalQBinomialPolynomial q n).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hD))
  simp only [eval₂_finset_sum,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_pow,map_mul,
    canonical_q_binomial_coeff h₀ h₁] at h
  simpa only [canonicalQBinomialPolynomial,eval₂_finset_prod,eval₂_add,
    eval₂_one,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_pow] using h

#print axioms canonical_q_pochhammer_prefix_pos
#print axioms canonical_q_pascal
#print axioms canonical_q_binomial_coeff
#print axioms canonical_q_binomial_eval

end SixBirdsBH.Replica
