/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.CanonicalCurrentObservation

/-!
# Certified Inverse-Root Polynomial and Formed-Domain Reconstruction Error (A3.2 Module 2)

Certifies the exact rational inverse-square-root polynomial scheme of
`scripts/check_canonical_current_bins.py` uniformly over all formed samples `q ∈ E_op`
without commuting-perturbation or unitary-reconstruction assumptions:
binomial weights `b_j` and `P_K(x)`, derivative identity `d/dx((1 - x) P_K(x)^2) = -(2K+1) b_K x^K P_K(x)`,
spectral approximation `0 ≤ 1/√λ - (1/c₀) P_K(1 - λ/c) ≤ B q^{K+1}`, noncommuting Lipschitz
bound `c₀ / m²`, before-input `CurrentRootPlan`, and the formed-domain checkpoint
`‖reconstructFromDigits eW plan (formedDigits q) - (U_0₄ q).val‖ ≤ acc ∧ ‖Û‖ ≤ 2`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.CanonicalCurrent

open MeasureTheory Set Filter Real Matrix SixBirdsQGGR
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.CanonicalFormationBall
open SixBirdsBH.Replica.Gravitational.CanonicalFormedHaar
open SixBirdsBH.Replica.Gravitational.CanonicalPacketFrame
open SixBirdsBH.Replica.Gravitational.PacketOperational
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators Matrix.Norms.L2Operator

set_option maxHeartbeats 800000

/-! ### Section 1: Binomial Weights and Exact Scalar Residual Identity -/

/-- Exact rational binomial coefficients `b_0 = 1`, `b_{j+1} = b_j * (2j + 1) / (2j + 2)`. -/
def binomWeight : ℕ → ℚ
  | 0 => 1
  | j + 1 => binomWeight j * ((2 * (j : ℚ) + 1) / (2 * (j : ℚ) + 2))

theorem binomWeight_pos : ∀ j : ℕ, 0 < binomWeight j
  | 0 => by norm_num [binomWeight]
  | j + 1 => by
      unfold binomWeight
      exact mul_pos (binomWeight_pos j) (div_pos (by positivity) (by positivity))

theorem binomWeight_le_one : ∀ j : ℕ, binomWeight j ≤ 1
  | 0 => by norm_num [binomWeight]
  | j + 1 => by
      unfold binomWeight
      have h1 := binomWeight_le_one j
      have h2 : (2 * (j : ℚ) + 1) / (2 * (j : ℚ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by linarith)

theorem binomWeight_recurrence (j : ℕ) :
    2 * ((j : ℝ) + 1) * (binomWeight (j + 1) : ℝ) = (2 * (j : ℝ) + 1) * (binomWeight j : ℝ) := by
  have hq : 2 * ((j : ℚ) + 1) * binomWeight (j + 1) = (2 * (j : ℚ) + 1) * binomWeight j := by
    change 2 * ((j : ℚ) + 1) * (binomWeight j * ((2 * (j : ℚ) + 1) / (2 * (j : ℚ) + 2))) =
      (2 * (j : ℚ) + 1) * binomWeight j
    have hne : (2 * (j : ℚ) + 2) ≠ 0 := by positivity
    field_simp [hne]
  exact_mod_cast hq

/-- Truncated binomial series `P_K(x) = ∑_{j=0}^K b_j x^j`. -/
def invSqrtPoly (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (binomWeight j : ℝ) * x ^ j

/-- Derivative of `P_K(x)`. -/
def invSqrtPolyDeriv (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (binomWeight j : ℝ) * ((j : ℝ) * x ^ (j - 1))

theorem hasDerivAt_invSqrtPoly (K : ℕ) (x : ℝ) :
    HasDerivAt (invSqrtPoly K) (invSqrtPolyDeriv K x) x := by
  unfold invSqrtPoly invSqrtPolyDeriv
  have hterm : ∀ j ∈ Finset.range (K + 1),
      HasDerivAt (fun t : ℝ => (binomWeight j : ℝ) * t ^ j)
        ((binomWeight j : ℝ) * ((j : ℝ) * x ^ (j - 1))) x := fun j _ =>
    (hasDerivAt_pow j x).const_mul (binomWeight j : ℝ)
  simpa using HasDerivAt.fun_sum hterm

theorem invSqrtPoly_zero (K : ℕ) : invSqrtPoly K 0 = 1 := by
  unfold invSqrtPoly
  rw [Finset.sum_range_succ']
  simp [binomWeight]

theorem invSqrtPoly_ge_one {K : ℕ} {x : ℝ} (hx : 0 ≤ x) : 1 ≤ invSqrtPoly K x := by
  unfold invSqrtPoly
  rw [Finset.sum_range_succ']
  have hnn : 0 ≤ ∑ k ∈ Finset.range K, (binomWeight (k + 1) : ℝ) * x ^ (k + 1) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Rat.cast_nonneg.mpr (binomWeight_pos (k + 1)).le) (pow_nonneg hx _)
  have h0 : (binomWeight 0 : ℝ) * x ^ 0 = 1 := by simp [binomWeight]
  linarith

/-- Algebraic core identity: `2 (1 - x) P_K'(x) - P_K(x) = -(2K + 1) b_K x^K`. -/
lemma invSqrtPoly_ode (K : ℕ) (x : ℝ) :
    2 * (1 - x) * invSqrtPolyDeriv K x - invSqrtPoly K x =
      -((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * x ^ K) := by
  have hsplit : 2 * (1 - x) * invSqrtPolyDeriv K x =
      (∑ j ∈ Finset.range (K + 1), 2 * (j : ℝ) * (binomWeight j : ℝ) * x ^ (j - 1)) -
      (∑ j ∈ Finset.range (K + 1), 2 * (j : ℝ) * (binomWeight j : ℝ) * x ^ j) := by
    unfold invSqrtPolyDeriv
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ]; ring
  have hshift : ∑ j ∈ Finset.range (K + 1), 2 * (j : ℝ) * (binomWeight j : ℝ) * x ^ (j - 1) =
      ∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * (binomWeight j : ℝ) * x ^ j := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrec := binomWeight_recurrence j
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, hrec]
  have hsub2 : ∑ j ∈ Finset.range (K + 1), 2 * (j : ℝ) * (binomWeight j : ℝ) * x ^ j =
      (∑ j ∈ Finset.range K, 2 * (j : ℝ) * (binomWeight j : ℝ) * x ^ j) +
        2 * (K : ℝ) * (binomWeight K : ℝ) * x ^ K :=
    Finset.sum_range_succ _ K
  have hP : invSqrtPoly K x =
      (∑ j ∈ Finset.range K, (binomWeight j : ℝ) * x ^ j) + (binomWeight K : ℝ) * x ^ K :=
    Finset.sum_range_succ _ K
  rw [hsplit, hshift, hsub2, hP]
  have hcancel : (∑ j ∈ Finset.range K, (2 * (j : ℝ) + 1) * (binomWeight j : ℝ) * x ^ j) -
      (∑ j ∈ Finset.range K, 2 * (j : ℝ) * (binomWeight j : ℝ) * x ^ j) =
      ∑ j ∈ Finset.range K, (binomWeight j : ℝ) * x ^ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- Exact derivative identity: `d/dx ((1 - x) P_K(x)^2) = -(2K + 1) b_K x^K P_K(x)`. -/
theorem hasDerivAt_one_sub_mul_invSqrtPoly_sq (K : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - t) * (invSqrtPoly K t) ^ 2)
      (-((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * x ^ K * invSqrtPoly K x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun t : ℝ => (invSqrtPoly K t) ^ 2)
      (2 * invSqrtPoly K x * invSqrtPolyDeriv K x) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_invSqrtPoly K x).pow 2
  have hprod := h1.mul h2
  have heq : -((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * x ^ K * invSqrtPoly K x) =
      -1 * invSqrtPoly K x ^ 2 + (1 - x) * (2 * invSqrtPoly K x * invSqrtPolyDeriv K x) := by
    have hode := invSqrtPoly_ode K x
    linear_combination -(invSqrtPoly K x) * hode
  rw [heq]
  exact hprod

/-- Explicit nonnegative residual polynomial `R_K(x) = ∑_{j=0}^K ((2K+1) b_K b_j / (K+j+1)) x^{K+j+1}`. -/
def invSqrtResidual (K : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    ((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) / ((K : ℝ) + (j : ℝ) + 1)) *
      x ^ (K + j + 1)

theorem hasDerivAt_invSqrtResidual (K : ℕ) (x : ℝ) :
    HasDerivAt (invSqrtResidual K)
      ((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * x ^ K * invSqrtPoly K x) x := by
  unfold invSqrtResidual
  have hterm : ∀ j ∈ Finset.range (K + 1),
      HasDerivAt (fun t : ℝ =>
        ((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) / ((K : ℝ) + (j : ℝ) + 1)) *
          t ^ (K + j + 1))
        ((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) * x ^ (K + j)) x := fun j _ => by
    have hd := (hasDerivAt_pow (K + j + 1) x).const_mul
      ((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) / ((K : ℝ) + (j : ℝ) + 1))
    convert hd using 1
    have hne : ((K : ℝ) + (j : ℝ) + 1) ≠ 0 := by positivity
    have hcast : ((K + j + 1 : ℕ) : ℝ) = (K : ℝ) + (j : ℝ) + 1 := by push_cast; ring
    rw [Nat.add_sub_cancel, hcast]
    field_simp [hne]
  have hsum := HasDerivAt.fun_sum hterm
  have hval : (2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * x ^ K * invSqrtPoly K x =
      ∑ j ∈ Finset.range (K + 1),
        (2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) * x ^ (K + j) := by
    unfold invSqrtPoly
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hval]
  exact hsum

/-- Exact polynomial identity `(1 - x) P_K(x)^2 + R_K(x) = 1` for all `x ∈ ℝ`. -/
theorem one_sub_mul_invSqrtPoly_sq_add_residual (K : ℕ) (x : ℝ) :
    (1 - x) * (invSqrtPoly K x) ^ 2 + invSqrtResidual K x = 1 := by
  let f : ℝ → ℝ := fun t => (1 - t) * (invSqrtPoly K t) ^ 2 + invSqrtResidual K t
  have hderiv : ∀ t : ℝ, deriv f t = 0 := fun t => by
    have hd : HasDerivAt f
        (-((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * t ^ K * invSqrtPoly K t) +
          (2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * t ^ K * invSqrtPoly K t) t :=
      (hasDerivAt_one_sub_mul_invSqrtPoly_sq K t).add (hasDerivAt_invSqrtResidual K t)
    rw [hd.deriv]; ring
  have hdiff : Differentiable ℝ f := fun t =>
    ((hasDerivAt_one_sub_mul_invSqrtPoly_sq K t).add (hasDerivAt_invSqrtResidual K t)).differentiableAt
  have hconst : f x = f 0 := is_const_of_deriv_eq_zero hdiff hderiv x 0
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    rw [invSqrtPoly_zero, sub_zero, one_pow, one_mul]
    have hr0 : invSqrtResidual K 0 = 0 := by
      unfold invSqrtResidual
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zero_pow (by omega), mul_zero]
    rw [hr0, add_zero]
  exact hconst.trans hf0

/-- Exact scalar residual bound: `0 ≤ 1 - (1 - x) P_K(x)^2 ≤ x^{K+1}` for `x ∈ [0, 1]`. -/
theorem invSqrtPoly_residual_bounds (K : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - (1 - x) * (invSqrtPoly K x) ^ 2 ∧
    1 - (1 - x) * (invSqrtPoly K x) ^ 2 ≤ x ^ (K + 1) := by
  have heq : 1 - (1 - x) * (invSqrtPoly K x) ^ 2 = invSqrtResidual K x := by
    linarith [one_sub_mul_invSqrtPoly_sq_add_residual K x]
  rw [heq]
  have hcoeff_nn : ∀ j : ℕ, 0 ≤ (2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) /
      ((K : ℝ) + (j : ℝ) + 1) := fun j =>
    div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Rat.cast_nonneg.mpr (binomWeight_pos K).le)) (Rat.cast_nonneg.mpr (binomWeight_pos j).le))
      (by positivity)
  have hsum_one : ∑ j ∈ Finset.range (K + 1),
      (2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) / ((K : ℝ) + (j : ℝ) + 1) = 1 := by
    have h1 := one_sub_mul_invSqrtPoly_sq_add_residual K 1
    simp only [sub_self, zero_mul, zero_add] at h1
    simpa [invSqrtResidual] using h1
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hcoeff_nn j) (pow_nonneg hx0 _)
  · calc invSqrtResidual K x
        ≤ ∑ j ∈ Finset.range (K + 1),
            ((2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) / ((K : ℝ) + (j : ℝ) + 1)) *
              x ^ (K + 1) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hcoeff_nn j)
          exact pow_le_pow_of_le_one hx0 hx1 (by omega)
      _ = (∑ j ∈ Finset.range (K + 1),
            (2 * (K : ℝ) + 1) * (binomWeight K : ℝ) * (binomWeight j : ℝ) / ((K : ℝ) + (j : ℝ) + 1)) *
            x ^ (K + 1) := (Finset.sum_mul _ _ _).symm
      _ = x ^ (K + 1) := by rw [hsum_one, one_mul]

/-- Exact scalar inverse-square-root approximation on `[m, c]` (`c = c₀²`):
`0 ≤ 1/√λ - (1/c₀) P_K(1 - λ/c) ≤ B * (1 - m/c)^{K+1}` and `0 ≤ (1/c₀) P_K(1 - λ/c) ≤ B`. -/
theorem scalar_invSqrtPoly_approx {c₀ m lam : ℝ} (hc₀ : 0 < c₀) (hm : 0 < m)
    (hlo : m ≤ lam) (hhi : lam ≤ c₀ ^ 2) (K : ℕ) :
    let B : ℝ := max 1 (1 / m)
    let q : ℝ := 1 - m / c₀ ^ 2
    0 ≤ (1 / c₀) * invSqrtPoly K (1 - lam / c₀ ^ 2) ∧
    (1 / c₀) * invSqrtPoly K (1 - lam / c₀ ^ 2) ≤ B ∧
    |(1 / c₀) * invSqrtPoly K (1 - lam / c₀ ^ 2) - (Real.sqrt lam)⁻¹| ≤ B * q ^ (K + 1) := by
  intro B q
  have hlam : 0 < lam := hm.trans_le hlo
  have hc : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
  set x : ℝ := 1 - lam / c₀ ^ 2
  have hx0 : 0 ≤ x := sub_nonneg.mpr ((div_le_one hc).mpr hhi)
  have hxq : x ≤ q := by
    dsimp only [x, q]
    linarith [div_le_div_of_nonneg_right hlo hc.le]
  have hq1 : q ≤ 1 := sub_le_self 1 (div_nonneg hm.le hc.le)
  have hx1 : x ≤ 1 := hxq.trans hq1
  have h1x : 1 - x = lam / c₀ ^ 2 := by dsimp only [x]; ring
  have hsqrt1x : Real.sqrt (1 - x) = Real.sqrt lam / c₀ := by
    rw [h1x, Real.sqrt_div hlam.le, Real.sqrt_sq hc₀.le]
  have hP_pos : 0 < invSqrtPoly K x := lt_of_lt_of_le zero_lt_one (invSqrtPoly_ge_one hx0)
  obtain ⟨hres_nn, hres_le⟩ := invSqrtPoly_residual_bounds K hx0 hx1
  have hsqrt1x_pos : 0 < Real.sqrt (1 - x) := by rw [hsqrt1x]; exact div_pos (Real.sqrt_pos.mpr hlam) hc₀
  have hdiff_id : (Real.sqrt lam)⁻¹ - (1 / c₀) * invSqrtPoly K x =
      (1 - (1 - x) * (invSqrtPoly K x) ^ 2) / (Real.sqrt lam * (1 + Real.sqrt (1 - x) * invSqrtPoly K x)) := by
    have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by rw [h1x]; positivity)
    have hden1 : 1 + Real.sqrt (1 - x) * invSqrtPoly K x ≠ 0 := by positivity
    have hden2 : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have hfac : 1 - (1 - x) * (invSqrtPoly K x) ^ 2 =
        (1 - Real.sqrt (1 - x) * invSqrtPoly K x) * (1 + Real.sqrt (1 - x) * invSqrtPoly K x) := by
      nlinarith [hsq]
    rw [hfac, mul_div_mul_right _ _ hden1, hsqrt1x]
    field_simp [hden2, hc₀.ne']
  have hdiff_nn : 0 ≤ (Real.sqrt lam)⁻¹ - (1 / c₀) * invSqrtPoly K x := by
    rw [hdiff_id]; exact div_nonneg hres_nn (by positivity)
  have hB_ge_inv_sqrt : (Real.sqrt lam)⁻¹ ≤ B := by
    have h1 : (Real.sqrt lam)⁻¹ ≤ (Real.sqrt m)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hlo)
    have h2 : (Real.sqrt m)⁻¹ ≤ B := by
      by_cases hm1 : 1 ≤ m
      · have hsq1 : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
        exact ((inv_le_one₀ (Real.sqrt_pos.mpr hm)).mpr hsq1).trans (le_max_left _ _)
      · have hm_lt : m ≤ 1 := le_of_not_ge hm1
        have hmsq : m ≤ Real.sqrt m := by
          have := Real.le_sqrt hm.le hm.le
          exact this.mpr (by nlinarith)
        exact ((inv_anti₀ hm hmsq).trans_eq (one_div m).symm).trans (le_max_right _ _)
    exact h1.trans h2
  have hdiff_le : (Real.sqrt lam)⁻¹ - (1 / c₀) * invSqrtPoly K x ≤ B * q ^ (K + 1) := by
    rw [hdiff_id]
    have hden_ge : Real.sqrt lam ≤ Real.sqrt lam * (1 + Real.sqrt (1 - x) * invSqrtPoly K x) := by
      have : 1 ≤ 1 + Real.sqrt (1 - x) * invSqrtPoly K x := by nlinarith [hsqrt1x_pos, hP_pos]
      nlinarith [Real.sqrt_pos.mpr hlam]
    calc (1 - (1 - x) * (invSqrtPoly K x) ^ 2) /
            (Real.sqrt lam * (1 + Real.sqrt (1 - x) * invSqrtPoly K x))
        ≤ x ^ (K + 1) / Real.sqrt lam :=
          div_le_div₀ (pow_nonneg hx0 _) hres_le (Real.sqrt_pos.mpr hlam) hden_ge
      _ = (Real.sqrt lam)⁻¹ * x ^ (K + 1) := by rw [div_eq_inv_mul]
      _ ≤ B * q ^ (K + 1) :=
          mul_le_mul hB_ge_inv_sqrt (pow_le_pow_left₀ hx0 hxq (K + 1)) (pow_nonneg hx0 _)
            ((inv_pos.mpr (Real.sqrt_pos.mpr hlam)).le.trans hB_ge_inv_sqrt)
  refine ⟨by positivity, ?_, ?_⟩
  · linarith
  · rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    exact hdiff_le

/-! ### Section 2: Matrix Polynomial Functional Calculus & Noncommuting Lipschitz Bound -/

section MatrixPolynomial

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Rational matrix polynomial `P_{c₀, K}(M) = (1/c₀) ∑_{j=0}^K b_j (I - M/c₀²)^j`. -/
def matInvSqrtPoly (c₀ : ℕ) (K : ℕ) (M : CMatrix I I) : CMatrix I I :=
  let invC0 : ℂ := ((1 / (c₀ : ℚ) : ℚ) : ℂ)
  let invC : ℂ := ((1 / ((c₀ : ℚ) ^ 2) : ℚ) : ℂ)
  invC0 • ∑ j ∈ Finset.range (K + 1), ((binomWeight j : ℚ) : ℂ) • (1 - invC • M) ^ j

private lemma unitary_conj_pow (U : Matrix.unitaryGroup I ℂ) (D : CMatrix I I) :
    ∀ j : ℕ, (U.val * D * U.valᴴ) ^ j = U.val * D ^ j * U.valᴴ
  | 0 => by simp only [pow_zero, Matrix.mul_one]; exact (Matrix.mem_unitaryGroup_iff.mp U.property).symm
  | j + 1 => by
      rw [pow_succ, pow_succ, unitary_conj_pow U D j]
      have hUU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
      calc (U.val * D ^ j * U.valᴴ) * (U.val * D * U.valᴴ)
          = U.val * D ^ j * (U.valᴴ * U.val) * D * U.valᴴ := by noncomm_ring
        _ = U.val * (D ^ j * D) * U.valᴴ := by rw [hUU]; noncomm_ring

private lemma diagonal_pow (d : I → ℂ) :
    ∀ j : ℕ, (diagonal d) ^ j = diagonal (fun k => (d k) ^ j)
  | 0 => by ext i k; by_cases hik : i = k <;> simp [hik]
  | j + 1 => by
      rw [pow_succ, diagonal_pow d j, Matrix.diagonal_mul_diagonal]
      ext i k; by_cases hik : i = k <;> simp [hik, pow_succ]

/-- Spectral diagonalization of `matInvSqrtPoly c₀ K A` for any Hermitian `A`. -/
theorem matInvSqrtPoly_spectral {A : CMatrix I I} (hA : A.IsHermitian) (c₀ : ℕ) (K : ℕ) :
    let U := hA.eigenvectorUnitary
    matInvSqrtPoly c₀ K A =
      U.val * diagonal (fun k =>
        (((1 / (c₀ : ℝ)) * invSqrtPoly K (1 - hA.eigenvalues k / (c₀ : ℝ) ^ 2) : ℝ) : ℂ)) * U.valᴴ := by
  intro U
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hspec : A = U.val * diagonal (fun k => (hA.eigenvalues k : ℂ)) * U.valᴴ :=
    hA.spectral_theorem
  let invC0 : ℂ := ((1 / (c₀ : ℚ) : ℚ) : ℂ)
  let invC : ℂ := ((1 / ((c₀ : ℚ) ^ 2) : ℚ) : ℂ)
  let dX : I → ℂ := fun k => 1 - invC * (hA.eigenvalues k : ℂ)
  have hX : 1 - invC • A = U.val * diagonal dX * U.valᴴ := by
    have hd : diagonal dX = 1 - invC • diagonal (fun k => (hA.eigenvalues k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, dX]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hUU, ← hspec]
  unfold matInvSqrtPoly
  dsimp only
  change invC0 • ∑ j ∈ Finset.range (K + 1), ((binomWeight j : ℚ) : ℂ) • (1 - invC • A) ^ j = _
  rw [hX]
  simp_rw [unitary_conj_pow U (diagonal dX), diagonal_pow dX]
  have hsum : ∑ j ∈ Finset.range (K + 1),
      ((binomWeight j : ℚ) : ℂ) • (U.val * diagonal (fun k => (dX k) ^ j) * U.valᴴ) =
      U.val * (∑ j ∈ Finset.range (K + 1),
        ((binomWeight j : ℚ) : ℂ) • diagonal (fun k => (dX k) ^ j)) * U.valᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    unfold invSqrtPoly
    have hinvC0 : invC0 = ((1 / (c₀ : ℝ) : ℝ) : ℂ) := by dsimp only [invC0]; push_cast; rfl
    have hinvC : invC = ((1 / (c₀ : ℝ) ^ 2 : ℝ) : ℂ) := by dsimp only [invC]; push_cast; rfl
    rw [hinvC0, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdX : dX i = ((1 - hA.eigenvalues i / (c₀ : ℝ) ^ 2 : ℝ) : ℂ) := by
      dsimp only [dX]; rw [hinvC]; push_cast; ring
    rw [hdX]
    push_cast; ring
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Spectral diagonalization of `(CFC.sqrt A)⁻¹` for positive definite `A`. -/
theorem inv_cfc_sqrt_spectral {A : CMatrix I I} (hA : A.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    (CFC.sqrt A)⁻¹ =
      U.val * diagonal (fun k => (((Real.sqrt (hA.isHermitian.eigenvalues k))⁻¹ : ℝ) : ℂ)) * U.valᴴ := by
  intro U
  have hH := hA.isHermitian
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hUU' : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hsqrt : CFC.sqrt A =
      U.val * Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) * U.valᴴ := by
    let S : CMatrix I I := U.val * Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) * U.valᴴ
    have hA_nn : (0 : CMatrix I I) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef
    have hS_psd : S.PosSemidef := by
      have hd : (Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ))).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun k => Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
      have h1 := hd.mul_mul_conjTranspose_same U.val
      simpa [S, Matrix.mul_assoc] using h1
    have hS_nn : (0 : CMatrix I I) ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS_psd
    have hS_sq : S * S = A := by
      have hdd : Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) *
          Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_pos i).le
        · simp [hij]
      calc S * S = U.val * (Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) *
              (U.valᴴ * U.val) *
              Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ))) * U.valᴴ := by
            dsimp only [S]; noncomm_ring
        _ = U.val * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * U.valᴴ := by
            rw [hUU', Matrix.mul_one, hdd]
        _ = A := hH.spectral_theorem.symm
    exact (CFC.sqrt_eq_iff A S hA_nn hS_nn).mpr hS_sq
  let Dinv : CMatrix I I := Matrix.diagonal (fun k => (((Real.sqrt (hH.eigenvalues k))⁻¹ : ℝ) : ℂ))
  have hmul : (U.val * Dinv * U.valᴴ) * CFC.sqrt A = 1 := by
    rw [hsqrt]
    have hdd : Dinv * Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < Real.sqrt (hH.eigenvalues i) := Real.sqrt_pos.mpr (hA.eigenvalues_pos i)
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact_mod_cast inv_mul_cancel₀ hpos.ne'
      · simp [hij]
    calc (U.val * Dinv * U.valᴴ) *
            (U.val * Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) * U.valᴴ)
        = U.val * Dinv * (U.valᴴ * U.val) *
            Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) * U.valᴴ := by noncomm_ring
      _ = U.val * (Dinv * Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ))) * U.valᴴ := by
          rw [hUU']; noncomm_ring
      _ = 1 := by rw [hdd, Matrix.mul_one, hUU]
  exact Matrix.inv_eq_left_inv hmul

/-- Spectral approximation for Hermitian `A` with spectrum in `[m, c₀²]`. -/
theorem matInvSqrtPoly_approx_inv_sqrt {A : CMatrix I I} (hA : A.IsHermitian)
    {c₀ : ℕ} (hc₀ : 0 < c₀) {m : ℝ} (hm : 0 < m) (hmc : m ≤ (c₀ : ℝ) ^ 2)
    (hlo : (A - m • (1 : CMatrix I I)).PosSemidef)
    (hhi : (((c₀ : ℝ) ^ 2) • (1 : CMatrix I I) - A).PosSemidef) (K : ℕ) :
    let B : ℝ := max 1 (1 / m)
    let q : ℝ := 1 - m / (c₀ : ℝ) ^ 2
    ‖(CFC.sqrt A)⁻¹‖ ≤ B ∧
    ‖matInvSqrtPoly c₀ K A‖ ≤ B ∧
    ‖matInvSqrtPoly c₀ K A - (CFC.sqrt A)⁻¹‖ ≤ B * q ^ (K + 1) := by
  intro B q
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀
  have hA_pd : A.PosDef := by
    have hm1 : (m • (1 : CMatrix I I)).PosDef := Matrix.PosDef.one.smul hm
    simpa using Matrix.PosDef.posSemidef_add hlo hm1
  have heig : ∀ k, m ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ (c₀ : ℝ) ^ 2 := fun k =>
    ⟨hermitian_eigenvalues_ge_of_posSemidef hA hlo k,
     hermitian_eigenvalues_le_of_posSemidef hA hhi k⟩
  let U : Matrix.unitaryGroup I ℂ := hA.eigenvectorUnitary
  let Ustar : Matrix.unitaryGroup I ℂ := ⟨U.valᴴ, by
    rw [Matrix.mem_unitaryGroup_iff']
    change U.valᴴᴴ * U.valᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp U.property⟩
  have hP := matInvSqrtPoly_spectral hA c₀ K
  have hI := inv_cfc_sqrt_spectral hA_pd
  have hB_nn : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hq_nn : 0 ≤ q :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hc₀R)).mpr hmc)
  refine ⟨?_, ?_, ?_⟩
  · change ‖(CFC.sqrt A)⁻¹‖ ≤ B
    rw [hI]
    change ‖U.val * Matrix.diagonal _ * Ustar.val‖ ≤ B
    rw [l2_opNorm_mul_unitary_right, l2_opNorm_mul_unitary_left, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hB_nn]
    intro k
    have hpos : 0 < Real.sqrt (hA.eigenvalues k) := Real.sqrt_pos.mpr (hm.trans_le (heig k).1)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    have h1 : (Real.sqrt (hA.eigenvalues k))⁻¹ ≤ (Real.sqrt m)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt (heig k).1)
    have h2 : (Real.sqrt m)⁻¹ ≤ B := by
      by_cases hm1 : 1 ≤ m
      · have hsq1 : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
        exact ((inv_le_one₀ (Real.sqrt_pos.mpr hm)).mpr hsq1).trans (le_max_left _ _)
      · have hm_lt : m ≤ 1 := le_of_not_ge hm1
        have hmsq : m ≤ Real.sqrt m := (Real.le_sqrt hm.le hm.le).mpr (by nlinarith)
        exact ((inv_anti₀ hm hmsq).trans_eq (one_div m).symm).trans (le_max_right _ _)
    exact h1.trans h2
  · rw [hP]
    change ‖U.val * Matrix.diagonal _ * Ustar.val‖ ≤ B
    rw [l2_opNorm_mul_unitary_right, l2_opNorm_mul_unitary_left, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hB_nn]
    intro k
    have hs := scalar_invSqrtPoly_approx hc₀R hm (heig k).1 (heig k).2 K
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2.1
  · have hsub : matInvSqrtPoly c₀ K A - (CFC.sqrt A)⁻¹ =
        U.val * Matrix.diagonal (fun k =>
          (((1 / (c₀ : ℝ)) * invSqrtPoly K (1 - hA.eigenvalues k / (c₀ : ℝ) ^ 2) -
            (Real.sqrt (hA.eigenvalues k))⁻¹ : ℝ) : ℂ)) * Ustar.val := by
      rw [hP, hI]
      change U.val * Matrix.diagonal _ * U.valᴴ - U.val * Matrix.diagonal _ * U.valᴴ = _
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub, l2_opNorm_mul_unitary_right, l2_opNorm_mul_unitary_left, Matrix.l2_opNorm_diagonal]
    have hBq_nn : 0 ≤ B * q ^ (K + 1) := mul_nonneg hB_nn (pow_nonneg hq_nn _)
    rw [pi_norm_le_iff_of_nonneg hBq_nn]
    intro k
    have hs := scalar_invSqrtPoly_approx hc₀R hm (heig k).1 (heig k).2 K
    have hnorm : ‖(((1 / (c₀ : ℝ)) * invSqrtPoly K (1 - hA.eigenvalues k / (c₀ : ℝ) ^ 2) -
        (Real.sqrt (hA.eigenvalues k))⁻¹ : ℝ) : ℂ)‖ =
        |(1 / (c₀ : ℝ)) * invSqrtPoly K (1 - hA.eigenvalues k / (c₀ : ℝ) ^ 2) -
          (Real.sqrt (hA.eigenvalues k))⁻¹| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    exact hs.2.2

/-- Noncommuting matrix power telescope: for any `X, Y` with `‖X‖ ≤ q`, `‖Y‖ ≤ q`,
`‖X^j - Y^j‖ ≤ j * q^(j-1) * ‖X - Y‖`. No commutativity assumed. -/
theorem l2_opNorm_pow_sub_pow_le {X Y : CMatrix I I} {q : ℝ} (hq : 0 ≤ q)
    (hX : ‖X‖ ≤ q) (hY : ‖Y‖ ≤ q) :
    ∀ j : ℕ, ‖X ^ j - Y ^ j‖ ≤ (j : ℝ) * q ^ (j - 1) * ‖X - Y‖
  | 0 => by simp
  | 1 => by simp
  | j + 2 => by
      have ih := l2_opNorm_pow_sub_pow_le hq hX hY (j + 1)
      have hdecomp : X ^ (j + 2) - Y ^ (j + 2) =
          X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y := by
        rw [pow_succ, pow_succ]; noncomm_ring
      have hXpow : ‖X ^ (j + 1)‖ ≤ q ^ (j + 1) := by
        clear ih hdecomp
        induction (j + 1) with
        | zero =>
            have hone : ‖(1 : CMatrix I I)‖ ≤ 1 := by
              have hd : (1 : CMatrix I I) = diagonal (fun _ => (1 : ℂ)) := Matrix.diagonal_one.symm
              rw [hd, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
              intro _; simp
            simpa using hone
        | succ n ihn =>
            rw [pow_succ, pow_succ]
            exact (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul ihn hX (norm_nonneg _) (pow_nonneg hq _))
      rw [hdecomp]
      have h1 : ‖X ^ (j + 1) * (X - Y)‖ ≤ q ^ (j + 1) * ‖X - Y‖ :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hXpow (norm_nonneg _))
      have h2 : ‖(X ^ (j + 1) - Y ^ (j + 1)) * Y‖ ≤
          (((j + 1 : ℕ) : ℝ) * q ^ j * ‖X - Y‖) * q :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul ih hY (norm_nonneg _) (by positivity))
      have htri := norm_add_le (X ^ (j + 1) * (X - Y)) ((X ^ (j + 1) - Y ^ (j + 1)) * Y)
      have halg : q ^ (j + 1) * ‖X - Y‖ + (((j + 1 : ℕ) : ℝ) * q ^ j * ‖X - Y‖) * q =
          ((j + 2 : ℕ) : ℝ) * q ^ (j + 1) * ‖X - Y‖ := by
        push_cast; rw [pow_succ]; ring
      change ‖X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y‖ ≤
        ((j + 2 : ℕ) : ℝ) * q ^ (j + 1) * ‖X - Y‖
      linarith

/-- Finite geometric-derivative sum bound: `∑_{j=0}^K j * q^(j-1) ≤ (1 - q)⁻²` for `0 ≤ q < 1`. -/
theorem sum_mul_pow_le_inv_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (j : ℝ) * q ^ (j - 1) ≤ (1 - q)⁻¹ ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set S : ℝ := ∑ j ∈ Finset.range (K + 1), (j : ℝ) * q ^ (j - 1)
  have hstep1 : (1 - q) * S ≤ ∑ j ∈ Finset.range K, q ^ j := by
    have hS : S = ∑ j ∈ Finset.range K, ((j : ℝ) + 1) * q ^ j := by
      dsimp only [S]; rw [Finset.sum_range_succ']; simp
    have hqS : q * S = ∑ j ∈ Finset.range K, ((j : ℝ) + 1) * q ^ (j + 1) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    have hdiff : (1 - q) * S = (∑ j ∈ Finset.range K, q ^ j) - (K : ℝ) * q ^ K := by
      have htele : ∑ j ∈ Finset.range K, (((j : ℝ) + 1) * q ^ j - ((j : ℝ) + 1) * q ^ (j + 1)) =
          (∑ j ∈ Finset.range K, q ^ j) - (K : ℝ) * q ^ K := by
        clear S hS hqS
        induction K with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
            push_cast; ring
      calc (1 - q) * S = S - q * S := by ring
        _ = (∑ j ∈ Finset.range K, ((j : ℝ) + 1) * q ^ j) -
              (∑ j ∈ Finset.range K, ((j : ℝ) + 1) * q ^ (j + 1)) := by rw [hqS, hS]
        _ = ∑ j ∈ Finset.range K, (((j : ℝ) + 1) * q ^ j - ((j : ℝ) + 1) * q ^ (j + 1)) :=
              (Finset.sum_sub_distrib _ _).symm
        _ = (∑ j ∈ Finset.range K, q ^ j) - (K : ℝ) * q ^ K := htele
    have hnn : 0 ≤ (K : ℝ) * q ^ K := mul_nonneg (Nat.cast_nonneg K) (pow_nonneg hq0 K)
    linarith
  have hstep2 : (1 - q) * (∑ j ∈ Finset.range K, q ^ j) ≤ 1 := by
    have hgeom : (1 - q) * (∑ j ∈ Finset.range K, q ^ j) = 1 - q ^ K := by
      clear S hstep1
      induction K with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [hgeom]; linarith [pow_nonneg hq0 K]
  have hsq : (1 - q) ^ 2 * S ≤ 1 := by
    calc (1 - q) ^ 2 * S = (1 - q) * ((1 - q) * S) := by ring
      _ ≤ (1 - q) * (∑ j ∈ Finset.range K, q ^ j) := mul_le_mul_of_nonneg_left hstep1 h1q.le
      _ ≤ 1 := hstep2
  calc S = (1 - q)⁻¹ ^ 2 * ((1 - q) ^ 2 * S) := by field_simp [h1q.ne']
    _ ≤ (1 - q)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 - q)⁻¹ ^ 2 := mul_one _

/-- **Noncommuting Matrix Polynomial Lipschitz Theorem:**
for any Hermitian `A, Ahat` both having spectrum in `[m, c₀²]` (`0 < m ≤ c₀²`),
`‖matInvSqrtPoly c₀ K Ahat - matInvSqrtPoly c₀ K A‖ ≤ (c₀ / m²) * ‖Ahat - A‖`. -/
theorem matInvSqrtPoly_lipschitz {A Ahat : CMatrix I I} (hA : A.IsHermitian) (hAhat : Ahat.IsHermitian)
    {c₀ : ℕ} (hc₀ : 0 < c₀) {m : ℝ} (hm : 0 < m) (hmc : m ≤ (c₀ : ℝ) ^ 2)
    (hAlo : (A - m • (1 : CMatrix I I)).PosSemidef)
    (hAhi : (((c₀ : ℝ) ^ 2) • (1 : CMatrix I I) - A).PosSemidef)
    (hB_lo : (Ahat - m • (1 : CMatrix I I)).PosSemidef)
    (hB_hi : (((c₀ : ℝ) ^ 2) • (1 : CMatrix I I) - Ahat).PosSemidef) (K : ℕ) :
    ‖matInvSqrtPoly c₀ K Ahat - matInvSqrtPoly c₀ K A‖ ≤ ((c₀ : ℝ) / m ^ 2) * ‖Ahat - A‖ := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := Nat.cast_pos.mpr hc₀
  have hc : (0 : ℝ) < (c₀ : ℝ) ^ 2 := sq_pos_of_pos hc₀R
  let invC0 : ℂ := ((1 / (c₀ : ℚ) : ℚ) : ℂ)
  let invC : ℂ := ((1 / ((c₀ : ℚ) ^ 2) : ℚ) : ℂ)
  let X : CMatrix I I := 1 - invC • A
  let Y : CMatrix I I := 1 - invC • Ahat
  set q : ℝ := 1 - m / (c₀ : ℝ) ^ 2
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hc).mpr hmc)
  have hq1 : q < 1 := by dsimp only [q]; linarith [div_pos hm hc]
  have hnorm_bound : ∀ {M : CMatrix I I} (hM : M.IsHermitian),
      (M - m • (1 : CMatrix I I)).PosSemidef →
      (((c₀ : ℝ) ^ 2) • (1 : CMatrix I I) - M).PosSemidef → ‖1 - invC • M‖ ≤ q := fun {M} hM hlo hhi => by
    let U : Matrix.unitaryGroup I ℂ := hM.eigenvectorUnitary
    let Ustar : Matrix.unitaryGroup I ℂ := ⟨U.valᴴ, by
      rw [Matrix.mem_unitaryGroup_iff']; change U.valᴴᴴ * U.valᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.property⟩
    have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    have hspec : M = U.val * diagonal (fun k => (hM.eigenvalues k : ℂ)) * U.valᴴ := hM.spectral_theorem
    have h1 : 1 - invC • M =
        U.val * diagonal (fun k => ((1 - hM.eigenvalues k / (c₀ : ℝ) ^ 2 : ℝ) : ℂ)) * Ustar.val := by
      have hd : diagonal (fun k => ((1 - hM.eigenvalues k / (c₀ : ℝ) ^ 2 : ℝ) : ℂ)) =
          1 - invC • diagonal (fun k => (hM.eigenvalues k : ℂ)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.one_apply_eq,
            Matrix.smul_apply, smul_eq_mul, invC]; push_cast; ring
        · simp [hij]
      rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hUU, ← hspec]
    rw [h1, l2_opNorm_mul_unitary_right, l2_opNorm_mul_unitary_left, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg hq0]
    intro k
    have hge := hermitian_eigenvalues_ge_of_posSemidef hM hlo k
    have hle := hermitian_eigenvalues_le_of_posSemidef hM hhi k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hc).mpr hle))]
    dsimp only [q]; linarith [div_le_div_of_nonneg_right hge hc.le]
  have hX_norm : ‖X‖ ≤ q := hnorm_bound hA hAlo hAhi
  have hY_norm : ‖Y‖ ≤ q := hnorm_bound hAhat hB_lo hB_hi
  have hYX_norm : ‖Y - X‖ = (1 / (c₀ : ℝ) ^ 2) * ‖Ahat - A‖ := by
    have heq : Y - X = -invC • (Ahat - A) := by ext i j; simp [X, Y]; ring
    have hinvC_norm : ‖invC‖ = 1 / (c₀ : ℝ) ^ 2 := by
      rw [show invC = ((1 / (c₀ : ℝ) ^ 2 : ℝ) : ℂ) by dsimp only [invC]; push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc)]
    rw [heq, norm_smul, norm_neg, hinvC_norm]
  have hdiff : matInvSqrtPoly c₀ K Ahat - matInvSqrtPoly c₀ K A =
      invC0 • ∑ j ∈ Finset.range (K + 1), ((binomWeight j : ℚ) : ℂ) • (Y ^ j - X ^ j) := by
    unfold matInvSqrtPoly; rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
  have hinvC0_norm : ‖invC0‖ = 1 / (c₀ : ℝ) := by
    rw [show invC0 = ((1 / (c₀ : ℝ) : ℝ) : ℂ) by dsimp only [invC0]; push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hc₀R)]
  rw [hdiff, norm_smul, hinvC0_norm]
  have hsum_le : ‖∑ j ∈ Finset.range (K + 1), ((binomWeight j : ℚ) : ℂ) • (Y ^ j - X ^ j)‖ ≤
      (∑ j ∈ Finset.range (K + 1), (j : ℝ) * q ^ (j - 1)) * ‖Y - X‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq (Finset.sum_mul _ _ _).symm)
    rw [norm_smul]
    have hb_norm : ‖((binomWeight j : ℚ) : ℂ)‖ ≤ 1 := by
      rw [show ((binomWeight j : ℚ) : ℂ) = ((binomWeight j : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Rat.cast_pos.mpr (binomWeight_pos j))]
      exact_mod_cast binomWeight_le_one j
    exact ((mul_le_mul_of_nonneg_right hb_norm (norm_nonneg _)).trans_eq (one_mul _)).trans
      (l2_opNorm_pow_sub_pow_le hq0 hY_norm hX_norm j)
  calc (1 / (c₀ : ℝ)) * ‖∑ j ∈ Finset.range (K + 1), ((binomWeight j : ℚ) : ℂ) • (Y ^ j - X ^ j)‖
      ≤ (1 / (c₀ : ℝ)) * ((∑ j ∈ Finset.range (K + 1), (j : ℝ) * q ^ (j - 1)) * ‖Y - X‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (1 / (c₀ : ℝ)) * ((1 - q)⁻¹ ^ 2 * ‖Y - X‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_mul_pow_le_inv_sq hq0 hq1 K) (norm_nonneg _)) (by positivity)
    _ = ((c₀ : ℝ) / m ^ 2) * ‖Ahat - A‖ := by
        rw [hYX_norm, show 1 - q = m / (c₀ : ℝ) ^ 2 by dsimp only [q]; ring]
        field_simp [hc₀R.ne', hm.ne']

end MatrixPolynomial

/-! ### Section 3: Before-Input Rational Plan & First Discriminating Checkpoint -/

section ReconstructionPlan

/-- Before-input rational discretization and polynomial-degree plan, fixed solely from
`(N, g', T', acc)` before observing any source sample `q`. -/
structure CurrentRootPlan (N : ℕ) (g' T' acc : ℚ) where
  c₀ : ℕ
  K : ℕ
  δ : ℚ
  hc₀_pos : 0 < c₀
  hδ_pos : 0 < δ
  hm : ℚ := min g' (1 / 2) / 2
  hB : ℚ := max 1 (1 / (min g' (1 / 2) / 2))
  hc_ge : max (T' + 1) (5 / 2) ≤ (c₀ : ℚ) ^ 2
  heps_le_m : 2 * (N : ℚ) * δ ≤ min g' (1 / 2) / 2
  heps_le_one : 2 * (N : ℚ) * δ ≤ 1
  heps_le_S : 2 * (N : ℚ) * δ ≤ acc / (4 * (max 1 (1 / (min g' (1 / 2) / 2))) ^ 2)
  heps_le_lip : ((c₀ : ℚ) / (min g' (1 / 2) / 2) ^ 2) * (2 * (N : ℚ) * δ) ≤
    acc / (16 * max 1 (1 / (min g' (1 / 2) / 2)) * (T' + 3))
  hpoly_le : max 1 (1 / (min g' (1 / 2) / 2)) *
      (1 - (min g' (1 / 2) / 2) / (c₀ : ℚ) ^ 2) ^ (K + 1) ≤
    acc / (16 * max 1 (1 / (min g' (1 / 2) / 2)) * (T' + 3))

/-- Existence of a valid before-input `CurrentRootPlan` for any valid rational budget
(`N ≥ 2`, `0 < g'`, `2 g' (N + 2) < T'`, `0 < acc ≤ 1`). -/
theorem exists_currentRootPlan {N : ℕ} (hN : 2 ≤ N) {g' T' acc : ℚ}
    (hg' : 0 < g') (hT' : 2 * g' * ((N : ℚ) + 2) < T') (hacc0 : 0 < acc) :
    Nonempty (CurrentRootPlan N g' T' acc) := by
  let m : ℚ := min g' (1 / 2) / 2
  have hm_pos : 0 < m := div_pos (lt_min hg' (by norm_num)) two_pos
  have hT'_pos : 0 < T' := lt_trans (by positivity) hT'
  let c₀ : ℕ := Nat.sqrt (Nat.ceil (max (T' + 1) (5 / 2))) + 1
  have hc₀_pos : 0 < c₀ := Nat.succ_pos _
  have hc_ge : max (T' + 1) (5 / 2) ≤ (c₀ : ℚ) ^ 2 := by
    have h1 : Nat.ceil (max (T' + 1) (5 / 2)) < c₀ ^ 2 := by
      dsimp only [c₀]; rw [sq]; exact Nat.lt_succ_sqrt _
    have h2 : max (T' + 1) (5 / 2) ≤ (Nat.ceil (max (T' + 1) (5 / 2)) : ℚ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max (T' + 1) (5 / 2)) : ℚ) ≤ ((c₀ ^ 2 : ℕ) : ℚ) := by exact_mod_cast h1.le
    exact h2.trans (by simpa using h3)
  let B : ℚ := max 1 (1 / m)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let tol : ℚ := acc / (8 * B * (T' + 3))
  have htol_pos : 0 < tol := div_pos hacc0 (by positivity)
  let lip : ℚ := (c₀ : ℚ) / m ^ 2
  have hlip_pos : 0 < lip := div_pos (Nat.cast_pos.mpr hc₀_pos) (sq_pos_of_pos hm_pos)
  let eps_g : ℚ := min m (min 1 (min (acc / (4 * B ^ 2)) (tol / (2 * lip))))
  have heps_pos : 0 < eps_g :=
    lt_min hm_pos (lt_min zero_lt_one (lt_min (div_pos hacc0 (by positivity))
      (div_pos htol_pos (mul_pos two_pos hlip_pos))))
  let δ : ℚ := eps_g / (2 * (N : ℚ))
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hδ_pos : 0 < δ := div_pos heps_pos (mul_pos two_pos hN_pos)
  have h2Nδ : 2 * (N : ℚ) * δ = eps_g := by dsimp only [δ]; field_simp [hN_pos.ne']
  -- Choose `K : ℕ` with `B * q^(K+1) ≤ tol / 2`
  let q : ℚ := 1 - m / (c₀ : ℚ) ^ 2
  have hm_lt_c : m < (c₀ : ℚ) ^ 2 := by
    have hm_le : m ≤ 1 / 4 := by
      have : min g' (1 / 2) ≤ 1 / 2 := min_le_right _ _
      dsimp only [m]; linarith
    have hc52 : (5 / 2 : ℚ) ≤ (c₀ : ℚ) ^ 2 := (le_max_right _ _).trans hc_ge
    linarith
  have hq0 : 0 < q := sub_pos.mpr ((div_lt_one (sq_pos_of_pos (Nat.cast_pos.mpr hc₀_pos))).mpr hm_lt_c)
  have hq1 : q < 1 := sub_lt_self 1 (div_pos hm_pos (sq_pos_of_pos (Nat.cast_pos.mpr hc₀_pos)))
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ((tol / (2 * B) : ℚ) : ℝ) from
    Rat.cast_pos.mpr (div_pos htol_pos (mul_pos two_pos hB_pos))) (show (q : ℝ) < 1 from by exact_mod_cast hq1)
  have hKq : B * q ^ (K + 1) ≤ acc / (16 * B * (T' + 3)) := by
    have hq_pow : (q : ℝ) ^ (K + 1) ≤ (q : ℝ) ^ K :=
      pow_le_pow_of_le_one (by exact_mod_cast hq0.le) (by exact_mod_cast hq1.le) (Nat.le_succ K)
    have h1 : (q : ℝ) ^ (K + 1) ≤ ((tol / (2 * B) : ℚ) : ℝ) := hq_pow.trans hK.le
    have h1q : q ^ (K + 1) ≤ tol / (2 * B) := by exact_mod_cast h1
    have h2 : B * q ^ (K + 1) ≤ tol / 2 := by
      calc B * q ^ (K + 1) ≤ B * (tol / (2 * B)) := mul_le_mul_of_nonneg_left h1q hB_pos.le
        _ = tol / 2 := by field_simp [hB_pos.ne']
    exact h2.trans_eq (by dsimp only [tol]; field_simp [hB_pos.ne']; ring)
  refine ⟨{
    c₀ := c₀, K := K, δ := δ, hc₀_pos := hc₀_pos, hδ_pos := hδ_pos, hc_ge := hc_ge
    heps_le_m := by rw [h2Nδ]; exact min_le_left _ _
    heps_le_one := by rw [h2Nδ]; exact (min_le_right _ _).trans (min_le_left _ _)
    heps_le_S := by rw [h2Nδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    heps_le_lip := by
      rw [h2Nδ]
      have h1 : eps_g ≤ tol / (2 * lip) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc lip * eps_g ≤ lip * (tol / (2 * lip)) := mul_le_mul_of_nonneg_left h1 hlip_pos.le
        _ = tol / 2 := by field_simp [hlip_pos.ne']
        _ = acc / (16 * B * (T' + 3)) := by dsimp only [tol]; field_simp [hB_pos.ne']; ring
    hpoly_le := hKq
  }⟩

/-- Pure-digit rational-complex matrix reconstruction `Û(digits) = P(Â) Ŝ P(R̂)` reindexed to `I`.
Depends ONLY on the finite digit vector and before-input plan (never on attainability or `U_0`). -/
def reconstructFromDigits {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (eW : Fin N ≃ I)
    (c₀ K : ℕ) (δ : ℚ) (digits : CurrentCoord N → ℤ) : CMatrix I I :=
  Matrix.reindex eW eW
    (matInvSqrtPoly c₀ K (decodeA δ digits) * decodeS δ digits *
      matInvSqrtPoly c₀ K (decodeR δ digits))

private lemma three_factor_opNorm_sub_le {I : Type*} [Fintype I] [DecidableEq I]
    (PA Ainv Shat S PR Rinv : CMatrix I I)
    {tol B eps Sbd : ℝ} (htol : 0 ≤ tol) (hB : 0 ≤ B) (heps : 0 ≤ eps) (hSbd : 0 ≤ Sbd)
    (hPA : ‖PA - Ainv‖ ≤ tol) (hPR : ‖PR - Rinv‖ ≤ tol) (hS : ‖Shat - S‖ ≤ eps)
    (hAinv : ‖Ainv‖ ≤ B) (hPRb : ‖PR‖ ≤ B) (hShat : ‖Shat‖ ≤ Sbd) (hSb : ‖S‖ ≤ Sbd) :
    ‖PA * Shat * PR - Ainv * S * Rinv‖ ≤ 2 * tol * Sbd * B + B ^ 2 * eps := by
  have hmul3 : ∀ X Y Z : CMatrix I I, ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := fun X Y Z =>
    (Matrix.l2_opNorm_mul (X * Y) Z).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul X Y) (norm_nonneg Z))
  have hdecomp : PA * Shat * PR - Ainv * S * Rinv =
      ((PA - Ainv) * Shat * PR + Ainv * (Shat - S) * PR) + Ainv * S * (PR - Rinv) := by
    noncomm_ring
  rw [hdecomp]
  have ht1 : ‖(PA - Ainv) * Shat * PR‖ ≤ tol * Sbd * B :=
    (hmul3 _ _ _).trans (mul_le_mul (mul_le_mul hPA hShat (norm_nonneg Shat) htol) hPRb
      (norm_nonneg PR) (mul_nonneg htol hSbd))
  have ht2 : ‖Ainv * (Shat - S) * PR‖ ≤ B * eps * B :=
    (hmul3 _ _ _).trans (mul_le_mul (mul_le_mul hAinv hS (norm_nonneg (Shat - S)) hB) hPRb
      (norm_nonneg PR) (mul_nonneg hB heps))
  have ht3 : ‖Ainv * S * (PR - Rinv)‖ ≤ B * Sbd * tol :=
    (hmul3 _ _ _).trans (mul_le_mul (mul_le_mul hAinv hSb (norm_nonneg S) hB) hPR
      (norm_nonneg (PR - Rinv)) (mul_nonneg hB hSbd))
  have htri1 : ‖((PA - Ainv) * Shat * PR + Ainv * (Shat - S) * PR) + Ainv * S * (PR - Rinv)‖ ≤
      ‖(PA - Ainv) * Shat * PR + Ainv * (Shat - S) * PR‖ + ‖Ainv * S * (PR - Rinv)‖ :=
    norm_add_le _ _
  have htri2 : ‖(PA - Ainv) * Shat * PR + Ainv * (Shat - S) * PR‖ ≤
      ‖(PA - Ainv) * Shat * PR‖ + ‖Ainv * (Shat - S) * PR‖ :=
    norm_add_le _ _
  linarith

/-- **First Discriminating Checkpoint (Formed-Domain Reconstruction Error Theorem):**
for ANY formed sample `q ∈ E_op` (real `g ≥ g'`, `T ≤ T'`), the pure-digit reconstruction
`Û(digits(q))` satisfies:
1. `‖reconstructFromDigits eW plan.c₀ plan.K plan.δ (digits q) - U_0(q)‖ ≤ acc`, and
2. `‖reconstructFromDigits eW plan.c₀ plan.K plan.δ (digits q)‖ ≤ 2` (when `acc ≤ 1`). -/
theorem reconstructFromDigits_formed_error_le {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (eW : Fin N ≃ I) {κ g T : ℝ} {g' T' acc : ℚ}
    (hκ : 0 < κ) (hg' : 0 < g') (hgg' : (g' : ℝ) ≤ g) (hTT' : T ≤ (T' : ℝ))
    (hacc0 : 0 < acc) (hacc1 : acc ≤ 1)
    (plan : CurrentRootPlan N g' T' acc)
    (q : spectralBoxEvent (opWeights (N := N) κ) × Sample (Fin N) (Fin 2))
    (hq : q.2 ∈ formation (opWeights (N := N) κ q.1) g T) :
    let d := encodeCurrentDigits plan.δ (physCurrentR κ q.1) (physCurrentA κ q) (physCurrentS κ q)
    let Uhat := reconstructFromDigits eW plan.c₀ plan.K plan.δ d
    let U0 := canonicalFullGramUnitary (opSquareFrameOn eW (opWeights (N := N) κ q.1))
      (opFormedBasis eW q.2)
    ‖Uhat - U0‖ ≤ (acc : ℝ) ∧ ‖Uhat‖ ≤ 2 := by
  intro d Uhat U0
  have hg : 0 < g := lt_of_lt_of_le (Rat.cast_pos.mpr hg') hgg'
  obtain ⟨hR_lo, hR_hi, hR_n, hA_lo, hA_hi, hA_n, _, hS_n⟩ :=
    formed_physical_current_bounds hκ hg q hq
  have hR_diag : physCurrentR κ q.1 = diagonal (fun i => (opWeights (N := N) κ q.1 i : ℂ)) :=
    physCurrentR_eq_diagonal hκ q.1
  have hdec := decode_current_opNorm_errors plan.hδ_pos (r := opWeights (N := N) κ q.1)
    (S := physCurrentS κ q) (physCurrentA_isHermitian κ q)
  rw [← hR_diag] at hdec
  set R := physCurrentR κ q.1
  set A := physCurrentA κ q
  set S := physCurrentS κ q
  set Rhat := decodeR plan.δ d
  set Ahat := decodeA plan.δ d
  set Shat := decodeS plan.δ d
  set eps : ℝ := 2 * (N : ℝ) * (plan.δ : ℝ)
  have hNδ_le : (N : ℝ) * (plan.δ : ℝ) ≤ eps := by
    have hnn : 0 ≤ (N : ℝ) * (plan.δ : ℝ) :=
      mul_nonneg (Nat.cast_nonneg N) (Rat.cast_nonneg.mpr plan.hδ_pos.le)
    dsimp only [eps]; linarith
  have hR_err : ‖Rhat - R‖ ≤ eps := hdec.1.trans hNδ_le
  have hA_err : ‖Ahat - A‖ ≤ eps := hdec.2.1.trans hNδ_le
  have hS_err : ‖Shat - S‖ ≤ eps := hdec.2.2.trans hNδ_le
  set m : ℝ := ((min g' (1 / 2) / 2 : ℚ) : ℝ)
  set B : ℝ := ((max 1 (1 / (min g' (1 / 2) / 2)) : ℚ) : ℝ)
  set c : ℝ := (plan.c₀ : ℝ) ^ 2
  have hm_pos : 0 < m := by
    dsimp only [m]; exact Rat.cast_pos.mpr (div_pos (lt_min hg' (by norm_num)) two_pos)
  have hB_eq : B = max 1 (1 / m) := by dsimp only [B, m]; push_cast; rfl
  have hB_pos : 0 < B := by rw [hB_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have heps_m : eps ≤ m := by
    have h := (Rat.cast_le (K := ℝ)).mpr plan.heps_le_m; dsimp only [eps, m]; push_cast at h ⊢; exact h
  have heps_1 : eps ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr plan.heps_le_one; dsimp only [eps]; push_cast at h ⊢; exact h
  have hc_T1 : (T' : ℝ) + 1 ≤ c := by
    have h := (Rat.cast_le (K := ℝ)).mpr ((le_max_left _ _).trans plan.hc_ge); dsimp only [c]; push_cast at h ⊢; exact h
  have hc_52 : (5 / 2 : ℝ) ≤ c := by
    have h := (Rat.cast_le (K := ℝ)).mpr ((le_max_right _ _).trans plan.hc_ge); dsimp only [c]; push_cast at h ⊢; exact h
  have hm_le_half : 2 * m ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr (min_le_right g' (1 / 2)); dsimp only [m]; push_cast at h ⊢; linarith
  have hm_le_g : 2 * m ≤ g := by
    have h := (Rat.cast_le (K := ℝ)).mpr (min_le_left g' (1 / 2)); dsimp only [m]; push_cast at h ⊢; linarith
  have hmc : m ≤ c := by linarith
  have hlo_mono : ∀ {M : CMatrix (Fin N) (Fin N)} {a b : ℝ},
      (M - a • 1).PosSemidef → b ≤ a → (M - b • 1).PosSemidef := fun {M a b} hM hba => by
    rw [show M - b • 1 = (M - a • 1) + (a - b) • (1 : CMatrix (Fin N) (Fin N)) by rw [sub_smul]; abel]
    exact hM.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hba))
  have hhi_mono : ∀ {M : CMatrix (Fin N) (Fin N)} {a b : ℝ},
      (a • 1 - M).PosSemidef → a ≤ b → (b • 1 - M).PosSemidef := fun {M a b} hM hab => by
    rw [show b • 1 - M = (a • 1 - M) + (b - a) • (1 : CMatrix (Fin N) (Fin N)) by rw [sub_smul]; abel]
    exact hM.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab))
  have hR_m := hlo_mono hR_lo (by linarith : m ≤ 1 / 2)
  have hR_c := hhi_mono hR_hi (by linarith : (3 / 2 : ℝ) ≤ c)
  have hA_m := hlo_mono hA_lo (by linarith : m ≤ g)
  have hA_c := hhi_mono hA_hi (by linarith : T ≤ c)
  have hRhat_p := hermitian_sandwich_perturb (physCurrentR_isHermitian κ q.1) (decodeR_isHermitian plan.δ d) hR_lo hR_hi hR_err
  have hRhat_m := hlo_mono hRhat_p.1 (by linarith : m ≤ 1 / 2 - eps)
  have hRhat_c := hhi_mono hRhat_p.2 (by linarith : 3 / 2 + eps ≤ c)
  have hAhat_p := hermitian_sandwich_perturb (physCurrentA_isHermitian κ q) (decodeA_isHermitian plan.δ d) hA_lo hA_hi hA_err
  have hAhat_m := hlo_mono hAhat_p.1 (by linarith : m ≤ g - eps)
  have hAhat_c := hhi_mono hAhat_p.2 (by linarith : T + eps ≤ c)
  have hA_app := matInvSqrtPoly_approx_inv_sqrt (physCurrentA_isHermitian κ q) plan.hc₀_pos hm_pos hmc hA_m hA_c plan.K
  have hR_app := matInvSqrtPoly_approx_inv_sqrt (physCurrentR_isHermitian κ q.1) plan.hc₀_pos hm_pos hmc hR_m hR_c plan.K
  have hRhat_app := matInvSqrtPoly_approx_inv_sqrt (decodeR_isHermitian plan.δ d) plan.hc₀_pos hm_pos hmc hRhat_m hRhat_c plan.K
  have hA_lip := matInvSqrtPoly_lipschitz (physCurrentA_isHermitian κ q) (decodeA_isHermitian plan.δ d)
    plan.hc₀_pos hm_pos hmc hA_m hA_c hAhat_m hAhat_c plan.K
  have hR_lip := matInvSqrtPoly_lipschitz (physCurrentR_isHermitian κ q.1) (decodeR_isHermitian plan.δ d)
    plan.hc₀_pos hm_pos hmc hR_m hR_c hRhat_m hRhat_c plan.K
  have hT_nn : 0 ≤ T := (norm_nonneg A).trans hA_n
  have hT3_pos : 0 < (T' : ℝ) + 3 := by linarith
  set tol : ℝ := (acc : ℝ) / (8 * B * ((T' : ℝ) + 3))
  have htol_nn : 0 ≤ tol := div_nonneg (Rat.cast_nonneg.mpr hacc0.le) (by positivity)
  have hrhs_tol : ((acc / (16 * max 1 (1 / (min g' (1 / 2) / 2)) * (T' + 3)) : ℚ) : ℝ) = tol / 2 := by
    dsimp only [tol, B]; push_cast; field_simp [hB_pos.ne', hT3_pos.ne']; ring
  have hpoly_bd : B * (1 - m / c) ^ (plan.K + 1) ≤ tol / 2 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr plan.hpoly_le
    have hlhs : B * (1 - m / c) ^ (plan.K + 1) =
        ((max 1 (1 / (min g' (1 / 2) / 2)) * (1 - (min g' (1 / 2) / 2) / (plan.c₀ : ℚ) ^ 2) ^ (plan.K + 1) : ℚ) : ℝ) := by
      dsimp only [B, m, c]; push_cast; rfl
    linarith
  have hlip_bd : ((plan.c₀ : ℝ) / m ^ 2) * eps ≤ tol / 2 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr plan.heps_le_lip
    have hlhs : ((plan.c₀ : ℝ) / m ^ 2) * eps =
        ((((plan.c₀ : ℚ) / (min g' (1 / 2) / 2) ^ 2) * (2 * (N : ℚ) * plan.δ) : ℚ) : ℝ) := by
      dsimp only [m, eps]; push_cast; rfl
    linarith
  have hPA_err : ‖matInvSqrtPoly plan.c₀ plan.K Ahat - (CFC.sqrt A)⁻¹‖ ≤ tol := by
    calc ‖matInvSqrtPoly plan.c₀ plan.K Ahat - (CFC.sqrt A)⁻¹‖
        ≤ ‖matInvSqrtPoly plan.c₀ plan.K Ahat - matInvSqrtPoly plan.c₀ plan.K A‖ +
            ‖matInvSqrtPoly plan.c₀ plan.K A - (CFC.sqrt A)⁻¹‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ((plan.c₀ : ℝ) / m ^ 2) * ‖Ahat - A‖ + B * (1 - m / c) ^ (plan.K + 1) := by
            rw [← hB_eq] at hA_app; exact add_le_add hA_lip hA_app.2.2
      _ ≤ ((plan.c₀ : ℝ) / m ^ 2) * eps + tol / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hA_err (by positivity)) hpoly_bd
      _ ≤ tol := by linarith
  have hPR_err : ‖matInvSqrtPoly plan.c₀ plan.K Rhat - (CFC.sqrt R)⁻¹‖ ≤ tol := by
    calc ‖matInvSqrtPoly plan.c₀ plan.K Rhat - (CFC.sqrt R)⁻¹‖
        ≤ ‖matInvSqrtPoly plan.c₀ plan.K Rhat - matInvSqrtPoly plan.c₀ plan.K R‖ +
            ‖matInvSqrtPoly plan.c₀ plan.K R - (CFC.sqrt R)⁻¹‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ((plan.c₀ : ℝ) / m ^ 2) * ‖Rhat - R‖ + B * (1 - m / c) ^ (plan.K + 1) := by
            rw [← hB_eq] at hR_app; exact add_le_add hR_lip hR_app.2.2
      _ ≤ ((plan.c₀ : ℝ) / m ^ 2) * eps + tol / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hR_err (by positivity)) hpoly_bd
      _ ≤ tol := by linarith
  have hShat_norm : ‖Shat‖ ≤ (T' : ℝ) + 3 := by
    have h1 := norm_sub_norm_le Shat S; linarith [hS_n, hTT', hS_err, heps_1]
  have hS_norm' : ‖S‖ ≤ (T' : ℝ) + 3 := by linarith [hS_n, hTT']
  have hAinv_B : ‖(CFC.sqrt A)⁻¹‖ ≤ B := by rw [hB_eq]; exact hA_app.1
  have hPRhat_B : ‖matInvSqrtPoly plan.c₀ plan.K Rhat‖ ≤ B := by rw [hB_eq]; exact hRhat_app.2.1
  have heps_nn : 0 ≤ eps := (norm_nonneg (Shat - S)).trans hS_err
  have h3fac : ‖matInvSqrtPoly plan.c₀ plan.K Ahat * Shat * matInvSqrtPoly plan.c₀ plan.K Rhat -
      (CFC.sqrt A)⁻¹ * S * (CFC.sqrt R)⁻¹‖ ≤ (acc : ℝ) := by
    have hbase := three_factor_opNorm_sub_le
      (matInvSqrtPoly plan.c₀ plan.K Ahat) (CFC.sqrt A)⁻¹ Shat S
      (matInvSqrtPoly plan.c₀ plan.K Rhat) (CFC.sqrt R)⁻¹
      htol_nn hB_pos.le heps_nn hT3_pos.le hPA_err hPR_err hS_err hAinv_B hPRhat_B hShat_norm hS_norm'
    have heps_S : B ^ 2 * eps ≤ (acc : ℝ) / 4 := by
      have hq := (Rat.cast_le (K := ℝ)).mpr plan.heps_le_S
      have h1 : eps ≤ (acc : ℝ) / (4 * B ^ 2) := by
        have hl : eps = ((2 * (N : ℚ) * plan.δ : ℚ) : ℝ) := by dsimp only [eps]; push_cast; rfl
        have hr : ((acc / (4 * (max 1 (1 / (min g' (1 / 2) / 2))) ^ 2) : ℚ) : ℝ) =
            (acc : ℝ) / (4 * B ^ 2) := by dsimp only [B]; push_cast; rfl
        linarith
      calc B ^ 2 * eps ≤ B ^ 2 * ((acc : ℝ) / (4 * B ^ 2)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
        _ = (acc : ℝ) / 4 := by field_simp [hB_pos.ne']
    have htol_val : 2 * tol * ((T' : ℝ) + 3) * B = (acc : ℝ) / 4 := by
      dsimp only [tol]; field_simp [hB_pos.ne', hT3_pos.ne']; ring
    have hacc_nn : (0 : ℝ) ≤ (acc : ℝ) := Rat.cast_nonneg.mpr hacc0.le
    linarith only [hbase, heps_S, htol_val, hacc_nn]
  have hU0_eq : U0 = Matrix.reindex eW eW ((CFC.sqrt A)⁻¹ * S * (CFC.sqrt R)⁻¹) := by
    dsimp only [U0]
    rw [opSquareFrameOn_eq_reindex,
      show opFormedBasis eW q.2 = Matrix.reindex eW eW (opSafeBasis q.2) from rfl,
      reindex_canonicalFullGramUnitary]; rfl
  have hdiff_eq : Uhat - U0 = Matrix.reindex eW eW
      (matInvSqrtPoly plan.c₀ plan.K Ahat * Shat * matInvSqrtPoly plan.c₀ plan.K Rhat -
        (CFC.sqrt A)⁻¹ * S * (CFC.sqrt R)⁻¹) := by
    rw [hU0_eq]; dsimp only [Uhat, reconstructFromDigits]; ext i j; simp [Ahat, Shat, Rhat]
  have herr : ‖Uhat - U0‖ ≤ (acc : ℝ) := by
    rw [hdiff_eq, l2_opNorm_reindex]; exact h3fac
  have hU0_norm : ‖U0‖ ≤ 1 := by
    let U0g : Matrix.unitaryGroup I ℂ :=
      canonicalFullGramUnitaryGroup (opSquareFrameOn eW (opWeights (N := N) κ q.1))
        (opFormedBasis eW q.2) (opSquareFrameOn_posDef eW hκ q.1) (opFormedBasis_isUnit eW q.2)
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self U0g.val
    rw [show U0g.valᴴ * U0g.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U0g.property] at h1
    have hone : ‖(1 : CMatrix I I)‖ ≤ 1 := by
      have hd : (1 : CMatrix I I) = Matrix.diagonal (fun _ => (1 : ℂ)) := Matrix.diagonal_one.symm
      rw [hd, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp
    have hU0_g : U0 = U0g.val := rfl
    rw [hU0_g]; nlinarith [norm_nonneg U0g.val]
  have hacc1R : (acc : ℝ) ≤ 1 := by exact_mod_cast hacc1
  have hUhat_norm : ‖Uhat‖ ≤ 2 := by
    have := norm_sub_norm_le Uhat U0; linarith
  exact ⟨herr, hUhat_norm⟩

end ReconstructionPlan

end SixBirdsBH.Replica.Gravitational.CanonicalCurrent
