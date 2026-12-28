import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Own-Denominator Quotient Expansion and Physical Double-Cap Adapter

Establishes the exact analytic quotient expansion and double-cap representation for the
factor-one gravitational receiving coefficient:

1. `inv_add_expansion` and `norm_inv_add_remainder_le`: exact algebraic inverse identity
   `(Z + d)⁻¹ = Z⁻¹ - d / Z² + d² / Z³ - d³ / (Z³ * (Z + d))` with explicit cubic remainder bound
   `≤ 2 ‖d‖³ / ‖Z‖⁴` under `‖d‖ ≤ ‖Z‖ / 2`.
2. `ownReceivingQuotient`, `quotient_second_order_exact`, and `formal_mean_quotient_second_order_tendsto`:
   exact second-order expansion of `(F₀ + ε dA + ε² gA) / (Z + ε dZ + ε² gZ)` retaining all four
   terms (with bilinear covariance signs and NO spurious `1/2` factor), plus the formal-mean limit
   and the anti-collapse separation from the quotient of expectations `quotientOfExpectationsCoeff`.
3. `gravReceivingJ`: reusable complex receiving functional
   `J_grav(S, T; β) = g_F(S, T)/Z - F_0(S, T) g_Z(β)/Z² - C_{FZ}(S, T; β)/Z² + F_0(S, T) C_{ZZ}(β, β)/Z³`.
4. `capAlpha`, `capAlphaPrime`, `doubleCapPrefactor` (`z * (β - z)`, holomorphic and equal to
   `‖z‖²` at physical real time `z = β/2 + I t`), `doubleCapIntegral`,
   `doubleCapIntegral_ownReceiving_eq`, and `factorOneGravReceivingB2_eq_doubleCap`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaDirac

open Finset Filter Topology MeasureTheory
open scoped BigOperators

/-! ### Section 1: Exact Inverse Expansion & Cubic Remainder Bound -/

section InverseExpansion

/-- **Exact Algebraic Inverse Expansion:**
for any `Z, d : ℂ` with `Z ≠ 0` and `Z + d ≠ 0`,
`(Z + d)⁻¹ = Z⁻¹ - d / Z² + d² / Z³ - d³ / (Z³ * (Z + d))`. -/
theorem inv_add_expansion {Z d : ℂ} (hZ : Z ≠ 0) (hZd : Z + d ≠ 0) :
    (Z + d)⁻¹ = Z⁻¹ - d / Z ^ 2 + d ^ 2 / Z ^ 3 - d ^ 3 / (Z ^ 3 * (Z + d)) := by
  field_simp [hZ, hZd]; ring

/-- **Explicit Cubic Remainder Bound:**
if `0 < ‖Z‖` and `‖d‖ ≤ ‖Z‖ / 2`, then `Z + d ≠ 0` and
`‖d³ / (Z³ * (Z + d))‖ ≤ 2 * ‖d‖³ / ‖Z‖⁴`. -/
theorem norm_inv_add_remainder_le {Z d : ℂ} (hZ : 0 < ‖Z‖) (hd : ‖d‖ ≤ ‖Z‖ / 2) :
    Z + d ≠ 0 ∧ ‖d ^ 3 / (Z ^ 3 * (Z + d))‖ ≤ 2 * ‖d‖ ^ 3 / ‖Z‖ ^ 4 := by
  have hZd_lb : ‖Z‖ / 2 ≤ ‖Z + d‖ := by
    have htri : ‖Z‖ ≤ ‖Z + d‖ + ‖d‖ := by
      calc ‖Z‖ = ‖(Z + d) + (-d)‖ := by congr 1; ring
        _ ≤ ‖Z + d‖ + ‖-d‖ := norm_add_le _ _
        _ = ‖Z + d‖ + ‖d‖ := by rw [norm_neg]
    linarith
  have hZd_pos : 0 < ‖Z + d‖ := by linarith
  have hZd_ne : Z + d ≠ 0 := norm_pos_iff.mp hZd_pos
  refine ⟨hZd_ne, ?_⟩
  rw [norm_div, norm_mul, norm_pow, norm_pow]
  have hden_lb : ‖Z‖ ^ 3 * (‖Z‖ / 2) ≤ ‖Z‖ ^ 3 * ‖Z + d‖ :=
    mul_le_mul_of_nonneg_left hZd_lb (pow_nonneg hZ.le 3)
  have hden_pos : 0 < ‖Z‖ ^ 3 * (‖Z‖ / 2) := by positivity
  calc ‖d‖ ^ 3 / (‖Z‖ ^ 3 * ‖Z + d‖)
      ≤ ‖d‖ ^ 3 / (‖Z‖ ^ 3 * (‖Z‖ / 2)) := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg d) 3) hden_pos hden_lb
    _ = 2 * ‖d‖ ^ 3 / ‖Z‖ ^ 4 := by field_simp [hZ.ne']

end InverseExpansion

/-! ### Section 2: Own-Denominator Second-Order Quotient & Formal-Mean Bridge -/

section OwnQuotient

/-- **Own-Denominator Correlated Second-Order Receiving Quotient:**
`gF / Z - F₀ * gZ / Z² - C_FZ / Z² + F₀ * C_ZZ / Z³`.
Both bilinear covariance terms retain their exact signs with NO extra factor `1/2`. -/
def ownReceivingQuotient (F₀ gF gZ C_FZ C_ZZ Z : ℂ) : ℂ :=
  gF / Z - F₀ * gZ / Z ^ 2 - C_FZ / Z ^ 2 + F₀ * C_ZZ / Z ^ 3

/-- Uncorrelated quotient-of-expectations second-order coefficient `gF / Z - F₀ * gZ / Z²`. -/
def quotientOfExpectationsCoeff (F₀ gF gZ Z : ℂ) : ℂ :=
  gF / Z - F₀ * gZ / Z ^ 2

/-- **Anti-Collapse Separation from Quotient of Expectations:**
`ownReceivingQuotient` differs from `quotientOfExpectationsCoeff` by the exact correlated
covariance correction `-C_FZ / Z² + F₀ * C_ZZ / Z³`, which is nonzero whenever `Z * C_FZ ≠ F₀ * C_ZZ`. -/
theorem ownReceivingQuotient_sub_quotientOfExpectations (F₀ gF gZ C_FZ C_ZZ Z : ℂ) :
    ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z - quotientOfExpectationsCoeff F₀ gF gZ Z =
      -C_FZ / Z ^ 2 + F₀ * C_ZZ / Z ^ 3 := by
  unfold ownReceivingQuotient quotientOfExpectationsCoeff; ring

theorem ownReceivingQuotient_ne_quotientOfExpectations {F₀ gF gZ C_FZ C_ZZ Z : ℂ}
    (hZ : Z ≠ 0) (hne : Z * C_FZ ≠ F₀ * C_ZZ) :
    ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z ≠ quotientOfExpectationsCoeff F₀ gF gZ Z := by
  intro heq
  have hsub : -C_FZ / Z ^ 2 + F₀ * C_ZZ / Z ^ 3 = 0 := by
    rw [← ownReceivingQuotient_sub_quotientOfExpectations F₀ gF gZ C_FZ C_ZZ Z, heq, sub_self]
  have hmul : (F₀ * C_ZZ - Z * C_FZ) = 0 := by
    have h1 := congrArg (· * Z ^ 3) hsub
    have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
    have h2 : (-C_FZ / Z ^ 2 + F₀ * C_ZZ / Z ^ 3) * Z ^ 3 = F₀ * C_ZZ - Z * C_FZ := by
      field_simp [hZ]; ring
    dsimp only at h1; rw [h2, zero_mul] at h1; exact h1
  exact hne (sub_eq_zero.mp hmul).symm

/-- **Exact Perturbed Quotient Expansion with Explicit Remainder:**
for any complex amplitudes `(F₀, dA, gA)` and partition `(Z, dZ, gZ)` with `Z ≠ 0` and
`Z + ε dZ + ε² gZ ≠ 0`, expands `(F₀ + ε dA + ε² gA) / (Z + ε dZ + ε² gZ)` through `O(ε²)` with
explicit `O(|ε|³)` remainder. -/
theorem quotient_second_order_exact {F₀ dA gA Z dZ gZ ε : ℂ}
    (hZ : Z ≠ 0) (hden : Z + (ε * dZ + ε ^ 2 * gZ) ≠ 0) :
    (F₀ + ε * dA + ε ^ 2 * gA) / (Z + (ε * dZ + ε ^ 2 * gZ)) =
      F₀ / Z + ε * (dA / Z - F₀ * dZ / Z ^ 2) +
      ε ^ 2 * ownReceivingQuotient F₀ gA gZ (dA * dZ) (dZ ^ 2) Z +
      ε ^ 3 * (
        -(dA * gZ + gA * dZ) / Z ^ 2 +
        (2 * F₀ * dZ * gZ + dA * dZ ^ 2) / Z ^ 3 +
        ε * (-gA * gZ / Z ^ 2 + (F₀ * gZ ^ 2 + 2 * dA * dZ * gZ + gA * dZ ^ 2) / Z ^ 3) +
        ε ^ 2 * ((dA * gZ ^ 2 + 2 * gA * dZ * gZ) / Z ^ 3) +
        ε ^ 3 * (gA * gZ ^ 2 / Z ^ 3) -
        (F₀ + ε * dA + ε ^ 2 * gA) * (dZ + ε * gZ) ^ 3 / (Z ^ 3 * (Z + (ε * dZ + ε ^ 2 * gZ)))) := by
  unfold ownReceivingQuotient
  have hinv := inv_add_expansion hZ hden
  rw [div_eq_mul_inv, hinv]
  field_simp [hZ, hden]; ring

/-- **Formal-Mean Second-Order Quotient Limit (No Positive Probability Law Assumed):**
for any finite formal expectation weights `w : Fin K → ℂ` (arbitrary complex weights, no positivity
required) with `∑ k, w k = 1`, centered linear fluctuations `∑ k, w k * dA k = 0` and
`∑ k, w k * dZ k = 0`, mean second-order shifts `gF = ∑ k, w k * gA k` and `gZ = ∑ k, w k * gZ_k`,
and formal covariances `C_FZ = ∑ k, w k * (dA k * dZ k)` and `C_ZZ = ∑ k, w k * (dZ k)^2`, the
`ε²` coefficient of `∑ k, w k * ((F₀ + ε dA k + ε² gA k) / (Z + ε dZ k + ε² gZ_k))` equals
`ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z`. -/
theorem formal_mean_quotient_second_order_tendsto {K : ℕ}
    (w dA gA dZ gZ_k : Fin K → ℂ) (F₀ Z : ℂ) (hZ : Z ≠ 0)
    (hw_one : ∑ k : Fin K, w k = 1)
    (hdA_mean : ∑ k : Fin K, w k * dA k = 0)
    (hdZ_mean : ∑ k : Fin K, w k * dZ k = 0) :
    Tendsto (fun ε : ℂ =>
      ((∑ k : Fin K, w k * ((F₀ + ε * dA k + ε ^ 2 * gA k) / (Z + (ε * dZ k + ε ^ 2 * gZ_k k)))) - F₀ / Z) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (ownReceivingQuotient F₀ (∑ k : Fin K, w k * gA k) (∑ k : Fin K, w k * gZ_k k)
        (∑ k : Fin K, w k * (dA k * dZ k)) (∑ k : Fin K, w k * (dZ k) ^ 2) Z)) := by
  let gF : ℂ := ∑ k : Fin K, w k * gA k
  let gZ : ℂ := ∑ k : Fin K, w k * gZ_k k
  let C_FZ : ℂ := ∑ k : Fin K, w k * (dA k * dZ k)
  let C_ZZ : ℂ := ∑ k : Fin K, w k * (dZ k) ^ 2
  let rem_k : Fin K → ℂ → ℂ := fun k ε =>
    -(dA k * gZ_k k + gA k * dZ k) / Z ^ 2 +
    (2 * F₀ * dZ k * gZ_k k + dA k * (dZ k) ^ 2) / Z ^ 3 +
    ε * (-gA k * gZ_k k / Z ^ 2 + (F₀ * (gZ_k k) ^ 2 + 2 * dA k * dZ k * gZ_k k + gA k * (dZ k) ^ 2) / Z ^ 3) +
    ε ^ 2 * ((dA k * (gZ_k k) ^ 2 + 2 * gA k * dZ k * gZ_k k) / Z ^ 3) +
    ε ^ 3 * (gA k * (gZ_k k) ^ 2 / Z ^ 3) -
    (F₀ + ε * dA k + ε ^ 2 * gA k) * (dZ k + ε * gZ_k k) ^ 3 / (Z ^ 3 * (Z + (ε * dZ k + ε ^ 2 * gZ_k k)))
  have hden_ev : ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), ∀ k : Fin K, Z + (ε * dZ k + ε ^ 2 * gZ_k k) ≠ 0 := by
    have hcont : ∀ k : Fin K, ContinuousAt (fun ε : ℂ => Z + (ε * dZ k + ε ^ 2 * gZ_k k)) 0 := fun k => by fun_prop
    have hne0 : ∀ k : Fin K, ∀ᶠ ε : ℂ in 𝓝 (0 : ℂ), Z + (ε * dZ k + ε ^ 2 * gZ_k k) ≠ 0 := fun k =>
      (hcont k).eventually_ne (by simpa using hZ)
    exact Filter.eventually_all.mpr hne0
  have hrem_cont : ∀ k : Fin K, ContinuousAt (rem_k k) 0 := fun k => by
    have hden0 : Z ^ 3 * (Z + ((0 : ℂ) * dZ k + (0 : ℂ) ^ 2 * gZ_k k)) ≠ 0 := by
      simp [pow_ne_zero 3 hZ, hZ]
    have h1 : ContinuousAt (fun ε : ℂ => (F₀ + ε * dA k + ε ^ 2 * gA k) * (dZ k + ε * gZ_k k) ^ 3 /
        (Z ^ 3 * (Z + (ε * dZ k + ε ^ 2 * gZ_k k)))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hden0
    exact ContinuousAt.sub (by fun_prop) h1
  have hlim_rhs : Tendsto (fun ε : ℂ => ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z + ε * ∑ k : Fin K, w k * rem_k k ε)
      (𝓝[≠] 0) (𝓝 (ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z)) := by
    have hsum_lim : Tendsto (fun ε : ℂ => ∑ k : Fin K, w k * rem_k k ε) (𝓝 0) (𝓝 (∑ k : Fin K, w k * rem_k k 0)) :=
      tendsto_finset_sum _ fun k _ => (tendsto_const_nhds (x := w k)).mul (hrem_cont k).tendsto
    have h0 : Tendsto (fun ε : ℂ => ε * ∑ k : Fin K, w k * rem_k k ε) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0 : ℂ))).tendsto.mul hsum_lim
    have h1 := (tendsto_const_nhds (x := ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z)).add h0
    simpa only [add_zero] using h1.mono_left nhdsWithin_le_nhds
  refine hlim_rhs.congr' ?_
  filter_upwards [hden_ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hden hne
  have hne' : ε ≠ 0 := hne
  have hsum_eq : (∑ k : Fin K, w k * ((F₀ + ε * dA k + ε ^ 2 * gA k) / (Z + (ε * dZ k + ε ^ 2 * gZ_k k)))) =
      F₀ / Z + ε ^ 2 * ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z + ε ^ 3 * ∑ k : Fin K, w k * rem_k k ε := by
    have hpt : ∀ k : Fin K, w k * ((F₀ + ε * dA k + ε ^ 2 * gA k) / (Z + (ε * dZ k + ε ^ 2 * gZ_k k))) =
        w k * (F₀ / Z) + ε * ((w k * dA k) / Z - F₀ * (w k * dZ k) / Z ^ 2) +
        ε ^ 2 * ((w k * gA k) / Z - F₀ * (w k * gZ_k k) / Z ^ 2 - (w k * (dA k * dZ k)) / Z ^ 2 +
          F₀ * (w k * (dZ k) ^ 2) / Z ^ 3) +
        ε ^ 3 * (w k * rem_k k ε) := fun k => by
      rw [quotient_second_order_exact hZ (hden k)]; unfold ownReceivingQuotient; dsimp only [rem_k]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hlin : (∑ k : Fin K, ((w k * dA k) / Z - F₀ * (w k * dZ k) / Z ^ 2)) = 0 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hdA_mean, hdZ_mean]; ring
    have hquad : (∑ k : Fin K, ((w k * gA k) / Z - F₀ * (w k * gZ_k k) / Z ^ 2 - (w k * (dA k * dZ k)) / Z ^ 2 +
        F₀ * (w k * (dZ k) ^ 2) / Z ^ 3)) = ownReceivingQuotient F₀ gF gZ C_FZ C_ZZ Z := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
      unfold ownReceivingQuotient; rfl
    rw [hw_one, one_mul, hlin, mul_zero, add_zero, hquad]
  rw [hsum_eq]; field_simp [hne']; ring

/-- **Independent Two-Factor Formal-Mean Second-Order Product Limit (Zero Mixed Mean & `r²` Scale):**
under independent complex formal weights `w₁ k₁ * w₂ k₂` (no positivity assumed) with centered
linear fluctuations and relative common-`κ` scale `r : ℂ` on factor 2, the `ε²` coefficient of the
independent product formal expectation equals `Q₁ * (F₂ / Z₂) + r² * (F₁ / Z₁) * Q₂`, with NO
mixed `O(ε²)` cross-term and exact squared relative scale `r²`. -/
theorem formal_mean_two_factor_quotient_tendsto {K₁ K₂ : ℕ}
    (w₁ dA₁ gA₁ dZ₁ gZ₁ : Fin K₁ → ℂ) (F₁ Z₁ : ℂ) (hZ₁ : Z₁ ≠ 0)
    (hw₁ : ∑ k : Fin K₁, w₁ k = 1) (hdA₁ : ∑ k : Fin K₁, w₁ k * dA₁ k = 0)
    (hdZ₁ : ∑ k : Fin K₁, w₁ k * dZ₁ k = 0)
    (w₂ dA₂ gA₂ dZ₂ gZ₂ : Fin K₂ → ℂ) (F₂ Z₂ : ℂ) (hZ₂ : Z₂ ≠ 0)
    (hw₂ : ∑ k : Fin K₂, w₂ k = 1) (hdA₂ : ∑ k : Fin K₂, w₂ k * dA₂ k = 0)
    (hdZ₂ : ∑ k : Fin K₂, w₂ k * dZ₂ k = 0)
    (r : ℂ) :
    Tendsto (fun ε : ℂ =>
      ((∑ k₁ : Fin K₁, ∑ k₂ : Fin K₂, (w₁ k₁ * w₂ k₂) *
        (((F₁ + ε * dA₁ k₁ + ε ^ 2 * gA₁ k₁) / (Z₁ + (ε * dZ₁ k₁ + ε ^ 2 * gZ₁ k₁))) *
         ((F₂ + (r * ε) * dA₂ k₂ + (r * ε) ^ 2 * gA₂ k₂) / (Z₂ + ((r * ε) * dZ₂ k₂ + (r * ε) ^ 2 * gZ₂ k₂))))) -
        (F₁ / Z₁) * (F₂ / Z₂)) / ε ^ 2)
      (𝓝[≠] 0)
      (𝓝 (ownReceivingQuotient F₁ (∑ k, w₁ k * gA₁ k) (∑ k, w₁ k * gZ₁ k)
            (∑ k, w₁ k * (dA₁ k * dZ₁ k)) (∑ k, w₁ k * (dZ₁ k) ^ 2) Z₁ * (F₂ / Z₂) +
          r ^ 2 * (F₁ / Z₁) *
          ownReceivingQuotient F₂ (∑ k, w₂ k * gA₂ k) (∑ k, w₂ k * gZ₂ k)
            (∑ k, w₂ k * (dA₂ k * dZ₂ k)) (∑ k, w₂ k * (dZ₂ k) ^ 2) Z₂)) := by
  let E₁ : ℂ → ℂ := fun ε => ∑ k₁ : Fin K₁, w₁ k₁ *
    ((F₁ + ε * dA₁ k₁ + ε ^ 2 * gA₁ k₁) / (Z₁ + (ε * dZ₁ k₁ + ε ^ 2 * gZ₁ k₁)))
  let E₂ : ℂ → ℂ := fun η => ∑ k₂ : Fin K₂, w₂ k₂ *
    ((F₂ + η * dA₂ k₂ + η ^ 2 * gA₂ k₂) / (Z₂ + (η * dZ₂ k₂ + η ^ 2 * gZ₂ k₂)))
  let Q₁ : ℂ := ownReceivingQuotient F₁ (∑ k, w₁ k * gA₁ k) (∑ k, w₁ k * gZ₁ k)
    (∑ k, w₁ k * (dA₁ k * dZ₁ k)) (∑ k, w₁ k * (dZ₁ k) ^ 2) Z₁
  let Q₂ : ℂ := ownReceivingQuotient F₂ (∑ k, w₂ k * gA₂ k) (∑ k, w₂ k * gZ₂ k)
    (∑ k, w₂ k * (dA₂ k * dZ₂ k)) (∑ k, w₂ k * (dZ₂ k) ^ 2) Z₂
  have hfact : ∀ ε : ℂ,
      (∑ k₁ : Fin K₁, ∑ k₂ : Fin K₂, (w₁ k₁ * w₂ k₂) *
        (((F₁ + ε * dA₁ k₁ + ε ^ 2 * gA₁ k₁) / (Z₁ + (ε * dZ₁ k₁ + ε ^ 2 * gZ₁ k₁))) *
         ((F₂ + (r * ε) * dA₂ k₂ + (r * ε) ^ 2 * gA₂ k₂) / (Z₂ + ((r * ε) * dZ₂ k₂ + (r * ε) ^ 2 * gZ₂ k₂))))) =
      E₁ ε * E₂ (r * ε) := fun ε => by
    dsimp only [E₁, E₂]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ => by ring
  have h1 : Tendsto (fun ε : ℂ => (E₁ ε - F₁ / Z₁) / ε ^ 2) (𝓝[≠] 0) (𝓝 Q₁) :=
    formal_mean_quotient_second_order_tendsto w₁ dA₁ gA₁ dZ₁ gZ₁ F₁ Z₁ hZ₁ hw₁ hdA₁ hdZ₁
  have h2_raw : Tendsto (fun η : ℂ => (E₂ η - F₂ / Z₂) / η ^ 2) (𝓝[≠] 0) (𝓝 Q₂) :=
    formal_mean_quotient_second_order_tendsto w₂ dA₂ gA₂ dZ₂ gZ₂ F₂ Z₂ hZ₂ hw₂ hdA₂ hdZ₂
  have h2_scaled : Tendsto (fun ε : ℂ => (E₂ (r * ε) - F₂ / Z₂) / ε ^ 2) (𝓝[≠] 0) (𝓝 (r ^ 2 * Q₂)) := by
    by_cases hr : r = 0
    · subst hr
      have hE₂0 : E₂ 0 = F₂ / Z₂ := by
        dsimp only [E₂]; simp only [zero_mul, zero_pow two_ne_zero, add_zero, ← Finset.sum_mul, hw₂, one_mul]
      simp only [zero_mul, hE₂0, sub_self, zero_div, zero_pow two_ne_zero]; exact tendsto_const_nhds
    · have hmap : Tendsto (fun ε : ℂ => r * ε) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa only [id_eq, mul_zero] using ((tendsto_const_nhds (x := r)).mul (continuousAt_id (x := (0 : ℂ))).tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hne; exact mul_ne_zero hr hne
      have hcomp := (tendsto_const_nhds (x := r ^ 2)).mul (h2_raw.comp hmap)
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hne
      have hne' : ε ≠ 0 := hne
      dsimp only [Function.comp_def]; field_simp [hr, hne']
  have hE₂_lim : Tendsto (fun ε : ℂ => E₂ (r * ε)) (𝓝[≠] 0) (𝓝 (F₂ / Z₂)) := by
    have h0 : Tendsto (fun ε : ℂ => ((E₂ (r * ε) - F₂ / Z₂) / ε ^ 2) * ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using
        h2_scaled.mul (((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds)
    have hadd := (tendsto_const_nhds (x := F₂ / Z₂)).add h0
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hne
    have hne' : ε ≠ 0 := hne
    field_simp [hne']; ring
  have hcomb : Tendsto (fun ε : ℂ => ((E₁ ε - F₁ / Z₁) / ε ^ 2) * E₂ (r * ε) +
      (F₁ / Z₁) * ((E₂ (r * ε) - F₂ / Z₂) / ε ^ 2))
      (𝓝[≠] 0) (𝓝 (Q₁ * (F₂ / Z₂) + r ^ 2 * (F₁ / Z₁) * Q₂)) := by
    have h := (h1.mul hE₂_lim).add ((tendsto_const_nhds (x := F₁ / Z₁)).mul h2_scaled)
    exact h.trans (le_of_eq (by congr 1; ring))
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hne
  have hne' : ε ≠ 0 := hne
  rw [hfact ε]; field_simp [hne']; ring

end OwnQuotient

/-! ### Section 3: Reusable Receiving Functional `J_grav` & Holomorphic Double-Cap Adapter -/

section DoubleCapAdapter

/-- **Reusable Gravitational Receiving Functional `J_grav(S, T; β)`:**
`g_F(S, T)/Z(β) - F_0(S, T) g_Z(β)/Z(β)² - C_{FZ}(S, T; β)/Z(β)² + F_0(S, T) C_{ZZ}(β, β)/Z(β)³`. -/
def gravReceivingJ (F₀ gF : ℂ → ℂ → ℂ) (C_FZ : ℂ → ℂ → ℂ → ℂ)
    (Z gZ : ℂ → ℂ) (C_ZZ : ℂ → ℂ → ℂ) (S T β : ℂ) : ℂ :=
  ownReceivingQuotient (F₀ S T) (gF S T) (gZ β) (C_FZ S T β) (C_ZZ β β) (Z β)

/-- First ordered Euclidean-Lorentzian arc `α(z, β; u, v) = (1 - u) z + (1 - v) (β - z)`. -/
def capAlpha (z β : ℂ) (u v : ℝ) : ℂ :=
  ((1 - u : ℝ) : ℂ) * z + ((1 - v : ℝ) : ℂ) * (β - z)

/-- Complementary ordered arc `α'(z, β; u, v) = β - α(z, β; u, v) = u z + v (β - z)`. -/
def capAlphaPrime (z β : ℂ) (u v : ℝ) : ℂ :=
  β - capAlpha z β u v

theorem capAlpha_add_capAlphaPrime (z β : ℂ) (u v : ℝ) :
    capAlpha z β u v + capAlphaPrime z β u v = β := by
  unfold capAlphaPrime; ring

theorem capAlphaPrime_eq (z β : ℂ) (u v : ℝ) :
    capAlphaPrime z β u v = (u : ℂ) * z + (v : ℂ) * (β - z) := by
  unfold capAlphaPrime capAlpha; push_cast; ring

/-- Real-part positivity on the physical strip `0 ≤ Re(z) ≤ Re(β)` for `u, v ∈ [0, 1]`. -/
theorem capAlpha_re_nonneg {z β : ℂ} {u v : ℝ}
    (hz0 : 0 ≤ z.re) (hzβ : z.re ≤ β.re) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (capAlpha z β u v).re ∧ 0 ≤ (capAlphaPrime z β u v).re := by
  constructor
  · unfold capAlpha; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    nlinarith
  · rw [capAlphaPrime_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    nlinarith

/-- **Holomorphic Double-Cap Prefactor `z (β - z)`:**
equals `‖z‖²` at physical real time `z = β/2 + I t` and remains holomorphic in `z` for continuation. -/
def doubleCapPrefactor (z β : ℂ) : ℂ := z * (β - z)

/-- At physical real time `z = β/2 + I t` (`β, t : ℝ`), `z (β - z) = ‖z‖² = β²/4 + t²`. -/
theorem doubleCapPrefactor_realTime (β t : ℝ) :
    doubleCapPrefactor ((β / 2 : ℝ) + Complex.I * (t : ℂ)) (β : ℂ) =
      ((‖((β / 2 : ℝ) + Complex.I * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) ∧
    doubleCapPrefactor ((β / 2 : ℝ) + Complex.I * (t : ℂ)) (β : ℂ) =
      (((β ^ 2 / 4 + t ^ 2 : ℝ) : ℂ)) := by
  set z : ℂ := (β / 2 : ℝ) + Complex.I * (t : ℂ)
  have h1 : doubleCapPrefactor z (β : ℂ) = (((β ^ 2 / 4 + t ^ 2 : ℝ) : ℂ)) := by
    unfold doubleCapPrefactor; dsimp only [z]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination -((t : ℂ) ^ 2) * hI
  have h2 : ‖z‖ ^ 2 = β ^ 2 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : z.re = β / 2 := by simp [z]
    have him : z.im = t := by simp [z]
    rw [hre, him]; ring
  exact ⟨by rw [h1, h2], h1⟩

/-- **Double-Cap Integral Adapter:**
`z (β - z) ∫₀¹ ∫₀¹ K₁(2 a₁ + α, 2 a₁ + α') F₂(2 a₂ + α, 2 a₂ + α') du dv`. -/
def doubleCapIntegral (z β a₁ a₂ : ℂ) (K₁ F₂ : ℂ → ℂ → ℂ) : ℂ :=
  doubleCapPrefactor z β *
    ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      K₁ (2 * a₁ + capAlpha z β u v) (2 * a₁ + capAlphaPrime z β u v) *
      F₂ (2 * a₂ + capAlpha z β u v) (2 * a₂ + capAlphaPrime z β u v)

private lemma continuousOn_intervalIntegral_Icc {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun u : ℝ => ∫ v in (0 : ℝ)..1, f u v) (Set.Icc (0 : ℝ) 1) := by
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := hunif ε hε
  refine ⟨δ, hδ, fun u' hu' hdist => ?_⟩
  have hi : ∀ w ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (f w) volume 0 1 := fun w hw =>
    (hf.comp ((continuousOn_const : ContinuousOn (fun _ : ℝ => w) (Set.Icc 0 1)).prodMk continuousOn_id)
      fun v hv => ⟨hw, hv⟩).intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi u' hu') (hi u hu)]
  have hcomp_v : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hcont_diff : ContinuousOn (fun v : ℝ => ‖f u' v - f u v‖) (Set.Icc (0 : ℝ) 1) :=
    ((hf.comp ((continuousOn_const : ContinuousOn (fun _ : ℝ => u') (Set.Icc 0 1)).prodMk continuousOn_id)
      fun v hv => ⟨hu', hv⟩).sub
      (hf.comp ((continuousOn_const : ContinuousOn (fun _ : ℝ => u) (Set.Icc 0 1)).prodMk continuousOn_id)
        fun v hv => ⟨hu, hv⟩)).norm
  obtain ⟨v₀, hv₀, hv₀_max⟩ := hcomp_v.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hcont_diff
  have hlt : ‖f u' v₀ - f u v₀‖ < ε := by
    rw [← dist_eq_norm]
    exact hδ_prop (u', v₀) ⟨hu', hv₀⟩ (u, v₀) ⟨hu, hv₀⟩ (by
      rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ)
  have hle : ‖∫ v in (0 : ℝ)..1, (f u' v - f u v)‖ ≤ ‖f u' v₀ - f u v₀‖ := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun v => f u' v - f u v) (C := ‖f u' v₀ - f u v₀‖) fun v hv =>
        hv₀_max (by rw [Set.uIoc_of_le zero_le_one] at hv; exact Set.Ioc_subset_Icc_self hv)
    simpa using hbd
  exact hle.trans_lt hlt

/-- **Double-Cap Equivalence of Own-Denominator Receiving:**
for factor-1 kernels `(F₀, gF, C_FZ)` and spectator `F₂` continuous on the physical square
`[0, 1] × [0, 1]`, taking the 4-term own-denominator receiving quotient of the double-cap integrals
equals the double-cap integral of `gravReceivingJ` against the same spectator `F₂`. -/
theorem doubleCapIntegral_ownReceiving_eq
    (z β a₁ a₂ : ℂ) (F₀ gF : ℂ → ℂ → ℂ) (C_FZ : ℂ → ℂ → ℂ → ℂ)
    (Z gZ : ℂ → ℂ) (C_ZZ : ℂ → ℂ → ℂ) (F₂ : ℂ → ℂ → ℂ)
    (hF₀ : ContinuousOn (fun p : ℝ × ℝ => F₀ (2 * a₁ + capAlpha z β p.1 p.2) (2 * a₁ + capAlphaPrime z β p.1 p.2) *
      F₂ (2 * a₂ + capAlpha z β p.1 p.2) (2 * a₂ + capAlphaPrime z β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hgF : ContinuousOn (fun p : ℝ × ℝ => gF (2 * a₁ + capAlpha z β p.1 p.2) (2 * a₁ + capAlphaPrime z β p.1 p.2) *
      F₂ (2 * a₂ + capAlpha z β p.1 p.2) (2 * a₂ + capAlphaPrime z β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hCFZ : ContinuousOn (fun p : ℝ × ℝ => C_FZ (2 * a₁ + capAlpha z β p.1 p.2) (2 * a₁ + capAlphaPrime z β p.1 p.2) β *
      F₂ (2 * a₂ + capAlpha z β p.1 p.2) (2 * a₂ + capAlphaPrime z β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    ownReceivingQuotient
      (doubleCapIntegral z β a₁ a₂ F₀ F₂)
      (doubleCapIntegral z β a₁ a₂ gF F₂)
      (gZ β)
      (doubleCapIntegral z β a₁ a₂ (fun S T => C_FZ S T β) F₂)
      (C_ZZ β β)
      (Z β) =
    doubleCapIntegral z β a₁ a₂ (fun S T => gravReceivingJ F₀ gF C_FZ Z gZ C_ZZ S T β) F₂ := by
  let f₀ : ℝ → ℝ → ℂ := fun u v => F₀ (2 * a₁ + capAlpha z β u v) (2 * a₁ + capAlphaPrime z β u v) *
    F₂ (2 * a₂ + capAlpha z β u v) (2 * a₂ + capAlphaPrime z β u v)
  let fg : ℝ → ℝ → ℂ := fun u v => gF (2 * a₁ + capAlpha z β u v) (2 * a₁ + capAlphaPrime z β u v) *
    F₂ (2 * a₂ + capAlpha z β u v) (2 * a₂ + capAlphaPrime z β u v)
  let fc : ℝ → ℝ → ℂ := fun u v => C_FZ (2 * a₁ + capAlpha z β u v) (2 * a₁ + capAlphaPrime z β u v) β *
    F₂ (2 * a₂ + capAlpha z β u v) (2 * a₂ + capAlphaPrime z β u v)
  have hlin : ∀ (c₁ c₂ c₃ : ℂ),
      c₁ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, fg u v) +
      c₂ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f₀ u v) +
      c₃ * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, fc u v) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (c₁ * fg u v + c₂ * f₀ u v + c₃ * fc u v) := by
    intro c₁ c₂ c₃
    have hi_g := (continuousOn_intervalIntegral_Icc (f := fg) hgF).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_0 := (continuousOn_intervalIntegral_Icc (f := f₀) hF₀).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi_c := (continuousOn_intervalIntegral_Icc (f := fc) hCFZ).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi_g.const_mul c₁) (hi_0.const_mul c₂),
      ← intervalIntegral.integral_add ((hi_g.const_mul c₁).add (hi_0.const_mul c₂)) (hi_c.const_mul c₃)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hu
    have hj : ∀ (h : ℝ → ℝ → ℂ), ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
        IntervalIntegrable (h u) volume 0 1 := fun h hh =>
      (hh.comp ((continuousOn_const : ContinuousOn (fun _ : ℝ => u) (Set.Icc 0 1)).prodMk continuousOn_id)
        fun v hv => ⟨hu', hv⟩).intervalIntegrable_of_Icc zero_le_one
    have hj_g := hj fg hgF
    have hj_0 := hj f₀ hF₀
    have hj_c := hj fc hCFZ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hj_g.const_mul c₁) (hj_0.const_mul c₂),
      ← intervalIntegral.integral_add ((hj_g.const_mul c₁).add (hj_0.const_mul c₂)) (hj_c.const_mul c₃)]
  have hpt : ∀ u v : ℝ,
      gravReceivingJ F₀ gF C_FZ Z gZ C_ZZ (2 * a₁ + capAlpha z β u v) (2 * a₁ + capAlphaPrime z β u v) β *
        F₂ (2 * a₂ + capAlpha z β u v) (2 * a₂ + capAlphaPrime z β u v) =
      (Z β)⁻¹ * fg u v + (-(gZ β) / (Z β) ^ 2 + (C_ZZ β β) / (Z β) ^ 3) * f₀ u v +
        (-(1 / (Z β) ^ 2)) * fc u v := fun u v => by
    unfold gravReceivingJ ownReceivingQuotient; dsimp only [f₀, fg, fc]; ring
  unfold ownReceivingQuotient doubleCapIntegral
  have h1 := hlin (Z β)⁻¹ (-(gZ β) / (Z β) ^ 2 + (C_ZZ β β) / (Z β) ^ 3) (-(1 / (Z β) ^ 2))
  simp_rw [hpt, ← h1]; dsimp only [f₀, fg, fc]; ring

/-- **Factor-One Gravitational Receiving Coefficient `B_grav,2` (Two-Time Sum):**
`-(4 N / Z₂) * (ownReceiving(t₁) + ownReceiving(t₂))` equals the double-cap integral of `J_grav`
summed over both times `z₁ = β/2 + I t₁` and `z₂ = β/2 + I t₂`. -/
def factorOneGravReceivingB2 (N : ℕ) (Z₁ Z₂ A₁ A₂ gA₁ gA₂ gZ C_A1Z C_A2Z C_ZZ : ℂ) : ℂ :=
  -(4 * (N : ℂ) / Z₂) *
    (ownReceivingQuotient A₁ gA₁ gZ C_A1Z C_ZZ Z₁ + ownReceivingQuotient A₂ gA₂ gZ C_A2Z C_ZZ Z₁)

theorem factorOneGravReceivingB2_eq_doubleCap
    (N : ℕ) (z₁ z₂ β a₁ a₂ Z₂ : ℂ) (F₀ gF : ℂ → ℂ → ℂ) (C_FZ : ℂ → ℂ → ℂ → ℂ)
    (Z gZ : ℂ → ℂ) (C_ZZ : ℂ → ℂ → ℂ) (F₂ : ℂ → ℂ → ℂ)
    (hF₀₁ : ContinuousOn (fun p : ℝ × ℝ => F₀ (2 * a₁ + capAlpha z₁ β p.1 p.2) (2 * a₁ + capAlphaPrime z₁ β p.1 p.2) *
      F₂ (2 * a₂ + capAlpha z₁ β p.1 p.2) (2 * a₂ + capAlphaPrime z₁ β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hgF₁ : ContinuousOn (fun p : ℝ × ℝ => gF (2 * a₁ + capAlpha z₁ β p.1 p.2) (2 * a₁ + capAlphaPrime z₁ β p.1 p.2) *
      F₂ (2 * a₂ + capAlpha z₁ β p.1 p.2) (2 * a₂ + capAlphaPrime z₁ β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hCFZ₁ : ContinuousOn (fun p : ℝ × ℝ => C_FZ (2 * a₁ + capAlpha z₁ β p.1 p.2) (2 * a₁ + capAlphaPrime z₁ β p.1 p.2) β *
      F₂ (2 * a₂ + capAlpha z₁ β p.1 p.2) (2 * a₂ + capAlphaPrime z₁ β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hF₀₂ : ContinuousOn (fun p : ℝ × ℝ => F₀ (2 * a₁ + capAlpha z₂ β p.1 p.2) (2 * a₁ + capAlphaPrime z₂ β p.1 p.2) *
      F₂ (2 * a₂ + capAlpha z₂ β p.1 p.2) (2 * a₂ + capAlphaPrime z₂ β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hgF₂ : ContinuousOn (fun p : ℝ × ℝ => gF (2 * a₁ + capAlpha z₂ β p.1 p.2) (2 * a₁ + capAlphaPrime z₂ β p.1 p.2) *
      F₂ (2 * a₂ + capAlpha z₂ β p.1 p.2) (2 * a₂ + capAlphaPrime z₂ β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hCFZ₂ : ContinuousOn (fun p : ℝ × ℝ => C_FZ (2 * a₁ + capAlpha z₂ β p.1 p.2) (2 * a₁ + capAlphaPrime z₂ β p.1 p.2) β *
      F₂ (2 * a₂ + capAlpha z₂ β p.1 p.2) (2 * a₂ + capAlphaPrime z₂ β p.1 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :
    factorOneGravReceivingB2 N (Z β) Z₂
      (doubleCapIntegral z₁ β a₁ a₂ F₀ F₂) (doubleCapIntegral z₂ β a₁ a₂ F₀ F₂)
      (doubleCapIntegral z₁ β a₁ a₂ gF F₂) (doubleCapIntegral z₂ β a₁ a₂ gF F₂)
      (gZ β)
      (doubleCapIntegral z₁ β a₁ a₂ (fun S T => C_FZ S T β) F₂)
      (doubleCapIntegral z₂ β a₁ a₂ (fun S T => C_FZ S T β) F₂)
      (C_ZZ β β) =
    -(4 * (N : ℂ) / Z₂) *
      (doubleCapIntegral z₁ β a₁ a₂ (fun S T => gravReceivingJ F₀ gF C_FZ Z gZ C_ZZ S T β) F₂ +
       doubleCapIntegral z₂ β a₁ a₂ (fun S T => gravReceivingJ F₀ gF C_FZ Z gZ C_ZZ S T β) F₂) := by
  unfold factorOneGravReceivingB2
  rw [doubleCapIntegral_ownReceiving_eq z₁ β a₁ a₂ F₀ gF C_FZ Z gZ C_ZZ F₂ hF₀₁ hgF₁ hCFZ₁,
      doubleCapIntegral_ownReceiving_eq z₂ β a₁ a₂ F₀ gF C_FZ Z gZ C_ZZ F₂ hF₀₂ hgF₂ hCFZ₂]

end DoubleCapAdapter

end SixBirdsBH.Replica.Gravitational.ReplicaDirac
