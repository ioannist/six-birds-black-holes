/-
Copyright (c) 2026 Six Birds Black Hole Program. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SixBirdsBH.Replica.Gravitational.ReplicaCoMovingResponse

/-!
# Independent Two-Factor Co-Moving Joint Source Assembly

This module proves the exact independent two-factor assembly for the co-moving
positive density-deformation source under the actual product finite-bit midpoint
law `ModeDraw I₁ D₁ × ModeDraw I₂ D₂`, allowing the receiving-scale ratio
`κ₁(D₁(k)) / κ₂(D₂(k))` to tend to any finite limit `r ∈ ℝ`:
1. Factorized own-normalized ratio product: exact expectation-product identity,
   zero mixed `O(κ₁⁻¹ κ₂⁻¹)` cross-term, and
   `κ₁² (𝔼[(A₁/Z₁)(A₂/Z₂)] - (A₁/Z₁)(A₂/Z₂)) → Q₁(A₂/Z₂) + r²(A₁/Z₁)Q₂`.
2. General coupled two-factor numerator with explicit mixed
   `κ₁⁻¹ κ₂⁻¹ ∑ M_{n₁,n₂} ξ₁ ξ₂` block divided by own product denominator
   `Z_{1,D₁} Z_{2,D₂}`: exact vanishing of all cross-factor expectations and
   `κ₁² (𝔼[A_{D₁,D₂}/(Z₁ Z₂)] - A/(Z₁ Z₂)) → b₁ + r² b₂`.
3. Actual two-time first-cap double-cap observable wired directly into
   `ReplicaDirac.doubleCapIntegral`: exact factorized commutation
   `𝔼₁₂[doubleCapIntegral z β a₁ a₂ (K₁ ω₁) (K₂ ω₂)] = doubleCapIntegral z β a₁ a₂ (𝔼₁ K₁) (𝔼₂ K₂)`,
   uniform cap-square `O(D_min^{-5/8})` control, exact return `b_{2,1} + r² b_{2,2}`,
   and identical-factor specialization `(1 + r²) b_{2,1}`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory Filter Topology Set

namespace SixBirdsBH.Replica.Gravitational.ReplicaCoMoving

/-! ### Exact independent factorized product ratio -/

/-- Exact expectation difference identity for the product of two independent
own-normalized ratios on `ModeDraw R₁.S.I D₁ × ModeDraw R₂.S.I D₂`. -/
theorem jointModeExpect_ownRatio_mul_sub (R₁ R₂ : FiniteHeadOwnResponse) (D₁ D₂ : ℕ) :
    jointModeExpect R₁.S.I D₁ R₂.S.I D₂ (fun ω₁ ω₂ => R₁.ownRatio D₁ ω₁ * R₂.ownRatio D₂ ω₂) -
        (R₁.A_base / R₁.Z_base) * (R₂.A_base / R₂.Z_base) =
      (modeExpect R₁.S.I D₁ (R₁.ownRatio D₁) - R₁.A_base / R₁.Z_base) * (R₂.A_base / R₂.Z_base) +
      (R₁.A_base / R₁.Z_base) * (modeExpect R₂.S.I D₂ (R₂.ownRatio D₂) - R₂.A_base / R₂.Z_base) +
      (modeExpect R₁.S.I D₁ (R₁.ownRatio D₁) - R₁.A_base / R₁.Z_base) *
        (modeExpect R₂.S.I D₂ (R₂.ownRatio D₂) - R₂.A_base / R₂.Z_base) := by
  rw [jointModeExpect_mul]; ring

/-- Auxiliary lemma: `𝔼[A_D / Z_D] → A / Z` as `D → ∞` for any `FiniteHeadOwnResponse`. -/
theorem finiteHead_ownRatio_expect_tendsto (R : FiniteHeadOwnResponse) :
    Tendsto (fun D : ℕ => modeExpect R.S.I D (R.ownRatio D)) atTop (𝓝 (R.A_base / R.Z_base)) := by
  have hscaled := R.finiteHead_ownRatio_tendsto
  have hκinv : Tendsto (fun D : ℕ => (((R.S.receivingScale D : ℝ) : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hreal : Tendsto (fun D : ℕ => (R.S.receivingScale D ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const R.S.hm))
    simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_pow] using
      (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hprod := hκinv.mul hscaled; rw [zero_mul] at hprod
  have hdiff : Tendsto (fun D : ℕ => modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base) atTop (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with D hD
    exact inv_mul_cancel_left₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt (R.S.receivingScale_pos hD)))) _
  simpa using hdiff.add_const (R.A_base / R.Z_base)

/-- Terminal independent two-factor product-ratio limit allowing the receiving-scale ratio
`κ₁(D₁(k)) / κ₂(D₂(k))` to tend to any `r : ℝ`. -/
theorem joint_factorized_ownRatio_tendsto
    (R₁ R₂ : FiniteHeadOwnResponse) (D₁ D₂ : ℕ → ℕ) (r : ℝ)
    (hD₁ : Tendsto D₁ atTop atTop) (hD₂ : Tendsto D₂ atTop atTop)
    (hratio : Tendsto (fun k => R₁.S.receivingScale (D₁ k) / R₂.S.receivingScale (D₂ k))
      atTop (𝓝 r)) :
    Tendsto (fun k : ℕ =>
        (((R₁.S.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
          (jointModeExpect R₁.S.I (D₁ k) R₂.S.I (D₂ k)
              (fun ω₁ ω₂ => R₁.ownRatio (D₁ k) ω₁ * R₂.ownRatio (D₂ k) ω₂) -
            (R₁.A_base / R₁.Z_base) * (R₂.A_base / R₂.Z_base)))
      atTop (𝓝 (R₁.ownCoeff * (R₂.A_base / R₂.Z_base) +
        (r : ℂ) ^ 2 * ((R₁.A_base / R₁.Z_base) * R₂.ownCoeff))) := by
  have h1 := R₁.finiteHead_ownRatio_tendsto.comp hD₁
  have h2 := R₂.finiteHead_ownRatio_tendsto.comp hD₂
  have h2_zero : Tendsto (fun k =>
      modeExpect R₂.S.I (D₂ k) (R₂.ownRatio (D₂ k)) - R₂.A_base / R₂.Z_base) atTop (𝓝 0) := by
    simpa using ((finiteHead_ownRatio_expect_tendsto R₂).comp hD₂).sub_const (R₂.A_base / R₂.Z_base)
  have hrC : Tendsto (fun k =>
      (((R₁.S.receivingScale (D₁ k) / R₂.S.receivingScale (D₂ k) : ℝ) : ℂ) ^ 2))
      atTop (𝓝 ((r : ℂ) ^ 2)) :=
    ((Complex.continuous_ofReal.tendsto r).comp hratio).pow 2
  have hterm1 := h1.mul_const (R₂.A_base / R₂.Z_base)
  have hterm2 := hrC.mul (h2.const_mul (R₁.A_base / R₁.Z_base))
  have hterm3 := h1.mul h2_zero
  rw [mul_zero] at hterm3
  have htot := (hterm1.add hterm2).add hterm3
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [hD₂.eventually (eventually_ge_atTop 1)] with k hk₂
  have hκ₂_ne : ((R₂.S.receivingScale (D₂ k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (R₂.S.receivingScale_pos hk₂))
  simp only [Function.comp_apply]
  rw [jointModeExpect_ownRatio_mul_sub, Complex.ofReal_div]
  field_simp [hκ₂_ne]

/-! ### General coupled two-factor response with explicit mixed linear cross-block -/

/-- General coupled two-factor finite-head response carrying explicit mixed linear
cross-block `M : S₁.I → S₂.I → ℂ` and independent own product denominator `Z₁ Z₂`. -/
structure JointCoupledOwnResponse where
  S₁ : FiniteHeadDensitySource
  S₂ : FiniteHeadDensitySource
  A_base : ℂ
  Z₁_base : ℂ
  Z₂_base : ℂ
  L₁ : S₁.I → ℂ
  L₂ : S₂.I → ℂ
  Q₁ : S₁.I → S₁.I → ℂ
  Q₂ : S₂.I → S₂.I → ℂ
  M : S₁.I → S₂.I → ℂ
  V₁ : S₁.I → ℂ
  V₂ : S₂.I → ℂ
  hZ₁_ne : Z₁_base ≠ 0
  hZ₂_ne : Z₂_base ≠ 0

namespace JointCoupledOwnResponse

def resp₁ (J : JointCoupledOwnResponse) : FiniteHeadOwnResponse :=
  { S := J.S₁, A_base := J.A_base, Z_base := J.Z₁_base, L := J.L₁, Q := J.Q₁, V := J.V₁, hZ_ne := J.hZ₁_ne }

def resp₂ (J : JointCoupledOwnResponse) : FiniteHeadOwnResponse :=
  { S := J.S₂, A_base := J.A_base, Z_base := J.Z₂_base, L := J.L₂, Q := J.Q₂, V := J.V₂, hZ_ne := J.hZ₂_ne }

def crossLinear (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ)
    (ω₁ : ModeDraw J.S₁.I D₁) (ω₂ : ModeDraw J.S₂.I D₂) : ℂ :=
  ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I,
    J.M n₁ n₂ * (midpointNormalVar D₁ (ω₁ n₁) : ℂ) * (midpointNormalVar D₂ (ω₂ n₂) : ℂ)

/-- Exact vanishing of the mixed linear cross-term expectation under the independent product law. -/
theorem jointModeExpect_crossLinear_eq_zero (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ) :
    jointModeExpect J.S₁.I D₁ J.S₂.I D₂ (J.crossLinear D₁ D₂) = 0 := by
  unfold jointModeExpect crossLinear
  have hinner : ∀ ω₁ : ModeDraw J.S₁.I D₁,
      modeExpect J.S₂.I D₂ (fun ω₂ =>
        ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I,
          J.M n₁ n₂ * (midpointNormalVar D₁ (ω₁ n₁) : ℂ) * (midpointNormalVar D₂ (ω₂ n₂) : ℂ)) = 0 := by
    intro ω₁
    rw [modeExpect_sum]
    refine Finset.sum_eq_zero fun n₁ _ => ?_
    exact modeExpect_linear_eq_zero J.S₂.I D₂ (fun n₂ => J.M n₁ n₂ * (midpointNormalVar D₁ (ω₁ n₁) : ℂ))
  simp_rw [hinner]
  exact modeExpect_const _ _ 0

/-- Exact vanishing of cross-factor denominator covariance `𝔼[V_{1,D₁} V_{2,D₂}] = 0`. -/
theorem jointModeExpect_crossDen_eq_zero (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ) :
    jointModeExpect J.S₁.I D₁ J.S₂.I D₂
      (fun ω₁ ω₂ => J.resp₁.linearDen D₁ ω₁ * J.resp₂.linearDen D₂ ω₂) = 0 := by
  rw [jointModeExpect_mul]
  have h1 : modeExpect J.S₁.I D₁ (J.resp₁.linearDen D₁) = 0 :=
    modeExpect_linear_eq_zero J.S₁.I D₁ J.V₁
  rw [h1, zero_mul]

/-- Exact vanishing of cross-factor numerator–denominator covariance `𝔼[L_{1,D₁} V_{2,D₂}] = 0`. -/
theorem jointModeExpect_crossNumDen_eq_zero (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ) :
    jointModeExpect J.S₁.I D₁ J.S₂.I D₂
      (fun ω₁ ω₂ => J.resp₁.linearNum D₁ ω₁ * J.resp₂.linearDen D₂ ω₂) = 0 ∧
    jointModeExpect J.S₁.I D₁ J.S₂.I D₂
      (fun ω₁ ω₂ => J.resp₂.linearNum D₂ ω₂ * J.resp₁.linearDen D₁ ω₁) = 0 := by
  constructor
  · rw [jointModeExpect_mul]
    have h1 : modeExpect J.S₁.I D₁ (J.resp₁.linearNum D₁) = 0 :=
      modeExpect_linear_eq_zero J.S₁.I D₁ J.L₁
    rw [h1, zero_mul]
  · calc jointModeExpect J.S₁.I D₁ J.S₂.I D₂
            (fun ω₁ ω₂ => J.resp₂.linearNum D₂ ω₂ * J.resp₁.linearDen D₁ ω₁)
        = jointModeExpect J.S₁.I D₁ J.S₂.I D₂
            (fun ω₁ ω₂ => J.resp₁.linearDen D₁ ω₁ * J.resp₂.linearNum D₂ ω₂) := by
          congr 1; ext ω₁ ω₂; ring
      _ = modeExpect J.S₁.I D₁ (J.resp₁.linearDen D₁) *
            modeExpect J.S₂.I D₂ (J.resp₂.linearNum D₂) :=
          jointModeExpect_mul J.S₁.I D₁ J.S₂.I D₂ (J.resp₁.linearDen D₁) (J.resp₂.linearNum D₂)
      _ = 0 := by
          have h1 : modeExpect J.S₁.I D₁ (J.resp₁.linearDen D₁) = 0 :=
            modeExpect_linear_eq_zero J.S₁.I D₁ J.V₁
          rw [h1, zero_mul]

/-- Perturbed coupled numerator retaining both factor perturbations and the mixed
`κ₁⁻¹ κ₂⁻¹ M` cross block. -/
def coupledNum (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ)
    (ω₁ : ModeDraw J.S₁.I D₁) (ω₂ : ModeDraw J.S₂.I D₂) : ℂ :=
  J.resp₁.numObs D₁ ω₁ + (J.resp₂.numObs D₂ ω₂ - J.A_base) +
    if D₁ < J.S₁.activeThreshold ∨ D₂ < J.S₂.activeThreshold then 0
    else ((J.S₁.receivingScale D₁ : ℝ) : ℂ)⁻¹ * ((J.S₂.receivingScale D₂ : ℝ) : ℂ)⁻¹ *
      J.crossLinear D₁ D₂ ω₁ ω₂

/-- Own product denominator `Z_{1,D₁}(ω₁) Z_{2,D₂}(ω₂)`. -/
def coupledDen (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ)
    (ω₁ : ModeDraw J.S₁.I D₁) (ω₂ : ModeDraw J.S₂.I D₂) : ℂ :=
  J.resp₁.denObs D₁ ω₁ * J.resp₂.denObs D₂ ω₂

def coupledRatio (J : JointCoupledOwnResponse) (D₁ D₂ : ℕ)
    (ω₁ : ModeDraw J.S₁.I D₁) (ω₂ : ModeDraw J.S₂.I D₂) : ℂ :=
  J.coupledNum D₁ D₂ ω₁ ω₂ / J.coupledDen D₁ D₂ ω₁ ω₂

/-- Exact coupled two-factor own-normalized limit `b₁ + r² b₂` with automatic
cross-term cancellation under the actual independent product midpoint law. -/
theorem joint_coupled_ownRatio_tendsto (J : JointCoupledOwnResponse)
    (D₁ D₂ : ℕ → ℕ) (r : ℝ)
    (hD₁ : Tendsto D₁ atTop atTop) (hD₂ : Tendsto D₂ atTop atTop)
    (hratio : Tendsto (fun k => J.S₁.receivingScale (D₁ k) / J.S₂.receivingScale (D₂ k))
      atTop (𝓝 r)) :
    Tendsto (fun k : ℕ =>
        (((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
          (jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (J.coupledRatio (D₁ k) (D₂ k)) -
            J.A_base / (J.Z₁_base * J.Z₂_base)))
      atTop (𝓝 (J.resp₁.ownCoeff / J.Z₂_base + (r : ℂ) ^ 2 * (J.resp₂.ownCoeff / J.Z₁_base))) := by
  let invR₁ : FiniteHeadOwnResponse :=
    { S := J.S₁, A_base := 1, Z_base := J.Z₁_base, L := 0, Q := 0, V := J.V₁, hZ_ne := J.hZ₁_ne }
  let invR₂ : FiniteHeadOwnResponse :=
    { S := J.S₂, A_base := 1, Z_base := J.Z₂_base, L := 0, Q := 0, V := J.V₂, hZ_ne := J.hZ₂_ne }
  let deltaR₂ : FiniteHeadOwnResponse :=
    { S := J.S₂, A_base := 0, Z_base := J.Z₂_base, L := J.L₂, Q := J.Q₂, V := J.V₂, hZ_ne := J.hZ₂_ne }
  have hmode_inv_tendsto : ∀ (R : FiniteHeadOwnResponse) (n : R.S.I),
      Tendsto (fun D : ℕ => modeExpect R.S.I D (fun ω =>
        (midpointNormalVar D (ω n) : ℂ) / R.denObs D ω)) atTop (𝓝 0) := by
    intro R n
    let Rn : FiniteHeadOwnResponse :=
      { S := R.S, A_base := 0, Z_base := R.Z_base,
        L := fun m => if m = n then 1 else 0, Q := 0, V := R.V, hZ_ne := R.hZ_ne }
    have hκinv : Tendsto (fun D : ℕ => (((R.S.receivingScale D : ℝ) : ℂ))⁻¹) atTop (𝓝 0) := by
      have hreal : Tendsto (fun D : ℕ => (R.S.receivingScale D)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const R.S.hm)
      simpa [Function.comp_def, Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hprod := hκinv.mul Rn.finiteHead_ownRatio_tendsto
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop R.S.activeThreshold] with D hD
    have hnot : ¬ (D < R.S.activeThreshold) := not_lt.mpr hD
    have hκ_ne : ((R.S.receivingScale D : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (R.S.receivingScale_pos (le_trans R.S.one_le_activeThreshold hD)))
    have hrat_eq : Rn.ownRatio D = fun ω =>
        ((R.S.receivingScale D : ℝ) : ℂ)⁻¹ * ((midpointNormalVar D (ω n) : ℂ) / R.denObs D ω) := by
      ext ω
      have hL1 : ∑ m : R.S.I, (if m = n then (1 : ℂ) else 0) * (midpointNormalVar D (ω m) : ℂ) =
          (midpointNormalVar D (ω n) : ℂ) := by
        rw [Finset.sum_eq_single n (fun m _ hmn => by simp [hmn]) (fun h => absurd (Finset.mem_univ n) h)]
        simp
      have hnum : Rn.numObs D ω = ((R.S.receivingScale D : ℝ) : ℂ)⁻¹ * (midpointNormalVar D (ω n) : ℂ) := by
        simp only [FiniteHeadOwnResponse.numObs, FiniteHeadOwnResponse.linearNum,
          FiniteHeadOwnResponse.quadNum, Rn, if_neg hnot, zero_add, hL1]; simp
      rw [FiniteHeadOwnResponse.ownRatio, hnum, show Rn.denObs D ω = R.denObs D ω from rfl]; ring
    rw [hrat_eq, modeExpect_const_mul]; simp only [Rn, zero_div, sub_zero]; field_simp [hκ_ne]
  have hpart1 := joint_factorized_ownRatio_tendsto J.resp₁ invR₂ D₁ D₂ r hD₁ hD₂ hratio
  have hpart2 := joint_factorized_ownRatio_tendsto invR₁ deltaR₂ D₁ D₂ r hD₁ hD₂ hratio
  have hcross_zero : Tendsto (fun k : ℕ =>
      (((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
        jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (fun ω₁ ω₂ =>
          (if D₁ k < J.S₁.activeThreshold ∨ D₂ k < J.S₂.activeThreshold then 0
           else ((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ *
             ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹ *
             J.crossLinear (D₁ k) (D₂ k) ω₁ ω₂) / J.coupledDen (D₁ k) (D₂ k) ω₁ ω₂))
      atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun k : ℕ =>
        (((J.S₁.receivingScale (D₁ k) / J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)) *
          ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I, J.M n₁ n₂ *
            (modeExpect J.S₁.I (D₁ k) (fun ω₁ => (midpointNormalVar (D₁ k) (ω₁ n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω₁) *
             modeExpect J.S₂.I (D₂ k) (fun ω₂ => (midpointNormalVar (D₂ k) (ω₂ n₂) : ℂ) / J.resp₂.denObs (D₂ k) ω₂)))
        atTop (𝓝 ((r : ℂ) * ∑ _n₁ : J.S₁.I, ∑ _n₂ : J.S₂.I, J.M _n₁ _n₂ * (0 * 0))) := by
      refine ((Complex.continuous_ofReal.tendsto r).comp hratio).mul ?_
      refine tendsto_finset_sum _ fun n₁ _ => tendsto_finset_sum _ fun n₂ _ => ?_
      exact (((hmode_inv_tendsto J.resp₁ n₁).comp hD₁).mul
        ((hmode_inv_tendsto J.resp₂ n₂).comp hD₂)).const_mul (J.M n₁ n₂)
    have hsimp0 : ((r : ℂ) * ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I, J.M n₁ n₂ * ((0 : ℂ) * 0)) = 0 := by simp
    rw [hsimp0] at hsum_zero
    refine hsum_zero.congr' ?_
    filter_upwards [hD₁.eventually (eventually_ge_atTop J.S₁.activeThreshold),
      hD₂.eventually (eventually_ge_atTop J.S₂.activeThreshold)] with k hk₁ hk₂
    have hnot : ¬ (D₁ k < J.S₁.activeThreshold ∨ D₂ k < J.S₂.activeThreshold) := by
      push_neg; exact ⟨hk₁, hk₂⟩
    have hκ₁_ne : ((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (J.S₁.receivingScale_pos (le_trans J.S₁.one_le_activeThreshold hk₁)))
    have hκ₂_ne : ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (J.S₂.receivingScale_pos (le_trans J.S₂.one_le_activeThreshold hk₂)))
    have hfun : (fun ω₁ ω₂ =>
        (if D₁ k < J.S₁.activeThreshold ∨ D₂ k < J.S₂.activeThreshold then 0
         else ((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ *
           ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹ *
           J.crossLinear (D₁ k) (D₂ k) ω₁ ω₂) / J.coupledDen (D₁ k) (D₂ k) ω₁ ω₂) =
        fun ω₁ ω₂ => (((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ *
          ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹) *
          ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I, J.M n₁ n₂ *
            (((midpointNormalVar (D₁ k) (ω₁ n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω₁) *
             ((midpointNormalVar (D₂ k) (ω₂ n₂) : ℂ) / J.resp₂.denObs (D₂ k) ω₂)) := by
      ext ω₁ ω₂; simp only [if_neg hnot, crossLinear, coupledDen]
      rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n₂ _ => by ring
    rw [hfun]
    have hE_pull : jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (fun ω₁ ω₂ =>
        (((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ * ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹) *
          ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I, J.M n₁ n₂ *
            (((midpointNormalVar (D₁ k) (ω₁ n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω₁) *
             ((midpointNormalVar (D₂ k) (ω₂ n₂) : ℂ) / J.resp₂.denObs (D₂ k) ω₂))) =
        (((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ * ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹) *
          ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I, J.M n₁ n₂ *
            (modeExpect J.S₁.I (D₁ k) (fun ω₁ => (midpointNormalVar (D₁ k) (ω₁ n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω₁) *
             modeExpect J.S₂.I (D₂ k) (fun ω₂ => (midpointNormalVar (D₂ k) (ω₂ n₂) : ℂ) / J.resp₂.denObs (D₂ k) ω₂)) := by
      unfold jointModeExpect; simp_rw [modeExpect_const_mul, modeExpect_sum]; congr 1
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      simp_rw [modeExpect_const_mul]; congr 1
      let c₂ : ℂ := modeExpect J.S₂.I (D₂ k) (fun ω₂ =>
        (midpointNormalVar (D₂ k) (ω₂ n₂) : ℂ) / J.resp₂.denObs (D₂ k) ω₂)
      calc modeExpect J.S₁.I (D₁ k) (fun ω =>
              ((midpointNormalVar (D₁ k) (ω n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω) * c₂)
          = modeExpect J.S₁.I (D₁ k) (fun ω =>
              c₂ * ((midpointNormalVar (D₁ k) (ω n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω)) := by congr 1; ext ω; ring
        _ = _ := by rw [modeExpect_const_mul]; ring
    calc (((J.S₁.receivingScale (D₁ k) / J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)) * _
        = (((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
            ((((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ * ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹) *
              ∑ n₁ : J.S₁.I, ∑ n₂ : J.S₂.I, J.M n₁ n₂ *
                (modeExpect J.S₁.I (D₁ k) (fun ω₁ => (midpointNormalVar (D₁ k) (ω₁ n₁) : ℂ) / J.resp₁.denObs (D₁ k) ω₁) *
                 modeExpect J.S₂.I (D₂ k) (fun ω₂ => (midpointNormalVar (D₂ k) (ω₂ n₂) : ℂ) / J.resp₂.denObs (D₂ k) ω₂))) := by
          rw [Complex.ofReal_div]; field_simp [hκ₁_ne, hκ₂_ne]
      _ = _ := congrArg ((((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) * ·) hE_pull.symm
  have hsum_lim := (hpart1.add hpart2).add hcross_zero
  have hlim_eq :
      (J.resp₁.ownCoeff * (invR₂.A_base / invR₂.Z_base) +
          (r : ℂ) ^ 2 * ((J.resp₁.A_base / J.resp₁.Z_base) * invR₂.ownCoeff)) +
        (invR₁.ownCoeff * (deltaR₂.A_base / deltaR₂.Z_base) +
          (r : ℂ) ^ 2 * ((invR₁.A_base / invR₁.Z_base) * deltaR₂.ownCoeff)) + 0 =
      J.resp₁.ownCoeff / J.Z₂_base + (r : ℂ) ^ 2 * (J.resp₂.ownCoeff / J.Z₁_base) := by
    have hcomb2 : (J.resp₁.A_base / J.resp₁.Z_base) * invR₂.ownCoeff +
        (invR₁.A_base / invR₁.Z_base) * deltaR₂.ownCoeff = J.resp₂.ownCoeff / J.Z₁_base := by
      rw [invR₂.ownCoeff_eq, deltaR₂.ownCoeff_eq, J.resp₂.ownCoeff_eq]
      simp only [resp₁, resp₂, invR₁, invR₂, deltaR₂, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        zero_div, sub_zero, add_zero, one_mul]
      field_simp [J.hZ₁_ne, J.hZ₂_ne]; ring
    simp only [invR₂, deltaR₂, zero_div, mul_zero, zero_add, add_zero] at *
    calc J.resp₁.ownCoeff * (1 / J.Z₂_base) +
          (r : ℂ) ^ 2 * ((J.resp₁.A_base / J.resp₁.Z_base) * invR₂.ownCoeff) +
          (r : ℂ) ^ 2 * ((1 / J.Z₁_base) * deltaR₂.ownCoeff)
        = J.resp₁.ownCoeff / J.Z₂_base +
          (r : ℂ) ^ 2 * ((J.resp₁.A_base / J.resp₁.Z_base) * invR₂.ownCoeff +
            (invR₁.A_base / invR₁.Z_base) * deltaR₂.ownCoeff) := by simp [invR₁]; ring
      _ = _ := by rw [hcomb2]
  rw [hlim_eq] at hsum_lim
  refine hsum_lim.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  have hsplit : ∀ ω₁ ω₂,
      J.coupledRatio (D₁ k) (D₂ k) ω₁ ω₂ =
        J.resp₁.ownRatio (D₁ k) ω₁ * invR₂.ownRatio (D₂ k) ω₂ +
        invR₁.ownRatio (D₁ k) ω₁ * deltaR₂.ownRatio (D₂ k) ω₂ +
        (if D₁ k < J.S₁.activeThreshold ∨ D₂ k < J.S₂.activeThreshold then 0
         else ((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ *
           ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹ *
           J.crossLinear (D₁ k) (D₂ k) ω₁ ω₂) / J.coupledDen (D₁ k) (D₂ k) ω₁ ω₂ := fun ω₁ ω₂ => by
    have h1 : invR₁.numObs (D₁ k) ω₁ = 1 := by
      simp [FiniteHeadOwnResponse.numObs, FiniteHeadOwnResponse.linearNum, FiniteHeadOwnResponse.quadNum, invR₁]
    have h2 : invR₂.numObs (D₂ k) ω₂ = 1 := by
      simp [FiniteHeadOwnResponse.numObs, FiniteHeadOwnResponse.linearNum, FiniteHeadOwnResponse.quadNum, invR₂]
    have h3 : deltaR₂.numObs (D₂ k) ω₂ = J.resp₂.numObs (D₂ k) ω₂ - J.A_base := by
      simp [FiniteHeadOwnResponse.numObs, FiniteHeadOwnResponse.linearNum, FiniteHeadOwnResponse.quadNum, deltaR₂, resp₂]
    rw [coupledRatio, coupledNum, coupledDen, FiniteHeadOwnResponse.ownRatio, FiniteHeadOwnResponse.ownRatio,
      FiniteHeadOwnResponse.ownRatio, FiniteHeadOwnResponse.ownRatio, h1, h2, h3,
      show invR₁.denObs (D₁ k) ω₁ = J.resp₁.denObs (D₁ k) ω₁ from rfl,
      show invR₂.denObs (D₂ k) ω₂ = J.resp₂.denObs (D₂ k) ω₂ from rfl,
      show deltaR₂.denObs (D₂ k) ω₂ = J.resp₂.denObs (D₂ k) ω₂ from rfl,
      div_mul_div_comm, div_mul_div_comm, mul_one, one_mul, ← add_div, ← add_div]
  have hE_split : jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (J.coupledRatio (D₁ k) (D₂ k)) =
      jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (fun ω₁ ω₂ => J.resp₁.ownRatio (D₁ k) ω₁ * invR₂.ownRatio (D₂ k) ω₂) +
      jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (fun ω₁ ω₂ => invR₁.ownRatio (D₁ k) ω₁ * deltaR₂.ownRatio (D₂ k) ω₂) +
      jointModeExpect J.S₁.I (D₁ k) J.S₂.I (D₂ k) (fun ω₁ ω₂ =>
        (if D₁ k < J.S₁.activeThreshold ∨ D₂ k < J.S₂.activeThreshold then 0
         else ((J.S₁.receivingScale (D₁ k) : ℝ) : ℂ)⁻¹ *
           ((J.S₂.receivingScale (D₂ k) : ℝ) : ℂ)⁻¹ *
           J.crossLinear (D₁ k) (D₂ k) ω₁ ω₂) / J.coupledDen (D₁ k) (D₂ k) ω₁ ω₂) := by
    unfold jointModeExpect; simp_rw [hsplit, modeExpect_add]
  rw [hE_split]; simp only [invR₁, invR₂, deltaR₂, resp₁, zero_div, mul_zero, sub_zero]; ring

end JointCoupledOwnResponse

/-! ### Actual double-cap first-cap two-time observable `f₂` assembly -/

private lemma continuousOn_unitSquare_inner_integrable {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun v => f u v) volume (0 : ℝ) 1 :=
  (hf.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hv => ⟨hu, hv⟩)).intervalIntegrable_of_Icc (by norm_num)

private lemma continuousOn_unitSquare_outer_integrable {f : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun u => ∫ v in (0 : ℝ)..1, f u v) volume (0 : ℝ) 1 := by
  have hco : ContinuousOn (fun u => ∫ v in (0 : ℝ)..1, f u v) (Icc (0 : ℝ) 1) := by
    rw [show (fun u => ∫ v in (0 : ℝ)..1, f u v) = fun u => ∫ v in Ioc (0 : ℝ) 1, f u v by
      ext u; exact intervalIntegral.integral_of_le (by norm_num)]
    rcases (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf with ⟨B, hB⟩
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => max B 0) ?_ ?_ ?_ ?_
    · intro u hu
      exact ((hf.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hv => ⟨hu, hv⟩)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact le_trans (hB (u, v) ⟨hu, Ioc_subset_Icc_self hv⟩) (le_max_left _ _)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hf.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hu => ⟨hu, Ioc_subset_Icc_self hv⟩)
  exact hco.intervalIntegrable_of_Icc (by norm_num)

private lemma doubleInt_add_const_mul (c : ℂ) {f g : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (f u v + c * g u v)) =
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v) +
      c * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v) := by
  have hi : ∀ u ∈ Icc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..1, (f u v + c * g u v)) =
      (∫ v in (0 : ℝ)..1, f u v) + c * (∫ v in (0 : ℝ)..1, g u v) := fun u hu => by
    rw [intervalIntegral.integral_add (continuousOn_unitSquare_inner_integrable hf hu)
        ((continuousOn_unitSquare_inner_integrable hg hu).const_mul c),
      intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr fun u hu =>
      hi u (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu),
    intervalIntegral.integral_add (continuousOn_unitSquare_outer_integrable hf)
      ((continuousOn_unitSquare_outer_integrable hg).const_mul c),
    intervalIntegral.integral_const_mul]

private lemma doubleInt_const_mul_sub (c : ℂ) {f g : ℝ → ℝ → ℂ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, c * (f u v - g u v)) =
      c * ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v) -
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v)) := by
  have hi : ∀ u ∈ Icc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..1, c * (f u v - g u v)) =
      c * ((∫ v in (0 : ℝ)..1, f u v) - (∫ v in (0 : ℝ)..1, g u v)) := fun u hu => by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (continuousOn_unitSquare_inner_integrable hf hu)
        (continuousOn_unitSquare_inner_integrable hg hu)]
  rw [intervalIntegral.integral_congr fun u hu =>
      hi u (by rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuousOn_unitSquare_outer_integrable hf)
      (continuousOn_unitSquare_outer_integrable hg)]

private lemma intervalIntegrable_unitSum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℂ}
    (hf : ∀ i, IntervalIntegrable (f i) volume (0 : ℝ) 1) :
    IntervalIntegrable (fun x => ∑ i : ι, f i x) volume (0 : ℝ) 1 := by
  have h : IntervalIntegrable (∑ i ∈ (Finset.univ : Finset ι), f i) volume (0 : ℝ) 1 :=
    IntervalIntegrable.sum Finset.univ fun i _ => hf i
  have heq : (∑ i ∈ (Finset.univ : Finset ι), f i) = fun x => ∑ i : ι, f i x := by
    ext x; simp [Finset.sum_apply]
  rwa [heq] at h

private lemma doubleInt_norm_sub_le {f g : ℝ → ℝ → ℂ} {B : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ‖f u v - g u v‖ ≤ B) :
    ‖(∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f u v) -
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v)‖ ≤ B := by
  have hinner : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      (∫ v in (0 : ℝ)..1, f u v) - (∫ v in (0 : ℝ)..1, g u v) = ∫ v in (0 : ℝ)..1, (f u v - g u v) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact (intervalIntegral.integral_sub (continuousOn_unitSquare_inner_integrable hf hu)
      (continuousOn_unitSquare_inner_integrable hg hu)).symm
  rw [← intervalIntegral.integral_sub (continuousOn_unitSquare_outer_integrable hf)
      (continuousOn_unitSquare_outer_integrable hg),
    intervalIntegral.integral_congr hinner]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B) (f := fun u => ∫ v in (0 : ℝ)..1, (f u v - g u v)) fun u hu => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := B) (f := fun v => f u v - g u v) fun v hv => by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
          exact hbd u (Ioc_subset_Icc_self hu) v (Ioc_subset_Icc_self hv)

private lemma jointModeExpect_integral_unit (I₁ : Finset ℕ) (D₁ : ℕ) (I₂ : Finset ℕ) (D₂ : ℕ)
    {F : ModeDraw I₁ D₁ → ModeDraw I₂ D₂ → ℝ → ℂ}
    (hF : ∀ ω₁ ω₂, IntervalIntegrable (F ω₁ ω₂) volume (0 : ℝ) 1) :
    jointModeExpect I₁ D₁ I₂ D₂ (fun ω₁ ω₂ => ∫ t in (0 : ℝ)..1, F ω₁ ω₂ t) =
      ∫ t in (0 : ℝ)..1, jointModeExpect I₁ D₁ I₂ D₂ (fun ω₁ ω₂ => F ω₁ ω₂ t) := by
  unfold jointModeExpect modeExpect
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum fun ω₁ _ =>
      (intervalIntegrable_unitSum fun ω₂ => hF ω₁ ω₂).const_mul _]
  congr 1; refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum fun ω₂ _ => hF ω₁ ω₂]

private lemma scaled_ownRatio_err_and_norm {R : FiniteHeadOwnResponse} {D : ℕ}
    {C_nn K_nn : ℝ} (hD : R.denomThreshold ≤ D)
    (hC : R.scaledRemainderConst ≤ C_nn) (hK : ‖R.ownCoeff‖ ≤ K_nn) :
    let X : ℂ := (((R.S.receivingScale D : ℝ) : ℂ) ^ 2) *
      (modeExpect R.S.I D (R.ownRatio D) - R.A_base / R.Z_base)
    ‖X - R.ownCoeff‖ ≤ C_nn * (D : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance D - 1| * K_nn ∧
    ‖X‖ ≤ C_nn * (D : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance D * K_nn := by
  intro X
  have hb1 : ‖X - (midpointVariance D : ℂ) * R.ownCoeff‖ ≤ C_nn * (D : ℝ) ^ (-(5 : ℝ) / 8) :=
    le_trans (R.norm_scaled_ownRatio_sub_sigma_coeff_le hD)
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  constructor
  · have htri : ‖X - R.ownCoeff‖ ≤
        ‖X - (midpointVariance D : ℂ) * R.ownCoeff‖ +
        ‖((midpointVariance D - 1 : ℝ) : ℂ) * R.ownCoeff‖ := by
      have heq : X - R.ownCoeff = (X - (midpointVariance D : ℂ) * R.ownCoeff) +
          ((midpointVariance D - 1 : ℝ) : ℂ) * R.ownCoeff := by push_cast; ring
      rw [heq]; exact norm_add_le _ _
    have hb2 : ‖((midpointVariance D - 1 : ℝ) : ℂ) * R.ownCoeff‖ ≤
        |midpointVariance D - 1| * K_nn := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hK (abs_nonneg _)
    linarith
  · have htri : ‖X‖ ≤ ‖X - (midpointVariance D : ℂ) * R.ownCoeff‖ +
        ‖(midpointVariance D : ℂ) * R.ownCoeff‖ := by
      have heq : X = (X - (midpointVariance D : ℂ) * R.ownCoeff) +
          (midpointVariance D : ℂ) * R.ownCoeff := by ring
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    have hb2 : ‖(midpointVariance D : ℂ) * R.ownCoeff‖ ≤ midpointVariance D * K_nn := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (midpointVariance_nonneg _)]
      exact mul_le_mul_of_nonneg_left hK (midpointVariance_nonneg _)
    linarith

/-- Exact factorized commutation of the finite product expectation `jointModeExpect`
with the literal double-cap integral `ReplicaDirac.doubleCapIntegral`. -/
theorem jointModeExpect_doubleCapIntegral
    (I₁ : Finset ℕ) (D₁ : ℕ) (I₂ : Finset ℕ) (D₂ : ℕ) (z β a₁ a₂ : ℂ)
    (K₁ : ModeDraw I₁ D₁ → ℂ → ℂ → ℂ) (K₂ : ModeDraw I₂ D₂ → ℂ → ℂ → ℂ)
    (hK₁ : ∀ ω₁, ContinuousOn (fun p : ℝ × ℝ =>
      K₁ ω₁ (2 * a₁ + ReplicaDirac.capAlpha z β p.1 p.2)
        (2 * a₁ + ReplicaDirac.capAlphaPrime z β p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hK₂ : ∀ ω₂, ContinuousOn (fun p : ℝ × ℝ =>
      K₂ ω₂ (2 * a₂ + ReplicaDirac.capAlpha z β p.1 p.2)
        (2 * a₂ + ReplicaDirac.capAlphaPrime z β p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    jointModeExpect I₁ D₁ I₂ D₂
        (fun ω₁ ω₂ => ReplicaDirac.doubleCapIntegral z β a₁ a₂ (K₁ ω₁) (K₂ ω₂)) =
      ReplicaDirac.doubleCapIntegral z β a₁ a₂
        (fun S T => modeExpect I₁ D₁ (fun ω₁ => K₁ ω₁ S T))
        (fun S T => modeExpect I₂ D₂ (fun ω₂ => K₂ ω₂ S T)) := by
  let G : ModeDraw I₁ D₁ → ModeDraw I₂ D₂ → ℝ → ℝ → ℂ := fun ω₁ ω₂ u v =>
    K₁ ω₁ (2 * a₁ + ReplicaDirac.capAlpha z β u v) (2 * a₁ + ReplicaDirac.capAlphaPrime z β u v) *
    K₂ ω₂ (2 * a₂ + ReplicaDirac.capAlpha z β u v) (2 * a₂ + ReplicaDirac.capAlphaPrime z β u v)
  have hG_cont : ∀ ω₁ ω₂, ContinuousOn (fun p : ℝ × ℝ => G ω₁ ω₂ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun ω₁ ω₂ => (hK₁ ω₁).mul (hK₂ ω₂)
  unfold ReplicaDirac.doubleCapIntegral
  have hpull : jointModeExpect I₁ D₁ I₂ D₂
        (fun ω₁ ω₂ => ReplicaDirac.doubleCapPrefactor z β * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G ω₁ ω₂ u v) =
      ReplicaDirac.doubleCapPrefactor z β *
        jointModeExpect I₁ D₁ I₂ D₂ (fun ω₁ ω₂ => ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G ω₁ ω₂ u v) := by
    unfold jointModeExpect; simp_rw [modeExpect_const_mul]
  change jointModeExpect I₁ D₁ I₂ D₂
      (fun ω₁ ω₂ => ReplicaDirac.doubleCapPrefactor z β * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G ω₁ ω₂ u v) = _
  rw [hpull, jointModeExpect_integral_unit I₁ D₁ I₂ D₂
      (fun ω₁ ω₂ => continuousOn_unitSquare_outer_integrable (hG_cont ω₁ ω₂))]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  rw [jointModeExpect_integral_unit I₁ D₁ I₂ D₂
      (fun ω₁ ω₂ => continuousOn_unitSquare_inner_integrable (hG_cont ω₁ ω₂) hu)]
  refine intervalIntegral.integral_congr fun v _ => ?_
  exact jointModeExpect_mul I₁ D₁ I₂ D₂
    (fun ω₁ => K₁ ω₁ (2 * a₁ + ReplicaDirac.capAlpha z β u v) (2 * a₁ + ReplicaDirac.capAlphaPrime z β u v))
    (fun ω₂ => K₂ ω₂ (2 * a₂ + ReplicaDirac.capAlpha z β u v) (2 * a₂ + ReplicaDirac.capAlphaPrime z β u v))

/-- Actual two-factor double-cap co-moving source wired directly into
`ReplicaDirac.doubleCapIntegral` for the original two-time first-cap observable
`f₂(ω₁, ω₂) = -(4N / (Z₁(ω₁) Z₂(ω₂))) (A_{t₁}(ω₁, ω₂) + A_{t₂}(ω₁, ω₂))`. -/
structure JointDoubleCapCoMovingSource where
  S₁ : FiniteHeadDensitySource
  S₂ : FiniteHeadDensitySource
  N : ℕ
  β : ℝ
  a₁ : ℂ
  a₂ : ℂ
  t₁ : ℝ
  t₂ : ℝ
  Z₁_base : ℂ
  Z₂_base : ℂ
  V₁ : S₁.I → ℂ
  V₂ : S₂.I → ℂ
  F₁_base : ℂ → ℂ → ℂ
  F₂_base : ℂ → ℂ → ℂ
  L₁ : ℂ → ℂ → S₁.I → ℂ
  L₂ : ℂ → ℂ → S₂.I → ℂ
  Q₁ : ℂ → ℂ → S₁.I → S₁.I → ℂ
  Q₂ : ℂ → ℂ → S₂.I → S₂.I → ℂ
  hZ₁_ne : Z₁_base ≠ 0
  hZ₂_ne : Z₂_base ≠ 0
  hF₁_cont : ∀ τ : Bool, ContinuousOn (fun p : ℝ × ℝ =>
    F₁_base (2 * a₁ + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2)
      (2 * a₁ + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2))
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hF₂_cont : ∀ τ : Bool, ContinuousOn (fun p : ℝ × ℝ =>
    F₂_base (2 * a₂ + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2)
      (2 * a₂ + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2))
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hL₁_cont : ∀ (τ : Bool) (n : S₁.I), ContinuousOn (fun p : ℝ × ℝ =>
    L₁ (2 * a₁ + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2)
      (2 * a₁ + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2) n)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hL₂_cont : ∀ (τ : Bool) (n : S₂.I), ContinuousOn (fun p : ℝ × ℝ =>
    L₂ (2 * a₂ + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2)
      (2 * a₂ + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2) n)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hQ₁_cont : ∀ (τ : Bool) (n m : S₁.I), ContinuousOn (fun p : ℝ × ℝ =>
    Q₁ (2 * a₁ + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2)
      (2 * a₁ + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2) n m)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  hQ₂_cont : ∀ (τ : Bool) (n m : S₂.I), ContinuousOn (fun p : ℝ × ℝ =>
    Q₂ (2 * a₂ + ReplicaDirac.capAlpha (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2)
      (2 * a₂ + ReplicaDirac.capAlphaPrime (((β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then t₂ else t₁) : ℂ)) (β : ℂ) p.1 p.2) n m)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

namespace JointDoubleCapCoMovingSource

def zCap (G : JointDoubleCapCoMovingSource) (τ : Bool) : ℂ :=
  ((G.β / 2 : ℝ) : ℂ) + Complex.I * ((if τ then G.t₂ else G.t₁) : ℂ)

def factor₁At (G : JointDoubleCapCoMovingSource) (S T : ℂ) : FiniteHeadOwnResponse :=
  { S := G.S₁, A_base := G.F₁_base S T, Z_base := G.Z₁_base, L := G.L₁ S T, Q := G.Q₁ S T,
    V := G.V₁, hZ_ne := G.hZ₁_ne }

def factor₂At (G : JointDoubleCapCoMovingSource) (S T : ℂ) : FiniteHeadOwnResponse :=
  { S := G.S₂, A_base := G.F₂_base S T, Z_base := G.Z₂_base, L := G.L₂ S T, Q := G.Q₂ S T,
    V := G.V₂, hZ_ne := G.hZ₂_ne }

/-- Per-draw own-normalized cap ratio `A_τ(ω₁, ω₂) / (Z₁(ω₁) Z₂(ω₂))` expressed via
the literal `ReplicaDirac.doubleCapIntegral`. -/
def capRatioObs (G : JointDoubleCapCoMovingSource) (τ : Bool) (D₁ D₂ : ℕ)
    (ω₁ : ModeDraw G.S₁.I D₁) (ω₂ : ModeDraw G.S₂.I D₂) : ℂ :=
  ReplicaDirac.doubleCapIntegral (G.zCap τ) (G.β : ℂ) G.a₁ G.a₂
    (fun S T => (G.factor₁At S T).ownRatio D₁ ω₁)
    (fun S T => (G.factor₂At S T).ownRatio D₂ ω₂)

/-- Base own-normalized cap ratio `A_{τ,base} / (Z₁ Z₂)`. -/
def capRatioBase (G : JointDoubleCapCoMovingSource) (τ : Bool) : ℂ :=
  ReplicaDirac.doubleCapIntegral (G.zCap τ) (G.β : ℂ) G.a₁ G.a₂
    (fun S T => G.F₁_base S T / G.Z₁_base)
    (fun S T => G.F₂_base S T / G.Z₂_base)

/-- Actual two-time first-cap observable
`f_{2, D₁, D₂}(ω₁, ω₂) = -4N (A_{t₁}/(Z₁ Z₂) + A_{t₂}/(Z₁ Z₂))`. -/
def f2Obs (G : JointDoubleCapCoMovingSource) (D₁ D₂ : ℕ)
    (ω₁ : ModeDraw G.S₁.I D₁) (ω₂ : ModeDraw G.S₂.I D₂) : ℂ :=
  -(4 * (G.N : ℂ)) * (G.capRatioObs false D₁ D₂ ω₁ ω₂ + G.capRatioObs true D₁ D₂ ω₁ ω₂)

def f2Base (G : JointDoubleCapCoMovingSource) : ℂ :=
  -(4 * (G.N : ℂ)) * (G.capRatioBase false + G.capRatioBase true)

/-- Factor-1 double-cap receiving coefficient `b_{2,1}` at `gZ = 0`. -/
def b2Factor₁ (G : JointDoubleCapCoMovingSource) : ℂ :=
  -(4 * (G.N : ℂ)) *
    (ReplicaDirac.doubleCapIntegral (G.zCap false) (G.β : ℂ) G.a₁ G.a₂
        (fun S T => (G.factor₁At S T).ownCoeff) (fun S T => G.F₂_base S T / G.Z₂_base) +
      ReplicaDirac.doubleCapIntegral (G.zCap true) (G.β : ℂ) G.a₁ G.a₂
        (fun S T => (G.factor₁At S T).ownCoeff) (fun S T => G.F₂_base S T / G.Z₂_base))

/-- Factor-2 exchanged double-cap receiving coefficient `b_{2,2}` at `gZ = 0`. -/
def b2Factor₂ (G : JointDoubleCapCoMovingSource) : ℂ :=
  -(4 * (G.N : ℂ)) *
    (ReplicaDirac.doubleCapIntegral (G.zCap false) (G.β : ℂ) G.a₁ G.a₂
        (fun S T => G.F₁_base S T / G.Z₁_base) (fun S T => (G.factor₂At S T).ownCoeff) +
      ReplicaDirac.doubleCapIntegral (G.zCap true) (G.β : ℂ) G.a₁ G.a₂
        (fun S T => G.F₁_base S T / G.Z₁_base) (fun S T => (G.factor₂At S T).ownCoeff))

private lemma family_cont_helpers {S : FiniteHeadDensitySource} {Z_base : ℂ} (hZ : Z_base ≠ 0)
    {V : S.I → ℂ} {s : Set (ℝ × ℝ)}
    {F : ℝ × ℝ → ℂ} {L : ℝ × ℝ → S.I → ℂ} {Q : ℝ × ℝ → S.I → S.I → ℂ}
    (hF : ContinuousOn F s) (hL : ∀ n, ContinuousOn (fun p => L p n) s)
    (hQ : ∀ n m, ContinuousOn (fun p => Q p n m) s) :
    let resp : ℝ × ℝ → FiniteHeadOwnResponse := fun p =>
      { S := S, A_base := F p, Z_base := Z_base, L := L p, Q := Q p, V := V, hZ_ne := hZ }
    (∀ (D : ℕ) (ω : ModeDraw S.I D), ContinuousOn (fun p => (resp p).ownRatio D ω) s) ∧
    ContinuousOn (fun p => (resp p).scaledRemainderConst) s ∧
    ContinuousOn (fun p => (resp p).ownCoeff) s := by
  intro resp
  refine ⟨?_, ?_, ?_⟩
  · intro D ω
    let d₀ : ℂ := Z_base + if D < S.activeThreshold then 0
      else ((S.receivingScale D : ℝ) : ℂ)⁻¹ * ∑ n : S.I, V n * (midpointNormalVar D (ω n) : ℂ)
    have hrew : (fun p => (resp p).ownRatio D ω) = fun p =>
        (F p + if D < S.activeThreshold then 0
          else ((S.receivingScale D : ℝ) : ℂ)⁻¹ * (∑ n : S.I, L p n * (midpointNormalVar D (ω n) : ℂ)) +
            (((S.receivingScale D : ℝ) : ℂ)⁻¹) ^ 2 *
              (∑ n : S.I, ∑ m : S.I, Q p n m * (midpointNormalVar D (ω n) : ℂ) * (midpointNormalVar D (ω m) : ℂ))) /
          d₀ := rfl
    rw [hrew]
    by_cases hD : D < S.activeThreshold
    · simp only [if_pos hD, add_zero]; exact hF.div_const d₀
    · simp only [if_neg hD]
      exact (hF.add ((continuousOn_const.mul (continuousOn_finset_sum _ fun n _ =>
          (hL n).mul continuousOn_const)).add
        (continuousOn_const.mul (continuousOn_finset_sum _ fun n _ =>
          continuousOn_finset_sum _ fun m _ => ((hQ n m).mul continuousOn_const).mul continuousOn_const)))).div_const d₀
  · let nV : ℝ := ∑ n : S.I, ‖V n‖
    have hrew : (fun p => (resp p).scaledRemainderConst) = fun p =>
        S.m * (∑ n : S.I, ∑ m : S.I, ‖Q p n m‖) * nV / ‖Z_base‖ ^ 2 +
        S.m * (∑ n : S.I, ‖L p n‖) * nV ^ 2 / ‖Z_base‖ ^ 3 +
        S.m ^ 2 * (∑ n : S.I, ∑ m : S.I, ‖Q p n m‖) * nV ^ 2 / ‖Z_base‖ ^ 3 +
        2 * S.m * (‖F p‖ + S.m * (∑ n : S.I, ‖L p n‖) + S.m ^ 2 * (∑ n : S.I, ∑ m : S.I, ‖Q p n m‖)) *
          nV ^ 3 / ‖Z_base‖ ^ 4 := rfl
    rw [hrew]
    have hLn : ContinuousOn (fun p => ∑ n : S.I, ‖L p n‖) s :=
      continuousOn_finset_sum _ fun n _ => (hL n).norm
    have hQn : ContinuousOn (fun p => ∑ n : S.I, ∑ m : S.I, ‖Q p n m‖) s :=
      continuousOn_finset_sum _ fun n _ => continuousOn_finset_sum _ fun m _ => (hQ n m).norm
    exact (((((continuousOn_const.mul hQn).mul continuousOn_const).div_const _).add
      (((continuousOn_const.mul hLn).mul continuousOn_const).div_const _)).add
      (((continuousOn_const.mul hQn).mul continuousOn_const).div_const _)).add
      (((continuousOn_const.mul ((hF.norm.add (continuousOn_const.mul hLn)).add
        (continuousOn_const.mul hQn))).mul continuousOn_const).div_const _)
  · have hrew : (fun p => (resp p).ownCoeff) = fun p =>
        (∑ n : S.I, Q p n n) / Z_base - (∑ n : S.I, L p n * V n) / Z_base ^ 2 +
        F p * (∑ n : S.I, V n ^ 2) / Z_base ^ 3 := by ext p; exact (resp p).ownCoeff_eq
    rw [hrew]
    exact (((continuousOn_finset_sum _ fun n _ => hQ n n).div_const _).sub
      ((continuousOn_finset_sum _ fun n _ => (hL n).mul continuousOn_const).div_const _)).add
      ((hF.mul continuousOn_const).div_const _)

/-- Terminal two-factor double-cap `f₂` assembly theorem:
`lim_{k → ∞} κ₁(D₁(k))² (𝔼[f_{2, D₁(k), D₂(k)}] - f_{2,base}) = b_{2,1} + r² b_{2,2}`
for any independent sequences `D₁, D₂ → ∞` with `κ₁(D₁(k)) / κ₂(D₂(k)) → r`. -/
theorem joint_doubleCap_f2_tendsto (G : JointDoubleCapCoMovingSource)
    (D₁ D₂ : ℕ → ℕ) (r : ℝ)
    (hD₁ : Tendsto D₁ atTop atTop) (hD₂ : Tendsto D₂ atTop atTop)
    (hratio : Tendsto (fun k => G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k))
      atTop (𝓝 r)) :
    Tendsto (fun k : ℕ =>
        (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
          (jointModeExpect G.S₁.I (D₁ k) G.S₂.I (D₂ k) (G.f2Obs (D₁ k) (D₂ k)) - G.f2Base))
      atTop (𝓝 (G.b2Factor₁ + (r : ℂ) ^ 2 * G.b2Factor₂)) := by
  have hcap : ∀ τ : Bool,
      Tendsto (fun k : ℕ =>
          (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
            (jointModeExpect G.S₁.I (D₁ k) G.S₂.I (D₂ k) (G.capRatioObs τ (D₁ k) (D₂ k)) -
              G.capRatioBase τ))
        atTop (𝓝 (ReplicaDirac.doubleCapIntegral (G.zCap τ) (G.β : ℂ) G.a₁ G.a₂
            (fun S T => (G.factor₁At S T).ownCoeff) (fun S T => G.F₂_base S T / G.Z₂_base) +
          (r : ℂ) ^ 2 * ReplicaDirac.doubleCapIntegral (G.zCap τ) (G.β : ℂ) G.a₁ G.a₂
            (fun S T => G.F₁_base S T / G.Z₁_base) (fun S T => (G.factor₂At S T).ownCoeff))) := by
    intro τ
    let z := G.zCap τ
    let s₁ : ℝ → ℝ → ℂ := fun u v => 2 * G.a₁ + ReplicaDirac.capAlpha z (G.β : ℂ) u v
    let t₁c : ℝ → ℝ → ℂ := fun u v => 2 * G.a₁ + ReplicaDirac.capAlphaPrime z (G.β : ℂ) u v
    let s₂ : ℝ → ℝ → ℂ := fun u v => 2 * G.a₂ + ReplicaDirac.capAlpha z (G.β : ℂ) u v
    let t₂c : ℝ → ℝ → ℂ := fun u v => 2 * G.a₂ + ReplicaDirac.capAlphaPrime z (G.β : ℂ) u v
    have hK_comp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hc₁ := family_cont_helpers (S := G.S₁) G.hZ₁_ne (V := G.V₁)
      (F := fun p => G.F₁_base (s₁ p.1 p.2) (t₁c p.1 p.2))
      (L := fun p => G.L₁ (s₁ p.1 p.2) (t₁c p.1 p.2))
      (Q := fun p => G.Q₁ (s₁ p.1 p.2) (t₁c p.1 p.2))
      (G.hF₁_cont τ) (G.hL₁_cont τ) (G.hQ₁_cont τ)
    have hc₂ := family_cont_helpers (S := G.S₂) G.hZ₂_ne (V := G.V₂)
      (F := fun p => G.F₂_base (s₂ p.1 p.2) (t₂c p.1 p.2))
      (L := fun p => G.L₂ (s₂ p.1 p.2) (t₂c p.1 p.2))
      (Q := fun p => G.Q₂ (s₂ p.1 p.2) (t₂c p.1 p.2))
      (G.hF₂_cont τ) (G.hL₂_cont τ) (G.hQ₂_cont τ)
    rcases hK_comp.exists_bound_of_continuousOn hc₁.2.1 with ⟨Mrem₁, hMrem₁⟩
    rcases hK_comp.exists_bound_of_continuousOn hc₂.2.1 with ⟨Mrem₂, hMrem₂⟩
    rcases hK_comp.exists_bound_of_continuousOn hc₁.2.2 with ⟨Mcoeff₁, hMcoeff₁⟩
    rcases hK_comp.exists_bound_of_continuousOn hc₂.2.2 with ⟨Mcoeff₂, hMcoeff₂⟩
    rcases hK_comp.exists_bound_of_continuousOn ((G.hF₁_cont τ).div_const G.Z₁_base) with ⟨MF₁, hMF₁⟩
    rcases hK_comp.exists_bound_of_continuousOn ((G.hF₂_cont τ).div_const G.Z₂_base) with ⟨MF₂, hMF₂⟩
    set D₁_thr : ℕ := (G.factor₁At 0 0).denomThreshold
    set D₂_thr : ℕ := (G.factor₂At 0 0).denomThreshold
    set C₁_nn := max Mrem₁ 0; set C₂_nn := max Mrem₂ 0
    set K₁_nn := max Mcoeff₁ 0; set K₂_nn := max Mcoeff₂ 0
    set B₁_nn := max MF₁ 0; set B₂_nn := max MF₂ 0
    let g_k : ℕ → ℝ → ℝ → ℂ := fun k u v =>
      (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
        (modeExpect G.S₁.I (D₁ k) ((G.factor₁At (s₁ u v) (t₁c u v)).ownRatio (D₁ k)) *
            modeExpect G.S₂.I (D₂ k) ((G.factor₂At (s₂ u v) (t₂c u v)).ownRatio (D₂ k)) -
          (G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base))
    let g_lim : ℝ → ℝ → ℂ := fun u v =>
      (G.factor₁At (s₁ u v) (t₁c u v)).ownCoeff * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base) +
      (r : ℂ) ^ 2 * ((G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) * (G.factor₂At (s₂ u v) (t₂c u v)).ownCoeff)
    let err : ℕ → ℝ := fun k =>
      B₂_nn * (C₁_nn * (D₁ k : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance (D₁ k) - 1| * K₁_nn) +
      B₁_nn * ((G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k)) ^ 2 *
          (C₂_nn * (D₂ k : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance (D₂ k) - 1| * K₂_nn) +
        |(G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k)) ^ 2 - r ^ 2| * K₂_nn) +
      (C₁_nn * (D₁ k : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance (D₁ k) * K₁_nn) *
        ((G.S₂.receivingScale (D₂ k)) ^ 2)⁻¹ *
        (C₂_nn * (D₂ k : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance (D₂ k) * K₂_nn)
    have herr_zero : Tendsto err atTop (𝓝 0) := by
      have hrp : ∀ {D : ℕ → ℕ}, Tendsto D atTop atTop →
          Tendsto (fun k => (D k : ℝ) ^ (-(5 : ℝ) / 8)) atTop (𝓝 0) := fun hD => by
        simpa [show -(5 / 8 : ℝ) = -(5 : ℝ) / 8 by ring] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 8)).comp (tendsto_natCast_atTop_atTop.comp hD)
      have hv_err : ∀ {D : ℕ → ℕ}, Tendsto D atTop atTop →
          Tendsto (fun k => |midpointVariance (D k) - 1|) atTop (𝓝 (0 : ℝ)) := fun hD => by
        have hsub := (midpointVariance_tendsto_one.comp hD).sub_const 1
        rw [sub_self] at hsub
        simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hsub
      have hr2 := hratio.pow 2
      have hr2_err : Tendsto (fun k =>
          |(G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k)) ^ 2 - r ^ 2|) atTop (𝓝 (0 : ℝ)) := by
        have hsub := hr2.sub_const (r ^ 2)
        rw [sub_self] at hsub
        simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hsub
      have hκ₂_inv : Tendsto (fun k => ((G.S₂.receivingScale (D₂ k)) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          ((tendsto_natCast_atTop_atTop.comp hD₂).atTop_div_const G.S₂.hm))
      have h1 : Tendsto (fun k =>
          B₂_nn * (C₁_nn * (D₁ k : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance (D₁ k) - 1| * K₁_nn)) atTop (𝓝 0) := by
        simpa using ((((hrp hD₁).const_mul C₁_nn).add ((hv_err hD₁).mul_const K₁_nn)).const_mul B₂_nn)
      have h2 : Tendsto (fun k =>
          B₁_nn * ((G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k)) ^ 2 *
              (C₂_nn * (D₂ k : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance (D₂ k) - 1| * K₂_nn) +
            |(G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k)) ^ 2 - r ^ 2| * K₂_nn)) atTop (𝓝 0) := by
        simpa using ((hr2.mul (((hrp hD₂).const_mul C₂_nn).add ((hv_err hD₂).mul_const K₂_nn))).add
          (hr2_err.mul_const K₂_nn)).const_mul B₁_nn
      have h3 : Tendsto (fun k =>
          (C₁_nn * (D₁ k : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance (D₁ k) * K₁_nn) *
            ((G.S₂.receivingScale (D₂ k)) ^ 2)⁻¹ *
            (C₂_nn * (D₂ k : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance (D₂ k) * K₂_nn)) atTop (𝓝 0) := by
        simpa using (((((hrp hD₁).const_mul C₁_nn).add ((midpointVariance_tendsto_one.comp hD₁).mul_const K₁_nn)).mul
          hκ₂_inv).mul (((hrp hD₂).const_mul C₂_nn).add ((midpointVariance_tendsto_one.comp hD₂).mul_const K₂_nn)))
      simpa [err] using (h1.add h2).add h3
    have hunif : ∀ᶠ k in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        ‖g_k k u v - g_lim u v‖ ≤ err k := by
      filter_upwards [hD₁.eventually (eventually_ge_atTop D₁_thr),
        hD₂.eventually (eventually_ge_atTop D₂_thr)] with k hk₁ hk₂ u hu v hv
      have hp : (u, v) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hu, hv⟩
      set R₁ := G.factor₁At (s₁ u v) (t₁c u v)
      set R₂ := G.factor₂At (s₂ u v) (t₂c u v)
      have hD₁_thr : R₁.denomThreshold ≤ D₁ k := hk₁
      have hD₂_thr : R₂.denomThreshold ≤ D₂ k := hk₂
      have hκ₂_pos : 0 < G.S₂.receivingScale (D₂ k) :=
        G.S₂.receivingScale_pos (le_trans R₂.one_le_denomThreshold hD₂_thr)
      have hκ₂_ne : ((G.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt hκ₂_pos)
      set X₁ := (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
        (modeExpect G.S₁.I (D₁ k) (R₁.ownRatio (D₁ k)) - R₁.A_base / R₁.Z_base)
      set X₂ := (((G.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ^ 2) *
        (modeExpect G.S₂.I (D₂ k) (R₂.ownRatio (D₂ k)) - R₂.A_base / R₂.Z_base)
      have h1_pair := scaled_ownRatio_err_and_norm hD₁_thr
        (show R₁.scaledRemainderConst ≤ C₁_nn from
          le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMrem₁ (u, v) hp)) (le_max_left Mrem₁ 0))
        (show ‖R₁.ownCoeff‖ ≤ K₁_nn from le_trans (hMcoeff₁ (u, v) hp) (le_max_left Mcoeff₁ 0))
      have h2_pair := scaled_ownRatio_err_and_norm hD₂_thr
        (show R₂.scaledRemainderConst ≤ C₂_nn from
          le_trans (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMrem₂ (u, v) hp)) (le_max_left Mrem₂ 0))
        (show ‖R₂.ownCoeff‖ ≤ K₂_nn from le_trans (hMcoeff₂ (u, v) hp) (le_max_left Mcoeff₂ 0))
      set ρ : ℝ := G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k)
      have hdiff_id : g_k k u v - g_lim u v =
          (X₁ - R₁.ownCoeff) * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base) +
          (G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) *
            (((ρ : ℂ) ^ 2) * (X₂ - R₂.ownCoeff) + (((ρ ^ 2 - r ^ 2 : ℝ) : ℂ) * R₂.ownCoeff)) +
          X₁ * ((((G.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ^ 2)⁻¹ * X₂) := by
        dsimp only [g_k, g_lim]
        simp only [X₁, X₂, ρ, R₁, R₂, factor₁At, factor₂At, Complex.ofReal_div,
          Complex.ofReal_sub, Complex.ofReal_pow]
        field_simp [hκ₂_ne]
        ring
      rw [hdiff_id]
      have hF₁_le : ‖G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base‖ ≤ B₁_nn :=
        le_trans (hMF₁ (u, v) hp) (le_max_left _ _)
      have hF₂_le : ‖G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base‖ ≤ B₂_nn :=
        le_trans (hMF₂ (u, v) hp) (le_max_left _ _)
      have ha : ‖(X₁ - R₁.ownCoeff) * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base)‖ ≤
          B₂_nn * (C₁_nn * (D₁ k : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance (D₁ k) - 1| * K₁_nn) := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul hF₂_le h1_pair.1 (norm_nonneg _) (le_max_right _ _)
      have hb : ‖(G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) *
            (((ρ : ℂ) ^ 2) * (X₂ - R₂.ownCoeff) + (((ρ ^ 2 - r ^ 2 : ℝ) : ℂ) * R₂.ownCoeff))‖ ≤
          B₁_nn * (ρ ^ 2 * (C₂_nn * (D₂ k : ℝ) ^ (-(5 : ℝ) / 8) + |midpointVariance (D₂ k) - 1| * K₂_nn) +
            |ρ ^ 2 - r ^ 2| * K₂_nn) := by
        rw [norm_mul]
        apply mul_le_mul hF₁_le _ (norm_nonneg _) (le_max_right _ _)
        refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
        · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact mul_le_mul_of_nonneg_left h2_pair.1 (sq_nonneg ρ)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (le_trans (hMcoeff₂ (u, v) hp) (le_max_left _ _)) (abs_nonneg _)
      have hc : ‖X₁ * ((((G.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ^ 2)⁻¹ * X₂)‖ ≤
          (C₁_nn * (D₁ k : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance (D₁ k) * K₁_nn) *
            ((G.S₂.receivingScale (D₂ k)) ^ 2)⁻¹ *
            (C₂_nn * (D₂ k : ℝ) ^ (-(5 : ℝ) / 8) + midpointVariance (D₂ k) * K₂_nn) := by
        rw [norm_mul X₁, norm_mul (((G.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ^ 2)⁻¹,
          norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hκ₂_pos.le, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1_pair.2 (by positivity)) h2_pair.2
          (norm_nonneg _) (mul_nonneg (le_trans (norm_nonneg _) h1_pair.2) (by positivity))
      dsimp only [err]
      linarith [norm_add_le ((X₁ - R₁.ownCoeff) * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base) +
          (G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) *
            (((ρ : ℂ) ^ 2) * (X₂ - R₂.ownCoeff) + (((ρ ^ 2 - r ^ 2 : ℝ) : ℂ) * R₂.ownCoeff)))
          (X₁ * ((((G.S₂.receivingScale (D₂ k) : ℝ) : ℂ) ^ 2)⁻¹ * X₂)),
        norm_add_le ((X₁ - R₁.ownCoeff) * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base))
          ((G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) *
            (((ρ : ℂ) ^ 2) * (X₂ - R₂.ownCoeff) + (((ρ ^ 2 - r ^ 2 : ℝ) : ℂ) * R₂.ownCoeff)))]
    have ha_lim_cont : ContinuousOn (fun p : ℝ × ℝ =>
        (G.factor₁At (s₁ p.1 p.2) (t₁c p.1 p.2)).ownCoeff *
        (G.F₂_base (s₂ p.1 p.2) (t₂c p.1 p.2) / G.Z₂_base)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hc₁.2.2.mul ((G.hF₂_cont τ).div_const G.Z₂_base)
    have hb_lim_cont : ContinuousOn (fun p : ℝ × ℝ =>
        (G.F₁_base (s₁ p.1 p.2) (t₁c p.1 p.2) / G.Z₁_base) *
        (G.factor₂At (s₂ p.1 p.2) (t₂c p.1 p.2)).ownCoeff) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      ((G.hF₁_cont τ).div_const G.Z₁_base).mul hc₂.2.2
    have hg_lim_cont : ContinuousOn (fun p : ℝ × ℝ => g_lim p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      ha_lim_cont.add (continuousOn_const.mul hb_lim_cont)
    have hE_prod_cont : ∀ k, ContinuousOn (fun p : ℝ × ℝ =>
        modeExpect G.S₁.I (D₁ k) ((G.factor₁At (s₁ p.1 p.2) (t₁c p.1 p.2)).ownRatio (D₁ k)) *
        modeExpect G.S₂.I (D₂ k) ((G.factor₂At (s₂ p.1 p.2) (t₂c p.1 p.2)).ownRatio (D₂ k)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun k =>
      (continuousOn_const.mul (continuousOn_finset_sum _ fun ω₁ _ => hc₁.1 (D₁ k) ω₁)).mul
        (continuousOn_const.mul (continuousOn_finset_sum _ fun ω₂ _ => hc₂.1 (D₂ k) ω₂))
    have hb_base_cont := ((G.hF₁_cont τ).div_const G.Z₁_base).mul ((G.hF₂_cont τ).div_const G.Z₂_base)
    have hg_k_cont : ∀ k, ContinuousOn (fun p : ℝ × ℝ => g_k k p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      fun k => continuousOn_const.mul ((hE_prod_cont k).sub hb_base_cont)
    have hlim_dbl : Tendsto (fun k =>
        ReplicaDirac.doubleCapPrefactor z (G.β : ℂ) * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_k k u v))
        atTop (𝓝 (ReplicaDirac.doubleCapPrefactor z (G.β : ℂ) *
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_lim u v))) := by
      have hz := squeeze_zero_norm'
        (f := fun k => ReplicaDirac.doubleCapPrefactor z (G.β : ℂ) * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_k k u v) -
          ReplicaDirac.doubleCapPrefactor z (G.β : ℂ) * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_lim u v))
        (a := fun k => ‖ReplicaDirac.doubleCapPrefactor z (G.β : ℂ)‖ * err k) (by
          filter_upwards [hunif] with k hk
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left (doubleInt_norm_sub_le (hg_k_cont k) hg_lim_cont hk) (norm_nonneg _))
        (by simpa using herr_zero.const_mul ‖ReplicaDirac.doubleCapPrefactor z (G.β : ℂ)‖)
      simpa using hz.add_const (ReplicaDirac.doubleCapPrefactor z (G.β : ℂ) *
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_lim u v))
    have hlim_eq : ReplicaDirac.doubleCapPrefactor z (G.β : ℂ) *
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_lim u v) =
        ReplicaDirac.doubleCapIntegral z (G.β : ℂ) G.a₁ G.a₂
          (fun S T => (G.factor₁At S T).ownCoeff) (fun S T => G.F₂_base S T / G.Z₂_base) +
        (r : ℂ) ^ 2 * ReplicaDirac.doubleCapIntegral z (G.β : ℂ) G.a₁ G.a₂
          (fun S T => G.F₁_base S T / G.Z₁_base) (fun S T => (G.factor₂At S T).ownCoeff) := by
      unfold ReplicaDirac.doubleCapIntegral
      rw [show (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_lim u v) =
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
            (G.factor₁At (s₁ u v) (t₁c u v)).ownCoeff * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base)) +
          (r : ℂ) ^ 2 * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
            (G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) * (G.factor₂At (s₂ u v) (t₂c u v)).ownCoeff) from
        doubleInt_add_const_mul ((r : ℂ) ^ 2) ha_lim_cont hb_lim_cont]
      dsimp only [s₁, t₁c, s₂, t₂c]; ring
    rw [hlim_eq] at hlim_dbl
    refine hlim_dbl.congr' (Eventually.of_forall fun k => ?_)
    have hcomm := jointModeExpect_doubleCapIntegral G.S₁.I (D₁ k) G.S₂.I (D₂ k) z (G.β : ℂ) G.a₁ G.a₂
      (fun ω₁ S T => (G.factor₁At S T).ownRatio (D₁ k) ω₁)
      (fun ω₂ S T => (G.factor₂At S T).ownRatio (D₂ k) ω₂)
      (hc₁.1 (D₁ k)) (hc₂.1 (D₂ k))
    dsimp only at hcomm ⊢; unfold capRatioObs capRatioBase
    rw [show G.zCap τ = z from rfl, hcomm]; unfold ReplicaDirac.doubleCapIntegral
    rw [show (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g_k k u v) =
        (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
          ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
              modeExpect G.S₁.I (D₁ k) ((G.factor₁At (s₁ u v) (t₁c u v)).ownRatio (D₁ k)) *
              modeExpect G.S₂.I (D₂ k) ((G.factor₂At (s₂ u v) (t₂c u v)).ownRatio (D₂ k))) -
           (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
              (G.F₁_base (s₁ u v) (t₁c u v) / G.Z₁_base) * (G.F₂_base (s₂ u v) (t₂c u v) / G.Z₂_base))) from
      doubleInt_const_mul_sub (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) (hE_prod_cont k) hb_base_cont]
    dsimp only [s₁, t₁c, s₂, t₂c]
    rw [mul_left_comm, mul_sub]
    rfl
  have hsum := ((hcap false).add (hcap true)).const_mul (-(4 * (G.N : ℂ)))
  have hlim_rew : -(4 * (G.N : ℂ)) *
      ((ReplicaDirac.doubleCapIntegral (G.zCap false) (G.β : ℂ) G.a₁ G.a₂
          (fun S T => (G.factor₁At S T).ownCoeff) (fun S T => G.F₂_base S T / G.Z₂_base) +
        (r : ℂ) ^ 2 * ReplicaDirac.doubleCapIntegral (G.zCap false) (G.β : ℂ) G.a₁ G.a₂
          (fun S T => G.F₁_base S T / G.Z₁_base) (fun S T => (G.factor₂At S T).ownCoeff)) +
       (ReplicaDirac.doubleCapIntegral (G.zCap true) (G.β : ℂ) G.a₁ G.a₂
          (fun S T => (G.factor₁At S T).ownCoeff) (fun S T => G.F₂_base S T / G.Z₂_base) +
        (r : ℂ) ^ 2 * ReplicaDirac.doubleCapIntegral (G.zCap true) (G.β : ℂ) G.a₁ G.a₂
          (fun S T => G.F₁_base S T / G.Z₁_base) (fun S T => (G.factor₂At S T).ownCoeff))) =
      G.b2Factor₁ + (r : ℂ) ^ 2 * G.b2Factor₂ := by unfold b2Factor₁ b2Factor₂; ring
  rw [hlim_rew] at hsum
  refine hsum.congr' (Eventually.of_forall fun k => ?_)
  unfold f2Obs f2Base jointModeExpect; simp_rw [modeExpect_const_mul, modeExpect_add]; ring

/-- Identical-factor specialization: when both independent factors carry identical
collars, base data, and response coefficients, `b_{2,1} = b_{2,2}` and the joint
receiving coefficient equals `(1 + r²) b_{2,1}`. -/
theorem joint_identical_doubleCap_f2_tendsto (G : JointDoubleCapCoMovingSource)
    (ha : G.a₂ = G.a₁) (hZ : G.Z₂_base = G.Z₁_base) (hF : G.F₂_base = G.F₁_base)
    (hcoeff : ∀ S T, (G.factor₂At S T).ownCoeff = (G.factor₁At S T).ownCoeff)
    (D₁ D₂ : ℕ → ℕ) (r : ℝ)
    (hD₁ : Tendsto D₁ atTop atTop) (hD₂ : Tendsto D₂ atTop atTop)
    (hratio : Tendsto (fun k => G.S₁.receivingScale (D₁ k) / G.S₂.receivingScale (D₂ k))
      atTop (𝓝 r)) :
    Tendsto (fun k : ℕ =>
        (((G.S₁.receivingScale (D₁ k) : ℝ) : ℂ) ^ 2) *
          (jointModeExpect G.S₁.I (D₁ k) G.S₂.I (D₂ k) (G.f2Obs (D₁ k) (D₂ k)) - G.f2Base))
      atTop (𝓝 ((1 + (r : ℂ) ^ 2) * G.b2Factor₁)) := by
  have hb_eq : G.b2Factor₂ = G.b2Factor₁ := by
    unfold b2Factor₂ b2Factor₁ ReplicaDirac.doubleCapIntegral; congr 1; congr 1 <;>
    (congr 1; refine intervalIntegral.integral_congr fun u _ => intervalIntegral.integral_congr fun v _ => ?_;
     dsimp only; rw [ha, hZ, hF, hcoeff]; ring)
  have h := G.joint_doubleCap_f2_tendsto D₁ D₂ r hD₁ hD₂ hratio
  rw [hb_eq] at h; simpa [add_mul, one_mul] using h

end JointDoubleCapCoMovingSource

end SixBirdsBH.Replica.Gravitational.ReplicaCoMoving
