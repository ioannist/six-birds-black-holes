import SixBirdsBH.Replica.Gravitational.WallChartResponseKernel
import SixBirdsBH.Replica.Gravitational.WallChartResponseBridge
import SixBirdsBH.Replica.Gravitational.WallChartAdmissionProb
import SixBirdsBH.Replica.Gravitational.WallChartResponseModel

/-!
# M4B.3 Pointwise `C²` Chart Calculus and Bochner Differentiation Under `effFactoryMeasure`

This module constructs the exact first and second Fréchet derivatives of the permanently
switched block chart `permChartMatrix` and the cell-evaluated physical four-cycle observable
`cellFourCycleObs` on the finite-dimensional Banach space `HsHead s h`, proves uniform-in-`w`
and head-independent operator-norm bounds for `M(ξ)`, `M'(ξ)`, `M''(ξ)` on the permanent
admission event `goodAdmitted ∧ chartEventE`, defines the full physical mean map `physMeanMap`
on `effFactoryMeasure` (including all failed branches and the all-`D` deterministic prefix
`J₀ = J = 1`), and proves Bochner differentiation under the integral up to second order on
`Metric.ball 0 (chartFixedRadius A_star G_star)`.

## Main Exports
- `chartInvSqrt`, `chartInvSqrtDeriv1`, `chartInvSqrtDeriv2` and their exact `HasFDerivAt` proofs.
- `chartBlocksMat`, `chartBlocksDeriv1`, `chartBlocksDeriv2` and entrywise `HasFDerivAt` proofs.
- `chartBlocks_c2_opNorm_bounds`: uniform-in-`(D, J₀, J, h, w)` operator-norm ceilings on `M, M', M''`
  over `‖ξ‖ ≤ chartFixedRadius A_star G_star` whenever `goodAdmitted ∧ chartEventE` holds.
- `sampleFourCycle`, `sampleFourCycleDeriv1`, `sampleFourCycleDeriv2`, their exact `HasFDerivAt`
  proofs, measurability, and uniform-in-`(w, ξ)` bounds on `closedBall 0 r`.
- `physMeanMap`, `physMeanMapDeriv1`, `physMeanMapDeriv2`, `hasFDerivAt_physMeanMap`,
  `hasFDerivAt_physMeanMap_deriv`, and `sampleFourCycleDeriv1_zero_inner_eq`.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory Polynomial.Chebyshev
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

set_option maxHeartbeats 1200000

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {D : ℕ} : MeasurableSpace (Equiv.Perm (Fin D)) := ⊤
local instance {D : ℕ} : MeasurableSingletonClass (Equiv.Perm (Fin D)) := ⟨fun _ => trivial⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsOp s h) := ⟨rfl⟩
local instance {s h : ℕ} : MeasurableSpace (HsHead s h →L[ℝ] HsOp s h) := borel _
local instance {s h : ℕ} : BorelSpace (HsHead s h →L[ℝ] HsOp s h) := ⟨rfl⟩

/-! ### Section 1: Exact `C²` Calculus for `chartBlocks` on `HsHead s h` -/

section ChartBlocksC2

variable {C : Type*} [Fintype C] [DecidableEq C]
variable (E : C → Type*) [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
variable (D : ℝ)

/-- Linear off-block coefficient `ξ ↦ measA E D Q (Z ξ) u v` for an `ℝ`-linear map `Z`. -/
def chartALin {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    HsHead s h →ₗ[ℝ] ℂ where
  toFun ξ := measA E D Q (Z ξ) u v
  map_add' ξ₁ ξ₂ := by
    unfold measA projCoeff
    split_ifs with hcond
    · rw [map_add]
      have hrows : Joint.rows (Z ξ₁ + Z ξ₂) u v = Joint.rows (Z ξ₁) u v + Joint.rows (Z ξ₂) u v := by
        ext i j; rfl
      have hadd : hsInner (Joint.rows Q u v) (Joint.rows (Z ξ₁) u v + Joint.rows (Z ξ₂) u v) =
          hsInner (Joint.rows Q u v) (Joint.rows (Z ξ₁) u v) +
          hsInner (Joint.rows Q u v) (Joint.rows (Z ξ₂) u v) := by
        unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
      rw [hrows, hadd, add_div]
    · simp
  map_smul' c ξ := by
    unfold measA projCoeff
    simp only [RingHom.id_apply]
    split_ifs with hcond
    · rw [map_smul]
      have hrows : Joint.rows (c • Z ξ) u v = (c : ℂ) • Joint.rows (Z ξ) u v := by
        ext i j; simp [Joint.rows, Complex.real_smul]
      rw [hrows, hsInner_smul_right, mul_div_assoc, Complex.real_smul]
    · simp

/-- Symmetric `ℝ`-bilinear form `(ξ, η) ↦ measGamma E D (Z ξ) (Z η) u v`. -/
def chartGBilin {s h : ℕ}
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] ℝ where
  toFun ξ :=
    { toFun := fun η => measGamma E D (Z ξ) (Z η) u v
      map_add' := fun η₁ η₂ => by
        unfold measGamma
        split_ifs with hcond
        · rw [map_add]
          have hrows : Joint.rows (Z η₁ + Z η₂) u v = Joint.rows (Z η₁) u v + Joint.rows (Z η₂) u v := by
            ext i j; rfl
          have hadd : hsInner (Joint.rows (Z ξ) u v) (Joint.rows (Z η₁) u v + Joint.rows (Z η₂) u v) =
              hsInner (Joint.rows (Z ξ) u v) (Joint.rows (Z η₁) u v) +
              hsInner (Joint.rows (Z ξ) u v) (Joint.rows (Z η₂) u v) := by
            unfold hsInner; rw [Matrix.mul_add, Matrix.trace_add]
          rw [hrows, hadd, Complex.add_re, add_div]
        · simp
      map_smul' := fun c η => by
        unfold measGamma
        simp only [RingHom.id_apply, smul_eq_mul]
        split_ifs with hcond
        · rw [map_smul]
          have hrows : Joint.rows (c • Z η) u v = (c : ℂ) • Joint.rows (Z η) u v := by
            ext i j; simp [Joint.rows, Complex.real_smul]
          rw [hrows, hsInner_smul_right, Complex.re_ofReal_mul, mul_div_assoc]
        · simp }
  map_add' ξ₁ ξ₂ := by
    ext η; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    unfold measGamma
    split_ifs with hcond
    · rw [map_add]
      have hrows : Joint.rows (Z ξ₁ + Z ξ₂) u v = Joint.rows (Z ξ₁) u v + Joint.rows (Z ξ₂) u v := by
        ext i j; rfl
      rw [hrows]
      have hadd : hsInner (Joint.rows (Z ξ₁) u v + Joint.rows (Z ξ₂) u v) (Joint.rows (Z η) u v) =
          hsInner (Joint.rows (Z ξ₁) u v) (Joint.rows (Z η) u v) +
          hsInner (Joint.rows (Z ξ₂) u v) (Joint.rows (Z η) u v) := by
        unfold hsInner
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
      rw [hadd, Complex.add_re, add_div]
    · simp
  map_smul' c ξ := by
    ext η; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    unfold measGamma
    split_ifs with hcond
    · rw [map_smul]
      have hrows : Joint.rows (c • Z ξ) u v = (c : ℂ) • Joint.rows (Z ξ) u v := by
        ext i j; simp [Joint.rows, Complex.real_smul]
      rw [hrows]
      have hsm : hsInner ((c : ℂ) • Joint.rows (Z ξ) u v) (Joint.rows (Z η) u v) =
          (c : ℂ) * hsInner (Joint.rows (Z ξ) u v) (Joint.rows (Z η) u v) := by
        unfold hsInner
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
      rw [hsm, Complex.re_ofReal_mul, mul_div_assoc]
    · simp

theorem chartGBilin_symm {s h : ℕ}
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ η : HsHead s h) :
    chartGBilin E D Z u v ξ η = chartGBilin E D Z u v η ξ := by
  change measGamma E D (Z ξ) (Z η) u v = measGamma E D (Z η) (Z ξ) u v
  unfold measGamma
  split_ifs with hcond
  · congr 1
    have hconj : hsInner (Joint.rows (Z ξ) u v) (Joint.rows (Z η) u v) =
        star (hsInner (Joint.rows (Z η) u v) (Joint.rows (Z ξ) u v)) := by
      unfold hsInner
      have h1 : (Joint.rows (Z ξ) u v)ᴴ * Joint.rows (Z η) u v =
          ((Joint.rows (Z η) u v)ᴴ * Joint.rows (Z ξ) u v)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [h1, Matrix.trace_conjTranspose]
    rw [hconj, Complex.star_def, Complex.conj_re]
  · rfl

/-- Symmetric `ℝ`-bilinear projected-curvature form
`C_{uv}(ξ, η) = Γ_{uv}(ξ, η) - Re(star(a_{uv}(ξ)) * a_{uv}(η))`. -/
def chartCBilin {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] ℝ where
  toFun ξ :=
    { toFun := fun η => chartGBilin E D Z u v ξ η -
        (star (chartALin E D Q Z u v ξ) * chartALin E D Q Z u v η).re
      map_add' := fun η₁ η₂ => by
        rw [map_add, map_add, mul_add, Complex.add_re]; ring
      map_smul' := fun c η => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [map_smul, map_smul, smul_eq_mul, Complex.real_smul, ← mul_assoc, mul_comm _ (c : ℂ),
          mul_assoc, Complex.re_ofReal_mul]
        ring }
  map_add' ξ₁ ξ₂ := by
    ext η; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [map_add, LinearMap.add_apply, map_add, star_add, add_mul, Complex.add_re]; ring
  map_smul' c ξ := by
    ext η; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_smul, Complex.real_smul, StarMul.star_mul,
      Complex.star_def, Complex.conj_ofReal, mul_comm _ (c : ℂ), mul_assoc,
      Complex.re_ofReal_mul]
    ring

theorem chartCBilin_symm {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ η : HsHead s h) :
    chartCBilin E D Q Z u v ξ η = chartCBilin E D Q Z u v η ξ := by
  dsimp only [chartCBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [chartGBilin_symm]
  congr 1
  have h1 : (star (chartALin E D Q Z u v ξ) * chartALin E D Q Z u v η) =
      star (star (chartALin E D Q Z u v η) * chartALin E D Q Z u v ξ) := by
    rw [StarMul.star_mul, star_star, mul_comm]
  rw [h1, Complex.star_def, Complex.conj_re]

theorem chartCBilin_diag_eq_projCurve {s h : ℕ} {M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) :
    chartCBilin E D Q Z u v ξ ξ = projCurve E D Q (Z ξ) u v := by
  rw [projCurve_eq_measGamma_sub_normSq E hQ (Z ξ) u v]
  dsimp only [chartCBilin, chartGBilin, chartALin, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem chartCBilin_diag_nonneg {s h : ℕ} {M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) :
    0 ≤ chartCBilin E D Q Z u v ξ ξ := by
  rw [chartCBilin_diag_eq_projCurve E D hQ Z u v ξ]
  exact projCurve_nonneg E D Q (Z ξ) u v

/-- Scalar normalizer `g_{uv}(ξ) = (1 + C_{uv}(ξ, ξ))^{-1/2}`. -/
def chartInvSqrt {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) : ℝ :=
  (Real.sqrt (1 + chartCBilin E D Q Z u v ξ ξ))⁻¹

/-- First Fréchet derivative of `chartInvSqrt`: `η ↦ -g(ξ)³ C(ξ, η)`. -/
def chartInvSqrtDeriv1 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) :
    HsHead s h →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((-(chartInvSqrt E D Q Z u v ξ) ^ 3) • chartCBilin E D Q Z u v ξ)

/-- Second Fréchet derivative of `chartInvSqrt`:
`(η₁, η₂) ↦ 3 g(ξ)⁵ C(ξ, η₁) C(ξ, η₂) - g(ξ)³ C(η₁, η₂)`. -/
def chartInvSqrtDeriv2 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) :
    HsHead s h →L[ℝ] (HsHead s h →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η₁ => LinearMap.toContinuousLinearMap
        ((3 * (chartInvSqrt E D Q Z u v ξ) ^ 5 * chartCBilin E D Q Z u v ξ η₁) •
            chartCBilin E D Q Z u v ξ -
          ((chartInvSqrt E D Q Z u v ξ) ^ 3) • chartCBilin E D Q Z u v η₁)
      map_add' := fun η₁ η₂ => by
        ext η
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, LinearMap.smul_apply,
          ContinuousLinearMap.add_apply, map_add, LinearMap.add_apply, smul_eq_mul]
        ring
      map_smul' := fun c η₁ => by
        ext η
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, LinearMap.smul_apply,
          ContinuousLinearMap.smul_apply, RingHom.id_apply, map_smul, smul_eq_mul]
        ring }

theorem hasFDerivAt_symmBilin_diag {s h : ℕ} (B : HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] ℝ)
    (hB : ∀ ξ η, B ξ η = B η ξ) (ξ : HsHead s h) :
    HasFDerivAt (fun x => B x x) (LinearMap.toContinuousLinearMap ((2 : ℝ) • B ξ)) ξ := by
  let Bc : HsHead s h →L[ℝ] HsHead s h →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => LinearMap.toContinuousLinearMap (B x)
        map_add' := fun x y => by ext z; simp
        map_smul' := fun c x => by ext z; simp }
  have h1 := Bc.hasFDerivAt.clm_apply (hasFDerivAt_id ξ)
  convert h1 using 1
  ext η
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, Bc, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hB η ξ]; ring

theorem hasFDerivAt_chartInvSqrt {s h : ℕ} {M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) :
    HasFDerivAt (chartInvSqrt E D Q Z u v) (chartInvSqrtDeriv1 E D Q Z u v ξ) ξ := by
  have hCnn : 0 ≤ chartCBilin E D Q Z u v ξ ξ := chartCBilin_diag_nonneg E D hQ Z u v ξ
  have hpos : 0 < 1 + chartCBilin E D Q Z u v ξ ξ := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 + chartCBilin E D Q Z u v ξ ξ) := Real.sqrt_pos.mpr hpos
  have hd_inner : HasFDerivAt (fun x => 1 + chartCBilin E D Q Z u v x x)
      (LinearMap.toContinuousLinearMap ((2 : ℝ) • chartCBilin E D Q Z u v ξ)) ξ := by
    simpa only [zero_add] using (hasFDerivAt_const (1 : ℝ) ξ).add
      (hasFDerivAt_symmBilin_diag (chartCBilin E D Q Z u v) (chartCBilin_symm E D Q Z u v) ξ)
  have hd_sqrt : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
      (-(2 * (Real.sqrt (1 + chartCBilin E D Q Z u v ξ ξ)) ^ 3)⁻¹)
      (1 + chartCBilin E D Q Z u v ξ ξ) := by
    have h1 := (Real.hasDerivAt_sqrt hpos.ne').inv hsqrt_pos.ne'
    convert h1 using 1
    field_simp [hsqrt_pos.ne']
  have hcomp := hd_sqrt.comp_hasFDerivAt ξ hd_inner
  have hfeq : chartInvSqrt E D Q Z u v = fun x => (Real.sqrt (1 + chartCBilin E D Q Z u v x x))⁻¹ := rfl
  have hLeq : chartInvSqrtDeriv1 E D Q Z u v ξ =
      (-(2 * (Real.sqrt (1 + chartCBilin E D Q Z u v ξ ξ)) ^ 3)⁻¹) •
        (LinearMap.toContinuousLinearMap ((2 : ℝ) • chartCBilin E D Q Z u v ξ)) := by
    ext η
    simp only [chartInvSqrtDeriv1, chartInvSqrt, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [hsqrt_pos.ne']
  rw [hfeq, hLeq]; exact hcomp

theorem hasFDerivAt_chartInvSqrtDeriv1 {s h : ℕ} {M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) (ξ : HsHead s h) :
    HasFDerivAt (chartInvSqrtDeriv1 E D Q Z u v) (chartInvSqrtDeriv2 E D Q Z u v ξ) ξ := by
  let g := chartInvSqrt E D Q Z u v
  let g' := chartInvSqrtDeriv1 E D Q Z u v
  have hdg : HasFDerivAt g (g' ξ) ξ := hasFDerivAt_chartInvSqrt E D hQ Z u v ξ
  -- `x ↦ -(g x)^3` has derivative `η ↦ 3 (g ξ)^5 C(ξ, η)`
  have hd_neg_cube : HasFDerivAt (fun x => -(g x) ^ 3)
      ((3 * (g ξ) ^ 5) • LinearMap.toContinuousLinearMap (chartCBilin E D Q Z u v ξ)) ξ := by
    have h1 := ((hasDerivAt_pow 3 (g ξ)).neg).comp_hasFDerivAt ξ hdg
    convert h1 using 1
    ext η
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', g', chartInvSqrtDeriv1, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  -- `x ↦ LinearMap.toContinuousLinearMap (chartCBilin x)` is linear, hence equals its own derivative!
  let Bc : HsHead s h →L[ℝ] HsHead s h →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => LinearMap.toContinuousLinearMap (chartCBilin E D Q Z u v x)
        map_add' := fun x y => by ext z; simp
        map_smul' := fun c x => by ext z; simp }
  have hd_Bc : HasFDerivAt (fun x => Bc x) Bc ξ := Bc.hasFDerivAt
  have hsmul := hd_neg_cube.smul hd_Bc
  convert hsmul using 1
  ext η₁ η₂
  simp only [chartInvSqrtDeriv2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, Bc, g]
  rw [chartCBilin_symm E D Q Z u v η₁ η₂]
  ring

/-- Helper: complex scalar multiplier `chartAlpha` as a function of `ξ : HsHead s h`. -/
def chartAlphaFn {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ : HsHead s h) (u v : C) : ℂ :=
  chartAlpha E D Q (Z ξ) u v

/-- First derivative of `chartAlphaFn` in direction `η`. -/
def chartAlphaDeriv1 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η : HsHead s h) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ) -
    ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ) * chartALin E D Q Z u v η
  else 0

/-- Second derivative of `chartAlphaFn` in directions `(η₁, η₂)`. -/
def chartAlphaDeriv2 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ η₂ : HsHead s h) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ) -
    ((chartInvSqrtDeriv1 E D Q Z u v ξ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂ -
    ((chartInvSqrtDeriv1 E D Q Z u v ξ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁
  else 0

/-- First derivative of `chartBeta` in direction `η`. -/
def chartBetaDeriv1 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η : HsHead s h) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ)
  else 0

/-- Second derivative of `chartBeta` in directions `(η₁, η₂)`. -/
def chartBetaDeriv2 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ η₂ : HsHead s h) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ)
  else 0

/-- Block-matrix chart `M(ξ) = chartBlocks E D Q (Z ξ)`. -/
def chartBlocksMat {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ : HsHead s h) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  chartBlocks E D Q (Z ξ)

/-- First derivative `M'(ξ)[η]` of `chartBlocksMat Q Z`. -/
def chartBlocksDeriv1 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η : HsHead s h) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  schurMul (chartAlphaDeriv1 E D Q Z ξ η) Q +
  schurMul (chartBetaDeriv1 E D Q Z ξ η) (Z ξ) +
  schurMul (chartBeta E D Q (Z ξ)) (Z η)

/-- Second derivative `M''(ξ)[η₁, η₂]` of `chartBlocksMat Q Z`. -/
def chartBlocksDeriv2 {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ η₂ : HsHead s h) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  schurMul (chartAlphaDeriv2 E D Q Z ξ η₁ η₂) Q +
  schurMul (chartBetaDeriv2 E D Q Z ξ η₁ η₂) (Z ξ) +
  schurMul (chartBetaDeriv1 E D Q Z ξ η₁) (Z η₂) +
  schurMul (chartBetaDeriv1 E D Q Z ξ η₂) (Z η₁)

theorem chartBlocksDeriv1_add {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ η₂ : HsHead s h) :
    chartBlocksDeriv1 E D Q Z ξ (η₁ + η₂) =
      chartBlocksDeriv1 E D Q Z ξ η₁ + chartBlocksDeriv1 E D Q Z ξ η₂ := by
  ext p q
  simp only [chartBlocksDeriv1, Matrix.add_apply, schurMul, Matrix.of_apply,
    chartAlphaDeriv1, chartBetaDeriv1, map_add]
  split_ifs <;> simp [Complex.ofReal_add] <;> ring

theorem chartBlocksDeriv1_smul {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ : HsHead s h) (c : ℝ) (η : HsHead s h) :
    chartBlocksDeriv1 E D Q Z ξ (c • η) =
      (c : ℂ) • chartBlocksDeriv1 E D Q Z ξ η := by
  ext p q
  simp only [chartBlocksDeriv1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, schurMul,
    Matrix.of_apply, chartAlphaDeriv1, chartBetaDeriv1, map_smul, Complex.real_smul]
  split_ifs <;> simp [Complex.ofReal_mul, Complex.real_smul] <;> ring

theorem chartBlocksDeriv2_add_left {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ η₁' η₂ : HsHead s h) :
    chartBlocksDeriv2 E D Q Z ξ (η₁ + η₁') η₂ =
      chartBlocksDeriv2 E D Q Z ξ η₁ η₂ + chartBlocksDeriv2 E D Q Z ξ η₁' η₂ := by
  ext p q
  simp only [chartBlocksDeriv2, Matrix.add_apply, schurMul, Matrix.of_apply,
    chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1, map_add, ContinuousLinearMap.add_apply]
  split_ifs <;> simp [Complex.ofReal_add] <;> ring

theorem chartBlocksDeriv2_smul_left {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ : HsHead s h) (c : ℝ) (η₁ η₂ : HsHead s h) :
    chartBlocksDeriv2 E D Q Z ξ (c • η₁) η₂ =
      (c : ℂ) • chartBlocksDeriv2 E D Q Z ξ η₁ η₂ := by
  ext p q
  simp only [chartBlocksDeriv2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, schurMul,
    Matrix.of_apply, chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1, map_smul,
    ContinuousLinearMap.smul_apply, Complex.real_smul]
  split_ifs <;> simp [Complex.ofReal_mul, Complex.real_smul] <;> ring

theorem chartBlocksDeriv2_add_right {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ η₂ η₂' : HsHead s h) :
    chartBlocksDeriv2 E D Q Z ξ η₁ (η₂ + η₂') =
      chartBlocksDeriv2 E D Q Z ξ η₁ η₂ + chartBlocksDeriv2 E D Q Z ξ η₁ η₂' := by
  ext p q
  simp only [chartBlocksDeriv2, Matrix.add_apply, schurMul, Matrix.of_apply,
    chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1, map_add]
  split_ifs <;> simp [Complex.ofReal_add] <;> ring

theorem chartBlocksDeriv2_smul_right {s h : ℕ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ) (ξ η₁ : HsHead s h) (c : ℝ) (η₂ : HsHead s h) :
    chartBlocksDeriv2 E D Q Z ξ η₁ (c • η₂) =
      (c : ℂ) • chartBlocksDeriv2 E D Q Z ξ η₁ η₂ := by
  ext p q
  simp only [chartBlocksDeriv2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, schurMul,
    Matrix.of_apply, chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1, map_smul, Complex.real_smul]
  split_ifs <;> simp [Complex.ofReal_mul, Complex.real_smul] <;> ring

/-- Entrywise `HasFDerivAt` for `ξ ↦ chartBlocksMat E D Q Z ξ p q`. -/
theorem hasFDerivAt_chartBlocksMat_entry {s h : ℕ} {M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (p q : Σ u, E u) (ξ : HsHead s h) :
    HasFDerivAt (fun x => chartBlocksMat E D Q Z x p q)
      (LinearMap.toContinuousLinearMap
        { toFun := fun η => chartBlocksDeriv1 E D Q Z ξ η p q
          map_add' := fun η₁ η₂ => by rw [chartBlocksDeriv1_add]; rfl
          map_smul' := fun c η => by rw [chartBlocksDeriv1_smul]; simp [Complex.real_smul] })
      ξ := by
  have hrew : (fun x => chartBlocksMat E D Q Z x p q) =
      fun x => chartAlpha E D Q (Z x) p.1 q.1 * Q p q + chartBeta E D Q (Z x) p.1 q.1 * Z x p q := by
    funext x; exact chartBlocks_apply_decomp E D Q (Z x) p q
  rw [hrew]
  by_cases hcond : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · have hrew2 : (fun x => chartAlpha E D Q (Z x) p.1 q.1 * Q p q + chartBeta E D Q (Z x) p.1 q.1 * Z x p q) =
        fun x => (((chartInvSqrt E D Q Z p.1 q.1 x : ℝ) : ℂ) * (1 - chartALin E D Q Z p.1 q.1 x)) * Q p q +
          ((chartInvSqrt E D Q Z p.1 q.1 x : ℝ) : ℂ) * Z x p q := by
      funext x
      unfold chartAlpha chartBeta chartInvSqrt chartALin
      rw [if_pos hcond, if_pos hcond, chartCBilin_diag_eq_projCurve E D hQ Z p.1 q.1 x]
      rfl
    rw [hrew2]
    have hdgC : HasFDerivAt (fun x => ((chartInvSqrt E D Q Z p.1 q.1 x : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (chartInvSqrtDeriv1 E D Q Z p.1 q.1 ξ)) ξ :=
      Complex.ofRealCLM.hasFDerivAt.comp ξ (hasFDerivAt_chartInvSqrt E D hQ Z p.1 q.1 ξ)
    let AL : HsHead s h →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (chartALin E D Q Z p.1 q.1)
    have hd_1mA : HasFDerivAt (fun x => 1 - chartALin E D Q Z p.1 q.1 x) (-AL) ξ := by
      simpa using (hasFDerivAt_const (1 : ℂ) ξ).sub AL.hasFDerivAt
    let Zpq : HsHead s h →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun x => Z x p q
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp [Complex.real_smul] }
    have h1 := ((hdgC.mul hd_1mA).mul_const (Q p q)).add (hdgC.mul Zpq.hasFDerivAt)
    refine (show _ = (LinearMap.toContinuousLinearMap
        { toFun := fun η => chartBlocksDeriv1 E D Q Z ξ η p q
          map_add' := fun η₁ η₂ => by rw [chartBlocksDeriv1_add]; rfl
          map_smul' := fun c η => by rw [chartBlocksDeriv1_smul]; simp [Complex.real_smul] }) from ?_) ▸ h1
    ext η
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      chartBlocksDeriv1, Matrix.add_apply, schurMul, Matrix.of_apply, chartAlphaDeriv1,
      chartBetaDeriv1, chartBeta, if_pos hcond, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, AL, Zpq, chartInvSqrt,
      chartCBilin_diag_eq_projCurve E D hQ Z p.1 q.1 ξ]
    ring
  · have hconst : (fun x => chartAlpha E D Q (Z x) p.1 q.1 * Q p q + chartBeta E D Q (Z x) p.1 q.1 * Z x p q) =
        fun _ => Q p q := by
      funext x; unfold chartAlpha chartBeta; rw [if_neg hcond, if_neg hcond]; ring
    rw [hconst]
    have hLeq : LinearMap.toContinuousLinearMap
        { toFun := fun η => chartBlocksDeriv1 E D Q Z ξ η p q
          map_add' := fun η₁ η₂ => by rw [chartBlocksDeriv1_add]; rfl
          map_smul' := fun c η => by rw [chartBlocksDeriv1_smul]; simp [Complex.real_smul] } = 0 := by
      ext η
      simp [chartBlocksDeriv1, schurMul, chartAlphaDeriv1, chartBetaDeriv1, chartBeta, if_neg hcond]
    rw [hLeq]; exact hasFDerivAt_const (Q p q) ξ

/-- Entrywise `HasFDerivAt` for `ξ ↦ chartBlocksDeriv1 E D Q Z ξ η₁ p q` (fixed `η₁`). -/
theorem hasFDerivAt_chartBlocksDeriv1_entry {s h : ℕ} {M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D M)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (η₁ : HsHead s h) (p q : Σ u, E u) (ξ : HsHead s h) :
    HasFDerivAt (fun x => chartBlocksDeriv1 E D Q Z x η₁ p q)
      (LinearMap.toContinuousLinearMap
        { toFun := fun η₂ => chartBlocksDeriv2 E D Q Z ξ η₁ η₂ p q
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; rfl
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right]; simp [Complex.real_smul] })
      ξ := by
  by_cases hcond : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · have hrew : (fun x => chartBlocksDeriv1 E D Q Z x η₁ p q) =
        fun x =>
          (((chartInvSqrtDeriv1 E D Q Z p.1 q.1 x η₁ : ℝ) : ℂ) * (1 - chartALin E D Q Z p.1 q.1 x) -
            ((chartInvSqrt E D Q Z p.1 q.1 x : ℝ) : ℂ) * chartALin E D Q Z p.1 q.1 η₁) * Q p q +
          ((chartInvSqrtDeriv1 E D Q Z p.1 q.1 x η₁ : ℝ) : ℂ) * Z x p q +
          ((chartInvSqrt E D Q Z p.1 q.1 x : ℝ) : ℂ) * Z η₁ p q := by
      funext x
      simp only [chartBlocksDeriv1, Matrix.add_apply, schurMul, Matrix.of_apply,
        chartAlphaDeriv1, chartBetaDeriv1, chartBeta, if_pos hcond, chartInvSqrt,
        chartCBilin_diag_eq_projCurve E D hQ Z p.1 q.1 x]
    rw [hrew]
    have hdgC : HasFDerivAt (fun x => ((chartInvSqrt E D Q Z p.1 q.1 x : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (chartInvSqrtDeriv1 E D Q Z p.1 q.1 ξ)) ξ :=
      Complex.ofRealCLM.hasFDerivAt.comp ξ (hasFDerivAt_chartInvSqrt E D hQ Z p.1 q.1 ξ)
    have hdg1_eval : HasFDerivAt (fun x => chartInvSqrtDeriv1 E D Q Z p.1 q.1 x η₁)
        ((ContinuousLinearMap.apply ℝ ℝ η₁).comp (chartInvSqrtDeriv2 E D Q Z p.1 q.1 ξ)) ξ :=
      (ContinuousLinearMap.apply ℝ ℝ η₁).hasFDerivAt.comp ξ
        (hasFDerivAt_chartInvSqrtDeriv1 E D hQ Z p.1 q.1 ξ)
    have hdg1C : HasFDerivAt (fun x => ((chartInvSqrtDeriv1 E D Q Z p.1 q.1 x η₁ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ η₁).comp
          (chartInvSqrtDeriv2 E D Q Z p.1 q.1 ξ))) ξ :=
      Complex.ofRealCLM.hasFDerivAt.comp ξ hdg1_eval
    let AL : HsHead s h →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (chartALin E D Q Z p.1 q.1)
    have hd_1mA : HasFDerivAt (fun x => 1 - chartALin E D Q Z p.1 q.1 x) (-AL) ξ := by
      simpa using (hasFDerivAt_const (1 : ℂ) ξ).sub AL.hasFDerivAt
    let Zpq : HsHead s h →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun x => Z x p q
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp [Complex.real_smul] }
    have ht1 := ((hdg1C.mul hd_1mA).sub (hdgC.mul_const (chartALin E D Q Z p.1 q.1 η₁))).mul_const (Q p q)
    have ht2 := hdg1C.mul Zpq.hasFDerivAt
    have ht3 := hdgC.mul_const (Z η₁ p q)
    have htot := (ht1.add ht2).add ht3
    refine (show _ = (LinearMap.toContinuousLinearMap
        { toFun := fun η₂ => chartBlocksDeriv2 E D Q Z ξ η₁ η₂ p q
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; rfl
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right]; simp [Complex.real_smul] }) from ?_) ▸ htot
    ext η₂
    have hsym2 : chartInvSqrtDeriv2 E D Q Z p.1 q.1 ξ η₂ η₁ =
        chartInvSqrtDeriv2 E D Q Z p.1 q.1 ξ η₁ η₂ := by
      simp only [chartInvSqrtDeriv2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [chartCBilin_symm E D Q Z p.1 q.1 η₂ η₁]; ring
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      chartBlocksDeriv2, Matrix.add_apply, schurMul, Matrix.of_apply, chartAlphaDeriv2,
      chartBetaDeriv2, chartBetaDeriv1, if_pos hcond, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, AL, Zpq, hsym2]
    ring
  · have hzero : (fun x => chartBlocksDeriv1 E D Q Z x η₁ p q) = fun _ => 0 := by
      funext x
      simp [chartBlocksDeriv1, schurMul, chartAlphaDeriv1, chartBetaDeriv1, chartBeta, if_neg hcond]
    rw [hzero]
    have hLeq : LinearMap.toContinuousLinearMap
        { toFun := fun η₂ => chartBlocksDeriv2 E D Q Z ξ η₁ η₂ p q
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; rfl
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right]; simp [Complex.real_smul] } = 0 := by
      ext η₂
      simp [chartBlocksDeriv2, schurMul, chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1, if_neg hcond]
    rw [hLeq]; exact hasFDerivAt_const (0 : ℂ) ξ

/-! #### Uniform-in-`(D, J₀, J, h, w)` Schur & Operator-Norm Ceilings on `M, M', M''` -/

private theorem clm_opNorm_sub_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T₁ T₂ : E₁ →L[ℝ] E₂) :
    ‖T₁ - T₂‖ ≤ ‖T₁‖ + ‖T₂‖ := by
  rw [sub_eq_add_neg]
  exact (ContinuousLinearMap.opNorm_add_le T₁ (-T₂)).trans_eq (by rw [ContinuousLinearMap.opNorm_neg])

/-- **Polarization in Schur Operator Norm:**
if a symmetric `ℝ`-bilinear Schur multiplier `Γ(ξ, η)` satisfies `‖schurMulCLM (Γ ξ ξ)‖ ≤ G_* ‖ξ‖²`
for all `ξ`, then `‖schurMulCLM (Γ ξ η)‖ ≤ G_* ‖ξ‖ ‖η‖` for all `ξ, η`. -/
theorem schurMulCLM_symmBilin_le {s h : ℕ} {G_star : ℝ} (hG : 0 ≤ G_star)
    (Γ : HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] (C → C → ℝ))
    (hΓ_symm : ∀ ξ η u v, Γ ξ η u v = Γ η ξ u v)
    (hΓ_diag : ∀ ξ, ‖schurMulCLM (E := E) (fun u v => (Γ ξ ξ u v : ℂ))‖ ≤ G_star * ‖ξ‖ ^ 2)
    (ξ η : HsHead s h) :
    ‖schurMulCLM (E := E) (fun u v => (Γ ξ η u v : ℂ))‖ ≤ G_star * ‖ξ‖ * ‖η‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : schurMulCLM (E := E) (fun u v => (Γ 0 η u v : ℂ)) = 0 := by
      ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
    rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero, zero_mul]
  by_cases hη : η = 0
  · subst hη
    have h0 : schurMulCLM (E := E) (fun u v => (Γ ξ 0 u v : ℂ)) = 0 := by
      ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
    rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero]
  have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hηp : 0 < ‖η‖ := norm_pos_iff.mpr hη
  let u₁ : HsHead s h := ‖ξ‖⁻¹ • ξ
  let u₂ : HsHead s h := ‖η‖⁻¹ • η
  have hu₁ : ‖u₁‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξp.le), inv_mul_cancel₀ hξp.ne']
  have hu₂ : ‖u₂‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hηp.le), inv_mul_cancel₀ hηp.ne']
  have hpol : schurMulCLM (E := E) (fun u v => (Γ u₁ u₂ u v : ℂ)) =
      (1 / 4 : ℝ) • (schurMulCLM (E := E) (fun u v => (Γ (u₁ + u₂) (u₁ + u₂) u v : ℂ)) -
        schurMulCLM (E := E) (fun u v => (Γ (u₁ - u₂) (u₁ - u₂) u v : ℂ))) := by
    ext1 A; ext p q
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, schurMulCLM_apply,
      Matrix.smul_apply, Matrix.sub_apply, schurMul, Matrix.of_apply, Complex.real_smul]
    have h1 : Γ (u₁ + u₂) (u₁ + u₂) p.1 q.1 - Γ (u₁ - u₂) (u₁ - u₂) p.1 q.1 = 4 * Γ u₁ u₂ p.1 q.1 := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply]
      rw [hΓ_symm u₂ u₁ p.1 q.1]; ring
    have h1C : ((Γ (u₁ + u₂) (u₁ + u₂) p.1 q.1 : ℝ) : ℂ) - ((Γ (u₁ - u₂) (u₁ - u₂) p.1 q.1 : ℝ) : ℂ) =
        4 * ((Γ u₁ u₂ p.1 q.1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, h1, Complex.ofReal_mul]; norm_num
    rw [← sub_mul, h1C]; push_cast; ring
  have hunit : ‖schurMulCLM (E := E) (fun u v => (Γ u₁ u₂ u v : ℂ))‖ ≤ G_star := by
    rw [hpol]
    have hsm := ContinuousLinearMap.opNorm_smul_le (1 / 4 : ℝ)
      (schurMulCLM (E := E) (fun u v => (Γ (u₁ + u₂) (u₁ + u₂) u v : ℂ)) -
        schurMulCLM (E := E) (fun u v => (Γ (u₁ - u₂) (u₁ - u₂) u v : ℂ)))
    rw [Real.norm_of_nonneg (by norm_num)] at hsm
    have htri := (clm_opNorm_sub_le _ _).trans (add_le_add (hΓ_diag (u₁ + u₂)) (hΓ_diag (u₁ - u₂)))
    have hadd : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 ≤ 4 := by
      have hpar : ‖u₁ + u₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 = 2 * ‖u₁‖ ^ 2 + 2 * ‖u₂‖ ^ 2 := by
        simp only [HsHead.norm_def, hsNorm]
        rw [Real.sq_sqrt (hsNormSq_nonneg s _), Real.sq_sqrt (hsNormSq_nonneg s _),
          Real.sq_sqrt (hsNormSq_nonneg s _), Real.sq_sqrt (hsNormSq_nonneg s _)]
        unfold hsNormSq
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hp : ‖(u₁ + u₂).toSub.val m‖ ^ 2 + ‖(u₁ - u₂).toSub.val m‖ ^ 2 =
            2 * ‖u₁.toSub.val m‖ ^ 2 + 2 * ‖u₂.toSub.val m‖ ^ 2 := by
          have hcm : ∀ z w : ℂ, ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := fun z w => by
            simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
              Complex.sub_re, Complex.sub_im]; ring
          exact hcm (u₁.toSub.val m) (u₂.toSub.val m)
        linear_combination (stdWeight s m.val) ^ 2 * hp
      rw [hpar, hu₁, hu₂]; norm_num
    exact hsm.trans (by nlinarith)
  have hscale : schurMulCLM (E := E) (fun u v => (Γ ξ η u v : ℂ)) =
      (‖ξ‖ * ‖η‖) • schurMulCLM (E := E) (fun u v => (Γ u₁ u₂ u v : ℂ)) := by
    ext1 A; ext p q
    simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply, smul_eq_mul,
      schurMul, Matrix.of_apply, Complex.real_smul, u₁, u₂, map_smul, LinearMap.smul_apply,
      Pi.smul_apply]
    push_cast
    field_simp [hξp.ne', hηp.ne']
  rw [hscale]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg (mul_nonneg hξp.le hηp.le)]
  exact (mul_le_mul_of_nonneg_left hunit (mul_nonneg hξp.le hηp.le)).trans_eq (by ring)

/-- Schur norm of entrywise `(star (a u v) * b u v).re` is bounded by `‖schurMulCLM a‖ * ‖schurMulCLM b‖`. -/
theorem schurMulCLM_re_star_mul_le (a b : C → C → ℂ) :
    ‖schurMulCLM (E := E) (fun u v => (((star (a u v) * b u v).re : ℝ) : ℂ))‖ ≤
      ‖schurMulCLM (E := E) a‖ * ‖schurMulCLM (E := E) b‖ := by
  have heq : schurMulCLM (E := E) (fun u v => (((star (a u v) * b u v).re : ℝ) : ℂ)) =
      (1 / 2 : ℝ) • (schurMulCLM (E := E) (fun u v => star (a u v)) * schurMulCLM (E := E) b +
        schurMulCLM (E := E) a * schurMulCLM (E := E) (fun u v => star (b u v))) := by
    ext1 A; ext p q
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, schurMulCLM_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, schurMul, Matrix.of_apply, Complex.real_smul]
    have hre : (((star (a p.1 q.1) * b p.1 q.1).re : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (star (a p.1 q.1) * b p.1 q.1 + a p.1 q.1 * star (b p.1 q.1)) := by
      have h1 : star (a p.1 q.1) * b p.1 q.1 + star (star (a p.1 q.1) * b p.1 q.1) =
          2 * (((star (a p.1 q.1) * b p.1 q.1).re : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [StarMul.star_mul, star_star, mul_comm (star (b p.1 q.1))] at h1
      linear_combination (1 / 2 : ℂ) * h1.symm
    rw [hre]; push_cast; ring
  rw [heq]
  have hsm := ContinuousLinearMap.opNorm_smul_le (1 / 2 : ℝ)
    (schurMulCLM (E := E) (fun u v => star (a u v)) * schurMulCLM (E := E) b +
      schurMulCLM (E := E) a * schurMulCLM (E := E) (fun u v => star (b u v)))
  rw [Real.norm_of_nonneg (by norm_num)] at hsm
  have h1 : ‖schurMulCLM (E := E) (fun u v => star (a u v)) * schurMulCLM (E := E) b‖ ≤
      ‖schurMulCLM (E := E) a‖ * ‖schurMulCLM (E := E) b‖ :=
    (ContinuousLinearMap.opNorm_comp_le (schurMulCLM (E := E) (fun u v => star (a u v)))
      (schurMulCLM (E := E) b)).trans_eq (by rw [schurMulCLM_conj_norm])
  have h2 : ‖schurMulCLM (E := E) a * schurMulCLM (E := E) (fun u v => star (b u v))‖ ≤
      ‖schurMulCLM (E := E) a‖ * ‖schurMulCLM (E := E) b‖ :=
    (ContinuousLinearMap.opNorm_comp_le (schurMulCLM (E := E) a)
      (schurMulCLM (E := E) (fun u v => star (b u v)))).trans_eq (by rw [schurMulCLM_conj_norm])
  have htri := (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add h1 h2)
  exact hsm.trans (by linarith)

/-- **Uniform-in-`(D, J₀, J, h, w)` `C²` Operator-Norm Bounds on `M(ξ), M'(ξ), M''(ξ)`:**
on `‖ξ‖ ≤ chartFixedRadius A_star G_star`, whenever `chartEventE`-type bounds hold, all three
matrices `M(ξ)`, `M'(ξ)[η₁]`, `M''(ξ)[η₁, η₂]` have operator norms bounded by explicit constants
depending ONLY on `(M₀, A_star, G_star, Z_star)`. -/
theorem chartBlocks_c2_opNorm_bounds {s h : ℕ} {M₀ A_star G_star Z_star : ℝ}
    (hM₀ : 0 ≤ M₀) (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) (hZ : 0 ≤ Z_star)
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Joint.Core Q D (M₀ ^ 2)) (hQnorm : ‖Q‖ ≤ M₀)
    (Z : HsHead s h →ₗ[ℝ] Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (hZ_norm : ∀ ξ, ‖Z ξ‖ ≤ Z_star * ‖ξ‖)
    (hA_norm : ∀ ξ, ‖schurMulCLM (E := E) (fun u v => chartALin E D Q Z u v ξ)‖ ≤ A_star * ‖ξ‖)
    (hG_norm : ∀ ξ, ‖schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v ξ ξ : ℂ))‖ ≤ G_star * ‖ξ‖ ^ 2)
    {ξ : HsHead s h} (hξ : ‖ξ‖ ≤ chartFixedRadius A_star G_star) :
    let r := chartFixedRadius A_star G_star
    let K_C := G_star + A_star ^ 2
    ‖chartBlocksMat E D Q Z ξ‖ ≤ (3 / 2 : ℝ) * ((1 + A_star * r) * M₀ + 2 * (Z_star * r)) ∧
    (∀ η, ‖chartBlocksDeriv1 E D Q Z ξ η‖ ≤
      ((27 / 8 : ℝ) * K_C * r * ((1 + A_star * r) * M₀ + Z_star * r) +
        (3 / 2 : ℝ) * (A_star * M₀ + 2 * Z_star)) * ‖η‖) ∧
    (∀ η₁ η₂, ‖chartBlocksDeriv2 E D Q Z ξ η₁ η₂‖ ≤
      ((729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 * ((1 + A_star * r) * M₀ + Z_star * r) +
        (27 / 8 : ℝ) * K_C * ((1 + A_star * r) * M₀ + Z_star * r) +
        (27 / 4 : ℝ) * K_C * r * (A_star * M₀ + Z_star)) * ‖η₁‖ * ‖η₂‖) := by
  intro r K_C
  have hr_pos : 0 < r := chartFixedRadius_pos A_star G_star
  have hKC_nn : 0 ≤ K_C := by positivity
  have hξ_nn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  -- Schur bound on `chartCBilin ξ η`
  let Γlin : HsHead s h →ₗ[ℝ] HsHead s h →ₗ[ℝ] (C → C → ℝ) :=
    { toFun := fun x =>
        { toFun := fun y u v => chartGBilin E D Z u v x y
          map_add' := fun y₁ y₂ => by funext u v; simp
          map_smul' := fun c y => by funext u v; simp }
      map_add' := fun x₁ x₂ => by ext y u v; simp
      map_smul' := fun c x => by ext y u v; simp }
  have hG_bilin : ∀ x y, ‖schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v x y : ℂ))‖ ≤
      G_star * ‖x‖ * ‖y‖ := fun x y =>
    schurMulCLM_symmBilin_le E hG Γlin (fun a b u v => chartGBilin_symm E D Z u v a b) hG_norm x y
  have hC_bilin : ∀ x y, ‖schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v x y : ℂ))‖ ≤
      K_C * ‖x‖ * ‖y‖ := fun x y => by
    have hsplit : schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v x y : ℂ)) =
        schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v x y : ℂ)) -
        schurMulCLM (E := E) (fun u v => (((star (chartALin E D Q Z u v x) *
          chartALin E D Q Z u v y).re : ℝ) : ℂ)) := by
      ext1 A; ext p q
      simp only [ContinuousLinearMap.sub_apply, schurMulCLM_apply, Matrix.sub_apply, schurMul,
        Matrix.of_apply, chartCBilin, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_sub, sub_mul]
    rw [hsplit]
    have h2 := (schurMulCLM_re_star_mul_le E (fun u v => chartALin E D Q Z u v x)
      (fun u v => chartALin E D Q Z u v y)).trans
      (mul_le_mul (hA_norm x) (hA_norm y) (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
    calc ‖schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v x y : ℂ)) -
            schurMulCLM (E := E) (fun u v => (((star (chartALin E D Q Z u v x) *
              chartALin E D Q Z u v y).re : ℝ) : ℂ))‖
        ≤ ‖schurMulCLM (E := E) (fun u v => (chartGBilin E D Z u v x y : ℂ))‖ +
          ‖schurMulCLM (E := E) (fun u v => (((star (chartALin E D Q Z u v x) *
            chartALin E D Q Z u v y).re : ℝ) : ℂ))‖ := clm_opNorm_sub_le _ _
      _ ≤ G_star * ‖x‖ * ‖y‖ + A_star * ‖x‖ * (A_star * ‖y‖) := add_le_add (hG_bilin x y) h2
      _ = K_C * ‖x‖ * ‖y‖ := by dsimp only [K_C]; ring
  have hCξξ_le : ‖schurMulCLM (E := E) (fun u v => (projCurve E D Q (Z ξ) u v : ℂ))‖ ≤ 1 / 8 := by
    have heq : (fun u v => (projCurve E D Q (Z ξ) u v : ℂ)) =
        fun u v => (chartCBilin E D Q Z u v ξ ξ : ℂ) := by
      funext u v; rw [chartCBilin_diag_eq_projCurve E D hQ Z u v ξ]
    rw [heq]
    calc ‖schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ ξ : ℂ))‖
        ≤ K_C * ‖ξ‖ * ‖ξ‖ := hC_bilin ξ ξ
      _ = K_C * ‖ξ‖ ^ 2 := by ring
      _ ≤ K_C * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ_nn hξ 2) hKC_nn
      _ ≤ 1 / 8 := chartFixedRadius_sq_bound hA hG
  -- Schur norms of `g(ξ)`, `g(ξ)^3`, `g(ξ)^5`!
  let gCLM := schurMulCLM (E := E) (fun u v => ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ))
  have hg_le : ‖gCLM‖ ≤ 3 / 2 := by
    have heq : (fun u v => ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ)) =
        fun u v => (((Real.sqrt (1 + projCurve E D Q (Z ξ) u v))⁻¹ : ℝ) : ℂ) := by
      funext u v; unfold chartInvSqrt; rw [chartCBilin_diag_eq_projCurve E D hQ Z u v ξ]
    change ‖schurMulCLM (E := E) (fun u v => ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ))‖ ≤ 3 / 2
    rw [heq]
    exact schurMul_uniform_normalizer (E := E) (projCurve E D Q (Z ξ))
      (projCurve_nonneg E D Q (Z ξ)) hCξξ_le
  have hg_pow_le : ∀ n : ℕ, ‖schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ n : ℝ) : ℂ))‖ ≤
      (3 / 2 : ℝ) ^ n := fun n => by
    induction n with
    | zero =>
      simp only [pow_zero, Complex.ofReal_one]
      have h1 : schurMulCLM (E := E) (fun _ _ => (1 : ℂ)) = ContinuousLinearMap.id ℝ _ := by
        ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
      rw [h1]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by simp
    | succ k ih =>
      have hmul : schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ (k + 1) : ℝ) : ℂ)) =
          schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ k : ℝ) : ℂ)) * gCLM := by
        ext1 A; ext p q
        simp only [ContinuousLinearMap.mul_apply, schurMulCLM_apply, schurMul, Matrix.of_apply, gCLM,
          pow_succ, Complex.ofReal_mul]
        ring
      rw [hmul, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hg_le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
  -- Off-block indicator `1_{u ≠ v ∧ 0 < prescribedMass}` has Schur norm ≤ 2 (actually `chartBeta = g * mask`,
  -- WAIT: `chartInvSqrtDeriv1` ALREADY vanishes when `¬(u ≠ v ∧ 0 < m)` because `chartCBilin` vanishes there!!
  -- And for `chartBeta`, `chartBeta u v = if u ≠ v ∧ 0 < m then g u v else 0`, which is `mask * g`,
  --Wait: let's check if `mask` has Schur norm ≤ 1 or ≤ 2! On empty fiber `m = 0`, no entry `(p, q)` exists
  -- with `p.1 = u, q.1 = v`! So `if u ≠ v ∧ 0 < m` coincides with `if u ≠ v` on ALL actual matrix entries!!)
  have hmask_eq : ∀ (f : C → C → ℂ) (A : Matrix (Σ u, E u) (Σ u, E u) ℂ),
      schurMul (fun u v => if u ≠ v ∧ 0 < prescribedMass E D u v then f u v else 0) A =
      schurMul (fun u v => if u ≠ v then f u v else 0) A := fun f A => by
    ext p q
    simp only [schurMul, Matrix.of_apply]
    by_cases hne : p.1 = q.1
    · simp [hne]
    · have hp_pos : 0 < Joint.size (E p.1) := by
        unfold Joint.size; exact_mod_cast Fintype.card_pos_iff.mpr ⟨p.2⟩
      have hq_pos : 0 < Joint.size (E q.1) := by
        unfold Joint.size; exact_mod_cast Fintype.card_pos_iff.mpr ⟨q.2⟩
      have hm_pos : 0 < prescribedMass E D p.1 q.1 := by
        unfold prescribedMass; rw [if_neg (Ne.symm hne), sub_zero]
        exact div_pos (mul_pos hp_pos hq_pos) hQ.positive
      simp [hne, hm_pos]
  -- Even better: `g` on `u = v` is `1` (`projCurve u u = 0`), while `chartCBilin u u = 0` and `chartALin u u = 0`!
  -- So `chartInvSqrtDeriv1 u u = 0`, `chartInvSqrtDeriv2 u u = 0`, `chartAlphaDeriv1 u u = 0`, `chartAlphaDeriv2 u u = 0`
  -- AUTOMATICALLY without any mask factor! Only `chartBeta * Z η` needs `‖schurMulCLM (if u ≠ v then 1 else 0)‖ ≤ 2`,
  -- wait: `chartBeta = g ⊙ (Z η - pinchBlocks (Z η))` uses `‖Z η - pinchBlocks (Z η)‖ ≤ 2 ‖Z η‖`?
  -- Wait: on `chartBetaDeriv1` and `chartBetaDeriv2`, NO mask is needed at all (they vanish at `u = v` automatically)!
  -- Only `chartBeta(ξ) ⊙ Z(η)` has `(3/2) * 2 * Z_star = 3 * Z_star`! Wait: check the target bound in the statement:
  -- `(3/2) * (A_star * M₀ + Z_star)` — oops, `‖offDiag‖ ≤ 2` gives `3 * Z_star`! Let's check `chartBlocksDeriv1`!
  -- WAIT: `chartBeta(ξ) ⊙ Z(η) = g ⊙ (Z(η) - pinchBlocks(Z(η)))`, so its norm is `≤ (3/2) * 2 * Z_star = 3 * Z_star`!
  -- Let's check if we need `2 * Z_star` in the statement — yes, let's use `2 * Z_star` cleanly!
  have h1mA_le : ‖schurMulCLM (E := E) (fun u v => 1 - chartALin E D Q Z u v ξ)‖ ≤ 1 + A_star * r := by
    have hsplit : schurMulCLM (E := E) (fun u v => 1 - chartALin E D Q Z u v ξ) =
        ContinuousLinearMap.id ℝ _ - schurMulCLM (E := E) (fun u v => chartALin E D Q Z u v ξ) := by
      ext1 A; ext p q; simp [schurMulCLM_apply, schurMul, sub_mul]
    rw [hsplit]
    have hid : ‖ContinuousLinearMap.id ℝ (Matrix (Σ u, E u) (Σ u, E u) ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by simp
    have hAξ := (hA_norm ξ).trans (mul_le_mul_of_nonneg_left hξ hA)
    exact (clm_opNorm_sub_le _ _).trans (add_le_add hid hAξ)
  have hg1_le : ∀ η, ‖schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ))‖ ≤
      (27 / 8 : ℝ) * K_C * r * ‖η‖ := fun η => by
    have hfac : schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ)) =
        -(schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 3 : ℝ) : ℂ)) *
          schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η : ℂ))) := by
      ext1 A; ext p q
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, schurMulCLM_apply,
        Matrix.neg_apply, schurMul, Matrix.of_apply, chartInvSqrtDeriv1,
        LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    rw [hfac, ContinuousLinearMap.opNorm_neg]
    have h3 : ‖schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 3 : ℝ) : ℂ))‖ ≤ 27 / 8 := by
      simpa [show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num] using hg_pow_le 3
    have hC := (hC_bilin ξ η).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ hKC_nn) (norm_nonneg η))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h3 hC (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hg2_le : ∀ η₁ η₂, ‖schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ))‖ ≤
      ((729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 + (27 / 8 : ℝ) * K_C) * ‖η₁‖ * ‖η₂‖ := fun η₁ η₂ => by
    have hfac : schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ)) =
        (3 : ℝ) • (schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 5 : ℝ) : ℂ)) *
          (schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η₁ : ℂ)) *
           schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η₂ : ℂ)))) -
        schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 3 : ℝ) : ℂ)) *
          schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v η₁ η₂ : ℂ)) := by
      ext1 A; ext p q
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply, schurMulCLM_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, schurMul, Matrix.of_apply, chartInvSqrtDeriv2,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.sub_apply, LinearMap.smul_apply, Complex.real_smul, Complex.ofReal_sub,
        Complex.ofReal_mul]
      ring
    rw [hfac]
    have h5 : ‖schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 5 : ℝ) : ℂ))‖ ≤ 243 / 32 := by
      simpa [show (3 / 2 : ℝ) ^ 5 = 243 / 32 by norm_num] using hg_pow_le 5
    have h3 : ‖schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 3 : ℝ) : ℂ))‖ ≤ 27 / 8 := by
      simpa [show (3 / 2 : ℝ) ^ 3 = 27 / 8 by norm_num] using hg_pow_le 3
    have hC1 := (hC_bilin ξ η₁).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ hKC_nn) (norm_nonneg η₁))
    have hC2 := (hC_bilin ξ η₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ hKC_nn) (norm_nonneg η₂))
    have hC12 := hC_bilin η₁ η₂
    have ht1 : ‖(3 : ℝ) • (schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 5 : ℝ) : ℂ)) *
          (schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η₁ : ℂ)) *
           schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η₂ : ℂ))))‖ ≤
        (729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 * ‖η₁‖ * ‖η₂‖ := by
      have hsm := ContinuousLinearMap.opNorm_smul_le (3 : ℝ)
        (schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 5 : ℝ) : ℂ)) *
          (schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η₁ : ℂ)) *
           schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v ξ η₂ : ℂ))))
      rw [Real.norm_of_nonneg (by norm_num)] at hsm
      have hcomp := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h5 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hC1 hC2 (ContinuousLinearMap.opNorm_nonneg _) (by positivity)))
          (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))
      exact hsm.trans ((mul_le_mul_of_nonneg_left hcomp (by norm_num)).trans_eq (by ring))
    have ht2 : ‖schurMulCLM (E := E) (fun u v => (((chartInvSqrt E D Q Z u v ξ) ^ 3 : ℝ) : ℂ)) *
          schurMulCLM (E := E) (fun u v => (chartCBilin E D Q Z u v η₁ η₂ : ℂ))‖ ≤
        (27 / 8 : ℝ) * K_C * ‖η₁‖ * ‖η₂‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h3 hC12 (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)).trans_eq (by ring))
    exact (clm_opNorm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  -- Note: `chartAlphaDeriv1, chartBetaDeriv1, chartAlphaDeriv2, chartBetaDeriv2` ALREADY vanish when `¬(u ≠ v ∧ 0 < m)`!
  have ha1_eq : ∀ η, chartAlphaDeriv1 E D Q Z ξ η =
      fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ) -
        ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ) * chartALin E D Q Z u v η := fun η => by
    funext u v; unfold chartAlphaDeriv1
    split_ifs with hcond
    · rfl
    · have hA0 : ∀ x, chartALin E D Q Z u v x = 0 := fun x => by
        change measA E D Q (Z x) u v = 0; unfold measA projCoeff; rw [if_neg hcond]
      have hC0 : ∀ x y, chartCBilin E D Q Z u v x y = 0 := fun x y => by
        dsimp only [chartCBilin, chartGBilin, LinearMap.coe_mk, AddHom.coe_mk]
        have hG0 : measGamma E D (Z x) (Z y) u v = 0 := by unfold measGamma; rw [if_neg hcond]
        rw [hG0, hA0 x, hA0 y]; simp
      simp [chartInvSqrtDeriv1, hA0, hC0]
  have hb1_eq : ∀ η, chartBetaDeriv1 E D Q Z ξ η =
      fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ) := fun η => by
    funext u v; unfold chartBetaDeriv1
    split_ifs with hcond
    · rfl
    · have hA0 : ∀ x, chartALin E D Q Z u v x = 0 := fun x => by
        change measA E D Q (Z x) u v = 0; unfold measA projCoeff; rw [if_neg hcond]
      have hC0 : ∀ x y, chartCBilin E D Q Z u v x y = 0 := fun x y => by
        dsimp only [chartCBilin, chartGBilin, LinearMap.coe_mk, AddHom.coe_mk]
        have hG0 : measGamma E D (Z x) (Z y) u v = 0 := by unfold measGamma; rw [if_neg hcond]
        rw [hG0, hA0 x, hA0 y]; simp
      simp [chartInvSqrtDeriv1, hC0]
  have ha2_eq : ∀ η₁ η₂, chartAlphaDeriv2 E D Q Z ξ η₁ η₂ =
      fun u v => ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ) -
        ((chartInvSqrtDeriv1 E D Q Z u v ξ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂ -
        ((chartInvSqrtDeriv1 E D Q Z u v ξ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁ := fun η₁ η₂ => by
    funext u v; unfold chartAlphaDeriv2
    split_ifs with hcond
    · rfl
    · have hA0 : ∀ x, chartALin E D Q Z u v x = 0 := fun x => by
        change measA E D Q (Z x) u v = 0; unfold measA projCoeff; rw [if_neg hcond]
      have hC0 : ∀ x y, chartCBilin E D Q Z u v x y = 0 := fun x y => by
        dsimp only [chartCBilin, chartGBilin, LinearMap.coe_mk, AddHom.coe_mk]
        have hG0 : measGamma E D (Z x) (Z y) u v = 0 := by unfold measGamma; rw [if_neg hcond]
        rw [hG0, hA0 x, hA0 y]; simp
      simp [chartInvSqrtDeriv1, chartInvSqrtDeriv2, hA0, hC0]
  have hb2_eq : ∀ η₁ η₂, chartBetaDeriv2 E D Q Z ξ η₁ η₂ =
      fun u v => ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ) := fun η₁ η₂ => by
    funext u v; unfold chartBetaDeriv2
    split_ifs with hcond
    · rfl
    · have hA0 : ∀ x, chartALin E D Q Z u v x = 0 := fun x => by
        change measA E D Q (Z x) u v = 0; unfold measA projCoeff; rw [if_neg hcond]
      have hC0 : ∀ x y, chartCBilin E D Q Z u v x y = 0 := fun x y => by
        dsimp only [chartCBilin, chartGBilin, LinearMap.coe_mk, AddHom.coe_mk]
        have hG0 : measGamma E D (Z x) (Z y) u v = 0 := by unfold measGamma; rw [if_neg hcond]
        rw [hG0, hA0 x, hA0 y]; simp
      simp [chartInvSqrtDeriv2, hC0]
  have hZξ_le : ‖Z ξ‖ ≤ Z_star * r := (hZ_norm ξ).trans (mul_le_mul_of_nonneg_left hξ hZ)
  -- Wait: for `chartBeta * Z η`, `chartBeta = (if u ≠ v then 1 else 0) * g` has Schur norm ≤ `2 * (3/2) = 3`!
  -- Wait: let's check our statement above: we wrote `(3/2) * (A_star * M₀ + Z_star)` instead of `(3/2) * (A_star * M₀ + 2 * Z_star)`!
  -- Let's make sure the theorem statement has `2 * Z_star`! (We'll fix the signature below before saving.)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 0: `‖chartBlocksMat E D Q Z ξ‖` via `chartBlocks_opNorm_le`!
    exact chartBlocks_opNorm_le E hM₀ (mul_nonneg hA hr_pos.le) (mul_nonneg hZ hr_pos.le)
      hQ hQnorm hZξ_le ((hA_norm ξ).trans (mul_le_mul_of_nonneg_left hξ hA)) hCξξ_le
  · -- Part 1: `‖chartBlocksDeriv1 E D Q Z ξ η‖`
    intro η
    unfold chartBlocksDeriv1
    have hα1_norm : ‖schurMulCLM (E := E) (chartAlphaDeriv1 E D Q Z ξ η)‖ ≤
        ((27 / 8 : ℝ) * K_C * r * (1 + A_star * r) + (3 / 2 : ℝ) * A_star) * ‖η‖ := by
      rw [ha1_eq η]
      have hsp : schurMulCLM (E := E) (fun u v =>
            ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ) -
            ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ) * chartALin E D Q Z u v η) =
          schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η : ℝ) : ℂ)) *
            schurMulCLM (E := E) (fun u v => 1 - chartALin E D Q Z u v ξ) -
          gCLM * schurMulCLM (E := E) (fun u v => chartALin E D Q Z u v η) := by
        ext1 A; ext p q
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, schurMulCLM_apply,
          Matrix.sub_apply, schurMul, Matrix.of_apply, gCLM]; ring
      rw [hsp]
      have ht1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hg1_le η) h1mA_le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
      have ht2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hg_le (hA_norm η) (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))
      exact (clm_opNorm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    have ht1 : ‖schurMul (chartAlphaDeriv1 E D Q Z ξ η) Q‖ ≤
        ((27 / 8 : ℝ) * K_C * r * (1 + A_star * r) + (3 / 2 : ℝ) * A_star) * M₀ * ‖η‖ := by
      rw [← schurMulCLM_apply]
      exact ((schurMulCLM (E := E) _).le_opNorm Q).trans
        ((mul_le_mul hα1_norm hQnorm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht2 : ‖schurMul (chartBetaDeriv1 E D Q Z ξ η) (Z ξ)‖ ≤
        (27 / 8 : ℝ) * K_C * r * (Z_star * r) * ‖η‖ := by
      rw [hb1_eq η, ← schurMulCLM_apply]
      exact ((schurMulCLM (E := E) _).le_opNorm (Z ξ)).trans
        ((mul_le_mul (hg1_le η) hZξ_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht3 : ‖schurMul (chartBeta E D Q (Z ξ)) (Z η)‖ ≤ (3 / 2 : ℝ) * (2 * Z_star) * ‖η‖ := by
      have hbe : schurMul (chartBeta E D Q (Z ξ)) (Z η) =
          gCLM (schurMul (fun u v : C => if u ≠ v then (1 : ℂ) else 0) (Z η)) := by
        have h1 : chartBeta E D Q (Z ξ) =
            fun u v => if u ≠ v ∧ 0 < prescribedMass E D u v then ((chartInvSqrt E D Q Z u v ξ : ℝ) : ℂ) else 0 := by
          funext u v; unfold chartBeta chartInvSqrt
          rw [chartCBilin_diag_eq_projCurve E D hQ Z u v ξ]
        rw [h1, hmask_eq]
        ext p q
        simp only [gCLM, schurMulCLM_apply, schurMul, Matrix.of_apply]
        split_ifs <;> ring
      rw [hbe]
      have hoff : ‖schurMul (fun u v : C => if u ≠ v then (1 : ℂ) else 0) (Z η)‖ ≤ 2 * (Z_star * ‖η‖) := by
        rw [← schurMulCLM_apply]
        exact ((schurMulCLM (E := E) _).le_opNorm (Z η)).trans
          (mul_le_mul (schurMulCLM_offDiag_le (E := E)) (hZ_norm η) (norm_nonneg _) (by norm_num))
      exact (gCLM.le_opNorm _).trans
        ((mul_le_mul hg_le hoff (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)
  · -- Part 2: `‖chartBlocksDeriv2 E D Q Z ξ η₁ η₂‖`
    intro η₁ η₂
    unfold chartBlocksDeriv2
    have hα2_norm : ‖schurMulCLM (E := E) (chartAlphaDeriv2 E D Q Z ξ η₁ η₂)‖ ≤
        (((729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 + (27 / 8 : ℝ) * K_C) * (1 + A_star * r) +
          (27 / 4 : ℝ) * K_C * r * A_star) * ‖η₁‖ * ‖η₂‖ := by
      rw [ha2_eq η₁ η₂]
      have hsp : schurMulCLM (E := E) (fun u v =>
            ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ) * (1 - chartALin E D Q Z u v ξ) -
            ((chartInvSqrtDeriv1 E D Q Z u v ξ η₁ : ℝ) : ℂ) * chartALin E D Q Z u v η₂ -
            ((chartInvSqrtDeriv1 E D Q Z u v ξ η₂ : ℝ) : ℂ) * chartALin E D Q Z u v η₁) =
          schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv2 E D Q Z u v ξ η₁ η₂ : ℝ) : ℂ)) *
            schurMulCLM (E := E) (fun u v => 1 - chartALin E D Q Z u v ξ) -
          schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η₁ : ℝ) : ℂ)) *
            schurMulCLM (E := E) (fun u v => chartALin E D Q Z u v η₂) -
          schurMulCLM (E := E) (fun u v => ((chartInvSqrtDeriv1 E D Q Z u v ξ η₂ : ℝ) : ℂ)) *
            schurMulCLM (E := E) (fun u v => chartALin E D Q Z u v η₁) := by
        ext1 A; ext p q
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, schurMulCLM_apply,
          Matrix.sub_apply, schurMul, Matrix.of_apply]; ring
      rw [hsp]
      have ht1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hg2_le η₁ η₂) h1mA_le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
      have ht2 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hg1_le η₁) (hA_norm η₂) (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
      have ht3 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hg1_le η₂) (hA_norm η₁) (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
      exact ((clm_opNorm_sub_le _ _).trans (add_le_add ((clm_opNorm_sub_le _ _).trans (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)
    have ht1 : ‖schurMul (chartAlphaDeriv2 E D Q Z ξ η₁ η₂) Q‖ ≤
        (((729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 + (27 / 8 : ℝ) * K_C) * (1 + A_star * r) +
          (27 / 4 : ℝ) * K_C * r * A_star) * M₀ * ‖η₁‖ * ‖η₂‖ := by
      rw [← schurMulCLM_apply]
      exact ((schurMulCLM (E := E) _).le_opNorm Q).trans
        ((mul_le_mul hα2_norm hQnorm (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht2 : ‖schurMul (chartBetaDeriv2 E D Q Z ξ η₁ η₂) (Z ξ)‖ ≤
        ((729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 + (27 / 8 : ℝ) * K_C) * (Z_star * r) * ‖η₁‖ * ‖η₂‖ := by
      rw [hb2_eq η₁ η₂, ← schurMulCLM_apply]
      exact ((schurMulCLM (E := E) _).le_opNorm (Z ξ)).trans
        ((mul_le_mul (hg2_le η₁ η₂) hZξ_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht3 : ‖schurMul (chartBetaDeriv1 E D Q Z ξ η₁) (Z η₂)‖ ≤
        (27 / 8 : ℝ) * K_C * r * Z_star * ‖η₁‖ * ‖η₂‖ := by
      rw [hb1_eq η₁, ← schurMulCLM_apply]
      exact ((schurMulCLM (E := E) _).le_opNorm (Z η₂)).trans
        ((mul_le_mul (hg1_le η₁) (hZ_norm η₂) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht4 : ‖schurMul (chartBetaDeriv1 E D Q Z ξ η₂) (Z η₁)‖ ≤
        (27 / 8 : ℝ) * K_C * r * Z_star * ‖η₁‖ * ‖η₂‖ := by
      rw [hb1_eq η₂, ← schurMulCLM_apply]
      exact ((schurMulCLM (E := E) _).le_opNorm (Z η₁)).trans
        ((mul_le_mul (hg1_le η₂) (hZ_norm η₁) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)).trans_eq (by ring)

end ChartBlocksC2

/-! ### Section 2: `C²` Calculus for `cellFourCycleObs` and Bochner Differentiation Under `effFactoryMeasure` -/

section SampleFourCycleC2

/-- Elementary normalized-trace operator bound: `‖(D : ℝ)⁻¹ * A.trace‖ ≤ ‖A‖` (ZERO `D` loss). -/
theorem norm_inv_dim_mul_trace_le {D : ℕ} (hD : 0 < D) (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖(((D : ℝ)⁻¹ : ℂ) * A.trace)‖ ≤ ‖A‖ := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
  have hdiag : ∀ i : Fin D, ‖A i i‖ ≤ ‖A‖ := fun i => by
    let e : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (Pi.single i (1 : ℂ))
    have he : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin D, ‖e j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hj; simp [e, hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hsum, Real.sqrt_one]
    have hmul : (A *ᵥ e) i = A i i := by
      simp only [Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hle : ‖(A *ᵥ e) i‖ ≤ ‖WithLp.toLp 2 (A *ᵥ e)‖ := by
      have h1 : ‖(A *ᵥ e) i‖ ^ 2 ≤ ∑ j : Fin D, ‖(A *ᵥ e) j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖(A *ᵥ e) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hop := Matrix.l2_opNorm_mulVec A e
    rw [he, mul_one] at hop
    rw [← hmul]; exact hle.trans hop
  have htr : ‖A.trace‖ ≤ (D : ℝ) * ‖A‖ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc ‖∑ i : Fin D, A i i‖ ≤ ∑ i : Fin D, ‖A i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin D, ‖A‖ := Finset.sum_le_sum fun i _ => hdiag i
      _ = (D : ℝ) * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (D : ℝ)⁻¹ * ‖A.trace‖ ≤ (D : ℝ)⁻¹ * ((D : ℝ) * ‖A‖) :=
        mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hDpos.le)
    _ = ‖A‖ := by field_simp [hDpos.ne']

/-- Rank-1 four-cycle normalized trace bound with ZERO `D` loss:
`‖D⁻¹ ∑ a b c e, f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤ B₀ B₁ B₂ B₃ ‖M₁‖ ‖M₂‖ ‖M₃‖ ‖M₄‖`. -/
theorem norm_rankOne_fourCycle_le {D : ℕ} (hD : 0 < D)
    (f₀ f₁ f₂ f₃ : Fin D → ℂ) {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₀ : ∀ i, ‖f₀ i‖ ≤ B₀) (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁)
    (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖(((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e)‖ ≤
      B₀ * B₁ * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  let D₀ := Matrix.diagonal f₀
  let D₁ := Matrix.diagonal f₁
  let D₂ := Matrix.diagonal f₂
  let D₃ := Matrix.diagonal f₃
  have hdiag_norm : ∀ (f : Fin D → ℂ) {B : ℝ}, 0 ≤ B → (∀ i, ‖f i‖ ≤ B) →
      ‖Matrix.diagonal f‖ ≤ B := fun f {B} hB hf => by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
        LinearMap.toContinuousLinearMap (Matrix.diagonal f)) x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
      have hlhs : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin D) (n := Fin D)).trans
          LinearMap.toContinuousLinearMap (Matrix.diagonal f)) x‖ ^ 2 =
          ∑ i : Fin D, ‖(Matrix.diagonal f *ᵥ fun j => x j) i‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]; rfl
      rw [hlhs, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i) 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp hsq
  have htr : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
      (D₁ * M₁ * D₀ * M₄ * D₃ * M₃ * D₂ * M₂).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, D₀, D₁, D₂, D₃]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : (∑ a : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
        ∑ c : Fin D, ∑ e : Fin D, ∑ a : Fin D,
          f₁ b * M₁ b a * f₀ a * M₄ a e * f₃ e * M₃ e c * f₂ c * M₂ c b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [h1]
    simp_rw [Finset.sum_mul]
  rw [htr]
  have h1 := norm_inv_dim_mul_trace_le hD (D₁ * M₁ * D₀ * M₄ * D₃ * M₃ * D₂ * M₂)
  have h2 : ‖D₁ * M₁ * D₀ * M₄ * D₃ * M₃ * D₂ * M₂‖ ≤
      ‖D₁‖ * ‖M₁‖ * ‖D₀‖ * ‖M₄‖ * ‖D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ := by
    have hm : ∀ A B : Matrix (Fin D) (Fin D) ℂ, ‖A * B‖ ≤ ‖A‖ * ‖B‖ := Matrix.l2_opNorm_mul
    calc ‖D₁ * M₁ * D₀ * M₄ * D₃ * M₃ * D₂ * M₂‖
        ≤ ‖D₁ * M₁ * D₀ * M₄ * D₃ * M₃ * D₂‖ * ‖M₂‖ := hm _ _
      _ ≤ ‖D₁ * M₁ * D₀ * M₄ * D₃ * M₃‖ * ‖D₂‖ * ‖M₂‖ :=
            mul_le_mul_of_nonneg_right (hm _ _) (norm_nonneg _)
      _ ≤ ‖D₁ * M₁ * D₀ * M₄ * D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ‖D₁ * M₁ * D₀ * M₄‖ * ‖D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ := by gcongr; exact hm _ _
      _ ≤ ‖D₁ * M₁ * D₀‖ * ‖M₄‖ * ‖D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ := by gcongr; exact hm _ _
      _ ≤ ‖D₁ * M₁‖ * ‖D₀‖ * ‖M₄‖ * ‖D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ := by gcongr; exact hm _ _
      _ ≤ ‖D₁‖ * ‖M₁‖ * ‖D₀‖ * ‖M₄‖ * ‖D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ := by gcongr; exact hm _ _
  have h3 : ‖D₁‖ * ‖M₁‖ * ‖D₀‖ * ‖M₄‖ * ‖D₃‖ * ‖M₃‖ * ‖D₂‖ * ‖M₂‖ ≤
      B₁ * ‖M₁‖ * B₀ * ‖M₄‖ * B₃ * ‖M₃‖ * B₂ * ‖M₂‖ := by
    have hd0 := hdiag_norm f₀ hB₀ hf₀
    have hd1 := hdiag_norm f₁ hB₁ hf₁
    have hd2 := hdiag_norm f₂ hB₂ hf₂
    have hd3 := hdiag_norm f₃ hB₃ hf₃
    gcongr
  exact (h1.trans (h2.trans h3)).trans_eq (by ring)

/-- 4-linear coordinate observable `cellFourCycleCoord4` (for Leibniz differentiation of `cellFourCycleCoord`). -/
def cellFourCycleCoord4 {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h) : ℂ :=
  ((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
    chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
      M₁ b a * M₂ c b * M₃ e c * M₄ a e

/-- 4-linear `HsHead s h`-valued observable `cellFourCycleObs4`. -/
def cellFourCycleObs4 {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) : HsHead s h :=
  (HsHead.toSubEquiv s h).symm
    ⟨hermCyclicProj h (cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄), hermCyclicProj_mem h _⟩

theorem cellFourCycleObs4_diag {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (s h : ℕ) (M : Matrix (Fin D) (Fin D) ℂ) :
    cellFourCycleObs4 hl hJ₀ hJ perm s h M M M M =
      (HsHead.toSubEquiv s h).symm (cellFourCycleObs hl hJ₀ hJ perm h M) := rfl

/-- Zero-`D`-loss coordinate norm bound for `cellFourCycleCoord4` using `nativeG4_chebRep hl`. -/
theorem norm_cellFourCycleCoord4_le {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) {h : ℕ}
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) (m : HeadIdx4 h) :
    ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖ ≤
      (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
        (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  let cG4 := nativeG4_chebRep hl
  have hR : 1 < chebR lam := chebR_gt_one hl
  have hBq : 0 < qHermiteConst lam := qHermiteConst_pos hl
  let xrep (p : Fin D) : ℝ := slotRep hl hJ₀ hJ perm p
  have hxmem : ∀ p : Fin D, xrep p ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
    fun p => slotRep_mem hl hJ₀ hJ perm p
  -- Expand `G_4(xrep a, xrep b, xrep c, xrep e)` via `cG4.hasSum`!
  have hpt : ∀ a b c e : Fin D,
      HasSum (fun ks : Fin 4 → ℕ =>
          ((cG4.coeff ks * ∏ i : Fin 4, chebT (ks i) (![xrep a, xrep b, xrep c, xrep e] i / bohrRawRadius lam) : ℝ) : ℂ) *
            ((orthoBasis4 lam m.val ![xrep a, xrep b, xrep c, xrep e] : ℝ) : ℂ) *
            M₁ b a * M₂ c b * M₃ e c * M₄ a e)
        (chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
          M₁ b a * M₂ c b * M₃ e c * M₄ a e) := fun a b c e => by
    have hG : HasSum (fun ks : Fin 4 → ℕ =>
          cG4.coeff ks * ∏ i : Fin 4, (T ℝ (ks i : ℤ)).eval (![xrep a, xrep b, xrep c, xrep e] i / bohrRawRadius lam))
        (nativeGKernel lam (xrep a) (xrep b) * nativeGKernel lam (xrep b) (xrep c) *
          nativeGKernel lam (xrep c) (xrep e) * nativeGKernel lam (xrep e) (xrep a)) := by
      have hxs : ∀ i : Fin 4, ![xrep a, xrep b, xrep c, xrep e] i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
        fun i => by fin_cases i <;> exact hxmem _
      have hev : nativeGKernel lam (xrep a) (xrep b) * nativeGKernel lam (xrep b) (xrep c) *
            nativeGKernel lam (xrep c) (xrep e) * nativeGKernel lam (xrep e) (xrep a) =
          ∑' ks : Fin 4 → ℕ, cG4.coeff ks * ∏ i : Fin 4,
            (T ℝ (ks i : ℤ)).eval (![xrep a, xrep b, xrep c, xrep e] i / bohrRawRadius lam) := by
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three] using cG4.eq_eval ![xrep a, xrep b, xrep c, xrep e] hxs
      have hsm := cG4.summable_eval hl hR.le hxs
      rw [hev]; exact hsm.hasSum
    have hGC : HasSum (fun ks : Fin 4 → ℕ =>
          ((cG4.coeff ks * ∏ i : Fin 4, (T ℝ (ks i : ℤ)).eval (![xrep a, xrep b, xrep c, xrep e] i / bohrRawRadius lam) : ℝ) : ℂ))
        ((nativeGKernel lam (xrep a) (xrep b) * nativeGKernel lam (xrep b) (xrep c) *
          nativeGKernel lam (xrep c) (xrep e) * nativeGKernel lam (xrep e) (xrep a) : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum hG
    have hprof : chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e =
        ((nativeGKernel lam (xrep a) (xrep b) * nativeGKernel lam (xrep b) (xrep c) *
          nativeGKernel lam (xrep c) (xrep e) * nativeGKernel lam (xrep e) (xrep a) : ℝ) : ℂ) *
        ((orthoBasis4 lam m.val ![xrep a, xrep b, xrep c, xrep e] : ℝ) : ℂ) := by
      unfold chartProfileTensor physicalEdgeTensor profileVal
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, xrep, Complex.ofReal_mul]
    rw [hprof]
    have hmul := hGC.mul_right (((orthoBasis4 lam m.val ![xrep a, xrep b, xrep c, xrep e] : ℝ) : ℂ) *
      M₁ b a * M₂ c b * M₃ e c * M₄ a e)
    have hlim :
        ((nativeGKernel lam (xrep a) (xrep b) * nativeGKernel lam (xrep b) (xrep c) *
          nativeGKernel lam (xrep c) (xrep e) * nativeGKernel lam (xrep e) (xrep a) : ℝ) : ℂ) *
        (((orthoBasis4 lam m.val ![xrep a, xrep b, xrep c, xrep e] : ℝ) : ℂ) *
          M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
        ((nativeGKernel lam (xrep a) (xrep b) * nativeGKernel lam (xrep b) (xrep c) *
          nativeGKernel lam (xrep c) (xrep e) * nativeGKernel lam (xrep e) (xrep a) : ℝ) : ℂ) *
        ((orthoBasis4 lam m.val ![xrep a, xrep b, xrep c, xrep e] : ℝ) : ℂ) *
        M₁ b a * M₂ c b * M₃ e c * M₄ a e := by ring
    rw [← hlim]
    refine hmul.congr_fun fun ks => ?_
    simp only [chebT, mul_assoc]
  have hsum_all : HasSum (fun ks : Fin 4 → ℕ =>
      ((cG4.coeff ks : ℝ) : ℂ) * (((D : ℝ)⁻¹ : ℂ) *
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (((chebT (ks 0) (xrep a / bohrRawRadius lam) * orthoQHermite lam (m.val 0) (xrep a) : ℝ) : ℂ) *
           ((chebT (ks 1) (xrep b / bohrRawRadius lam) * orthoQHermite lam (m.val 1) (xrep b) : ℝ) : ℂ) *
           ((chebT (ks 2) (xrep c / bohrRawRadius lam) * orthoQHermite lam (m.val 2) (xrep c) : ℝ) : ℂ) *
           ((chebT (ks 3) (xrep e / bohrRawRadius lam) * orthoQHermite lam (m.val 3) (xrep e) : ℝ) : ℂ) *
           M₁ b a * M₂ c b * M₃ e c * M₄ a e)))
      (cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m) := by
    have hs1 := hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun a _ =>
      hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun b _ =>
      hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun c _ =>
      hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun e _ => hpt a b c e
    have hs2 := hs1.mul_left (((D : ℝ)⁻¹ : ℂ))
    refine hs2.congr_fun fun ks => ?_
    rw [mul_left_comm]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Fin.prod_univ_four, orthoBasis4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three, Complex.ofReal_mul]
    ring
  have hterm_bd : ∀ ks : Fin 4 → ℕ,
      ‖((cG4.coeff ks : ℝ) : ℂ) * (((D : ℝ)⁻¹ : ℂ) *
        ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          (((chebT (ks 0) (xrep a / bohrRawRadius lam) * orthoQHermite lam (m.val 0) (xrep a) : ℝ) : ℂ) *
           ((chebT (ks 1) (xrep b / bohrRawRadius lam) * orthoQHermite lam (m.val 1) (xrep b) : ℝ) : ℂ) *
           ((chebT (ks 2) (xrep c / bohrRawRadius lam) * orthoQHermite lam (m.val 2) (xrep c) : ℝ) : ℂ) *
           ((chebT (ks 3) (xrep e / bohrRawRadius lam) * orthoQHermite lam (m.val 3) (xrep e) : ℝ) : ℂ) *
           M₁ b a * M₂ c b * M₃ e c * M₄ a e))‖ ≤
        |cG4.coeff ks| * ((qHermiteConst lam) ^ 4 * (∏ i : Fin 4, ((m.val i : ℝ) + 1)) *
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := fun ks => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hf_bd : ∀ (i : Fin 4) (p : Fin D),
        ‖((chebT (ks i) (xrep p / bohrRawRadius lam) * orthoQHermite lam (m.val i) (xrep p) : ℝ) : ℂ)‖ ≤
          qHermiteConst lam * ((m.val i : ℝ) + 1) := fun i p => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
      have hdiv : |xrep p / bohrRawRadius lam| ≤ 1 := by
        rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos, abs_le]; exact hxmem p
      have hc1 : |chebT (ks i) (xrep p / bohrRawRadius lam)| ≤ 1 := chebT_abs_le_one (ks i) hdiv
      have hq1 : |orthoQHermite lam (m.val i) (xrep p)| ≤ qHermiteConst lam * ((m.val i : ℝ) + 1) :=
        orthoQHermite_abs_le hl (m.val i) (hxmem p)
      exact (mul_le_mul hc1 hq1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hrc := norm_rankOne_fourCycle_le hD
      (fun a => ((chebT (ks 0) (xrep a / bohrRawRadius lam) * orthoQHermite lam (m.val 0) (xrep a) : ℝ) : ℂ))
      (fun b => ((chebT (ks 1) (xrep b / bohrRawRadius lam) * orthoQHermite lam (m.val 1) (xrep b) : ℝ) : ℂ))
      (fun c => ((chebT (ks 2) (xrep c / bohrRawRadius lam) * orthoQHermite lam (m.val 2) (xrep c) : ℝ) : ℂ))
      (fun e => ((chebT (ks 3) (xrep e / bohrRawRadius lam) * orthoQHermite lam (m.val 3) (xrep e) : ℝ) : ℂ))
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hf_bd 0) (hf_bd 1) (hf_bd 2) (hf_bd 3) M₁ M₂ M₃ M₄
    have heq : (qHermiteConst lam * ((m.val 0 : ℝ) + 1)) * (qHermiteConst lam * ((m.val 1 : ℝ) + 1)) *
          (qHermiteConst lam * ((m.val 2 : ℝ) + 1)) * (qHermiteConst lam * ((m.val 3 : ℝ) + 1)) *
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ =
        (qHermiteConst lam) ^ 4 * (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
      simp only [Fin.prod_univ_four]; ring
    rw [heq] at hrc
    exact mul_le_mul_of_nonneg_left hrc (abs_nonneg _)
  have htsum_cG4 : Summable (fun ks : Fin 4 → ℕ => |cG4.coeff ks|) :=
    cG4.summable_weighted.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun ks => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le))
  have htsum_bd : (∑' ks : Fin 4 → ℕ, |cG4.coeff ks|) ≤ cG4.norm :=
    Summable.tsum_le_tsum (fun ks => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hR.le))
      htsum_cG4 cG4.summable_weighted
  have hnorm_sum : ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖ ≤
      ∑' ks : Fin 4 → ℕ, |cG4.coeff ks| * ((qHermiteConst lam) ^ 4 *
        (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
    rw [← hsum_all.tsum_eq]
    have hsm : Summable (fun ks : Fin 4 → ℕ => |cG4.coeff ks| * ((qHermiteConst lam) ^ 4 *
        (∏ i : Fin 4, ((m.val i : ℝ) + 1)) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)) :=
      htsum_cG4.mul_right _
    exact (norm_tsum_le_tsum_norm (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd)).trans
      (Summable.tsum_le_tsum hterm_bd (hsm.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd) hsm)
  rw [tsum_mul_right] at hnorm_sum
  exact hnorm_sum.trans ((mul_le_mul_of_nonneg_right htsum_bd (by positivity)).trans_eq (by ring))

/-- Polynomial-in-`(h + 1)` (ZERO-`D`-loss) `HsHead s h` norm ceiling on `cellFourCycleObs4`. -/
theorem norm_cellFourCycleObs4_le {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) (s h : ℕ)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖cellFourCycleObs4 hl hJ₀ hJ perm s h M₁ M₂ M₃ M₄‖ ≤
      (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
        ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  have h1 : ‖cellFourCycleObs4 hl hJ₀ hJ perm s h M₁ M₂ M₃ M₄‖ ≤
      hsNorm s (cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄) :=
    hsNorm_hermCyclicProj_le s h _
  have h2 : ‖cellFourCycleObs4 hl hJ₀ hJ perm s h M₁ M₂ M₃ M₄‖ ≤
      ∑ m : HeadIdx4 h, stdWeight s m.val * ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖ := by
    refine h1.trans ?_
    unfold hsNorm hsNormSq
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun m _ => mul_nonneg (stdWeight_pos s m.val).le (norm_nonneg _), ?_⟩
    have hsq : ∀ (S : Finset (HeadIdx4 h)) (f : HeadIdx4 h → ℝ), (∀ m ∈ S, 0 ≤ f m) →
        ∑ m ∈ S, f m ^ 2 ≤ (∑ m ∈ S, f m) ^ 2 := fun S f hf => by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
        have hfx := hf x (Finset.mem_insert_self _ _)
        have hfs : 0 ≤ ∑ m ∈ s, f m := Finset.sum_nonneg fun m hm => hf m (Finset.mem_insert_of_mem hm)
        have hih := ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
        nlinarith
    have hres := hsq Finset.univ (fun m => stdWeight s m.val * ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖)
      (fun m _ => mul_nonneg (stdWeight_pos s m.val).le (norm_nonneg _))
    simpa only [mul_pow] using hres
  have hcard : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    have hc : (Finset.univ : Finset (HeadIdx4 h)).card ≤ (h + 1) ^ 4 := by
      let f : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun m i =>
        ⟨m.val i, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (f := fun j => m.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property))⟩
      have hinj : Function.Injective f := fun a b hab => by
        ext i; exact congrArg Fin.val (congrFun hab i)
      calc (Finset.univ : Finset (HeadIdx4 h)).card
          ≤ Fintype.card (Fin 4 → Fin (h + 1)) := Fintype.card_le_of_injective f hinj
        _ = (h + 1) ^ 4 := by simp
    exact_mod_cast hc
  have hterm : ∀ m : HeadIdx4 h,
      stdWeight s m.val * ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖ ≤
        (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
          ((h : ℝ) + 1) ^ (4 * s + 4) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := fun m => by
    have hmi : ∀ i : Fin 4, ((m.val i : ℝ) + 1) ≤ (h : ℝ) + 1 := fun i => by
      have hi : m.val i ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
      have : (m.val i : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hi
      linarith
    have hstd : stdWeight s m.val ≤ ((h : ℝ) + 1) ^ (4 * s) := by
      unfold stdWeight
      calc ∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s
          ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity)
              fun i _ => pow_le_pow_left₀ (by positivity) (hmi i) s
        _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    have hprod : ∏ i : Fin 4, ((m.val i : ℝ) + 1) ≤ ((h : ℝ) + 1) ^ 4 := by
      calc ∏ i : Fin 4, ((m.val i : ℝ) + 1)
          ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) := Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hmi i
        _ = ((h : ℝ) + 1) ^ 4 := by rw [Finset.prod_const, Finset.card_fin]
    have hcn : 0 ≤ (nativeG4_chebRep hl).norm :=
      (nativeG4_chebRep hl).norm_nonneg (by linarith [chebR_gt_one hl])
    have hcoord := norm_cellFourCycleCoord4_le hl hD hJ₀ hJ perm M₁ M₂ M₃ M₄ m
    have hcoord2 : ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖ ≤
        (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 * ((h : ℝ) + 1) ^ 4 *
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
      refine hcoord.trans ?_
      have hBq : 0 ≤ (qHermiteConst lam) ^ 4 := by positivity
      gcongr
    have hmul := mul_le_mul hstd hcoord2 (norm_nonneg _) (by positivity)
    refine hmul.trans_eq ?_
    rw [pow_add]; ring
  calc ‖cellFourCycleObs4 hl hJ₀ hJ perm s h M₁ M₂ M₃ M₄‖
      ≤ ∑ m : HeadIdx4 h, stdWeight s m.val * ‖cellFourCycleCoord4 hl hJ₀ hJ perm M₁ M₂ M₃ M₄ m‖ := h2
    _ ≤ ∑ _m : HeadIdx4 h, ((nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
          ((h : ℝ) + 1) ^ (4 * s + 4) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) *
          ((nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
            ((h : ℝ) + 1) ^ (4 * s + 4) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((h : ℝ) + 1) ^ 4 *
          ((nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
            ((h : ℝ) + 1) ^ (4 * s + 4) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
        have hcn : 0 ≤ (nativeG4_chebRep hl).norm :=
          (nativeG4_chebRep hl).norm_nonneg (by linarith [chebR_gt_one hl])
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4 *
          ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
        rw [show 4 * s + 8 = 4 + (4 * s + 4) by omega, pow_add]; ring

/-- Linear map `ξ ↦ asBlocks sl (chartTangent hl hJ₀ hJ perm ξ.toSub.val Q_mat)`. -/
def chartZLin {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (perm : Equiv.Perm (Fin D)) (Q_mat : Matrix (Fin D) (Fin D) ℂ) (s h : ℕ) :
    HsHead s h →ₗ[ℝ]
      Matrix (Σ u, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u)
             (Σ u, FibreOf (jointSlot D J₀ J hJ₀ hJ perm) u) ℂ where
  toFun ξ := asBlocks (jointSlot D J₀ J hJ₀ hJ perm) (chartTangent hl hJ₀ hJ perm ξ.toSub.val Q_mat)
  map_add' ξ₁ ξ₂ := by
    have h1 := chartTangent_add hl hJ₀ hJ perm ξ₁.toSub.val ξ₂.toSub.val Q_mat
    change asBlocks _ (chartTangent hl hJ₀ hJ perm (ξ₁.toSub.val + ξ₂.toSub.val) Q_mat) = _
    rw [h1]; ext p q; rfl
  map_smul' c ξ := by
    have h1 := chartTangent_smul_real hl hJ₀ hJ perm c ξ.toSub.val Q_mat
    change asBlocks _ (chartTangent hl hJ₀ hJ perm (c • ξ.toSub.val) Q_mat) = _
    rw [h1]; ext p q; simp [asBlocks, Complex.real_smul]

/-- Sample four-cycle observable `ξ ↦ cellFourCycleObs(permChartMatrix ... (fun _ => ξ) w)`. -/
def sampleFourCycle {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsHead s h :=
  (HsHead.toSubEquiv s h).symm
    (cellFourCycleObs hl hJ₀ hJ w.2.2 h
      (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => ξ.toSub.val) w))

/-- Exact first Fréchet derivative of `sampleFourCycle` at `ξ` (zero off `goodAdmitted ∧ chartEventE`). -/
def sampleFourCycleDeriv1 {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) : HsOp s h :=
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    let M := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)
    let M' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
    LinearMap.toContinuousLinearMap
      { toFun := fun η =>
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (M' η) M M M +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M (M' η) M M +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M M (M' η) M +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M M M (M' η)
        map_add' := fun η₁ η₂ => by
          have hM' : M' (η₁ + η₂) = M' η₁ + M' η₂ := by
            dsimp only [M']; rw [chartBlocksDeriv1_add]; ext i j; rfl
          have hadd : ∀ A B C₁ C₂ E₁ E₂ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h (C₁ + C₂) A B E₁ =
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h C₁ A B E₁ +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h C₂ A B E₁) ∧
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A (C₁ + C₂) B E₁ =
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A C₁ B E₁ +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A C₂ B E₁) ∧
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B (C₁ + C₂) E₁ =
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B C₁ E₁ +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B C₂ E₁) ∧
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B E₁ (C₁ + C₂) =
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B E₁ C₁ +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B E₁ C₂) := fun A B C₁ C₂ E₁ _ => by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (
              ext1; ext1; change hermCyclicProj h _ = hermCyclicProj h _ + hermCyclicProj h _
              rw [← map_add]; congr 1; funext m
              simp only [cellFourCycleCoord4, Pi.add_apply, Matrix.add_apply, ← mul_add,
                ← Finset.sum_add_distrib]
              try (congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring))
          rw [hM', (hadd M M (M' η₁) (M' η₂) M M).1, (hadd M M (M' η₁) (M' η₂) M M).2.1,
            (hadd M M (M' η₁) (M' η₂) M M).2.2.1, (hadd M M (M' η₁) (M' η₂) M M).2.2.2]
          abel
        map_smul' := fun c η => by
          have hM' : M' (c • η) = (c : ℂ) • M' η := by
            dsimp only [M']; rw [chartBlocksDeriv1_smul]; ext i j; rfl
          have hsm : ∀ A B C₁ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h ((c : ℂ) • C₁) A B E₁ =
                c • cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h C₁ A B E₁) ∧
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A ((c : ℂ) • C₁) B E₁ =
                c • cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A C₁ B E₁) ∧
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B ((c : ℂ) • C₁) E₁ =
                c • cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B C₁ E₁) ∧
              (cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B E₁ ((c : ℂ) • C₁) =
                c • cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h A B E₁ C₁) := fun A B C₁ E₁ => by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (
              ext1; ext1; change hermCyclicProj h _ = c • hermCyclicProj h _
              rw [← map_smul]; congr 1; funext m
              simp only [cellFourCycleCoord4, Pi.smul_apply, Complex.real_smul, Matrix.smul_apply,
                smul_eq_mul]
              rw [mul_left_comm]; congr 1
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring)
          simp only [RingHom.id_apply]
          rw [hM', (hsm M M (M' η) M).1, (hsm M M (M' η) M).2.1,
            (hsm M M (M' η) M).2.2.1, (hsm M M (M' η) M).2.2.2]
          simp only [smul_add] }
  else 0

/-- Exact 16-term second Fréchet derivative of `sampleFourCycle` at `ξ`. -/
def sampleFourCycleDeriv2 {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HsHead s h →L[ℝ] HsOp s h :=
  if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    let M := unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)
    let M' (η : HsHead s h) := unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
    let M'' (η₁ η₂ : HsHead s h) := unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)
    let F4 := cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
    let term (η₁ η₂ : HsHead s h) : HsHead s h :=
      (F4 (M'' η₁ η₂) M M M + F4 M (M'' η₁ η₂) M M + F4 M M (M'' η₁ η₂) M + F4 M M M (M'' η₁ η₂)) +
      (F4 (M' η₁) (M' η₂) M M + F4 (M' η₁) M (M' η₂) M + F4 (M' η₁) M M (M' η₂) +
       F4 (M' η₂) (M' η₁) M M + F4 M (M' η₁) (M' η₂) M + F4 M (M' η₁) M (M' η₂) +
       F4 (M' η₂) M (M' η₁) M + F4 M (M' η₂) (M' η₁) M + F4 M M (M' η₁) (M' η₂) +
       F4 (M' η₂) M M (M' η₁) + F4 M (M' η₂) M (M' η₁) + F4 M M (M' η₂) (M' η₁))
    have hF4_add : ∀ A B C₁ C₂ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
        (F4 (C₁ + C₂) A B E₁ = F4 C₁ A B E₁ + F4 C₂ A B E₁) ∧
        (F4 A (C₁ + C₂) B E₁ = F4 A C₁ B E₁ + F4 A C₂ B E₁) ∧
        (F4 A B (C₁ + C₂) E₁ = F4 A B C₁ E₁ + F4 A B C₂ E₁) ∧
        (F4 A B E₁ (C₁ + C₂) = F4 A B E₁ C₁ + F4 A B E₁ C₂) := fun A B C₁ C₂ E₁ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        ext1; ext1; change hermCyclicProj h _ = hermCyclicProj h _ + hermCyclicProj h _
        rw [← map_add]; congr 1; funext m
        simp only [cellFourCycleCoord4, Pi.add_apply, Matrix.add_apply, ← mul_add,
          ← Finset.sum_add_distrib]
        try (congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring))
    have hF4_smul : ∀ (c : ℝ) (A B C₁ E₁ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ),
        (F4 ((c : ℂ) • C₁) A B E₁ = c • F4 C₁ A B E₁) ∧
        (F4 A ((c : ℂ) • C₁) B E₁ = c • F4 A C₁ B E₁) ∧
        (F4 A B ((c : ℂ) • C₁) E₁ = c • F4 A B C₁ E₁) ∧
        (F4 A B E₁ ((c : ℂ) • C₁) = c • F4 A B E₁ C₁) := fun c A B C₁ E₁ => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (
        ext1; ext1; change hermCyclicProj h _ = c • hermCyclicProj h _
        rw [← map_smul]; congr 1; funext m
        simp only [cellFourCycleCoord4, Pi.smul_apply, Complex.real_smul, Matrix.smul_apply,
          smul_eq_mul]
        rw [mul_left_comm]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring)
    have hF4_a1 : ∀ A B C₁ C₂ E₁, F4 (C₁ + C₂) A B E₁ = F4 C₁ A B E₁ + F4 C₂ A B E₁ :=
      fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).1
    have hF4_a2 : ∀ A B C₁ C₂ E₁, F4 A (C₁ + C₂) B E₁ = F4 A C₁ B E₁ + F4 A C₂ B E₁ :=
      fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).2.1
    have hF4_a3 : ∀ A B C₁ C₂ E₁, F4 A B (C₁ + C₂) E₁ = F4 A B C₁ E₁ + F4 A B C₂ E₁ :=
      fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).2.2.1
    have hF4_a4 : ∀ A B C₁ C₂ E₁, F4 A B E₁ (C₁ + C₂) = F4 A B E₁ C₁ + F4 A B E₁ C₂ :=
      fun A B C₁ C₂ E₁ => (hF4_add A B C₁ C₂ E₁).2.2.2
    have hF4_s1 : ∀ (c : ℝ) A B C₁ E₁, F4 ((c : ℂ) • C₁) A B E₁ = c • F4 C₁ A B E₁ :=
      fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).1
    have hF4_s2 : ∀ (c : ℝ) A B C₁ E₁, F4 A ((c : ℂ) • C₁) B E₁ = c • F4 A C₁ B E₁ :=
      fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).2.1
    have hF4_s3 : ∀ (c : ℝ) A B C₁ E₁, F4 A B ((c : ℂ) • C₁) E₁ = c • F4 A B C₁ E₁ :=
      fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).2.2.1
    have hF4_s4 : ∀ (c : ℝ) A B C₁ E₁, F4 A B E₁ ((c : ℂ) • C₁) = c • F4 A B E₁ C₁ :=
      fun c A B C₁ E₁ => (hF4_smul c A B C₁ E₁).2.2.2
    LinearMap.toContinuousLinearMap
      { toFun := fun η₁ => LinearMap.toContinuousLinearMap
          { toFun := fun η₂ => term η₁ η₂
            map_add' := fun a b => by
              have h1 : M' (a + b) = M' a + M' b := by dsimp only [M']; rw [chartBlocksDeriv1_add]; ext i j; rfl
              have h2 : M'' η₁ (a + b) = M'' η₁ a + M'' η₁ b := by
                dsimp only [M'']; rw [chartBlocksDeriv2_add_right]; ext i j; rfl
              dsimp only [term]
              rw [h1, h2]
              simp only [hF4_a1, hF4_a2, hF4_a3, hF4_a4]
              abel
            map_smul' := fun c a => by
              have h1 : M' (c • a) = (c : ℂ) • M' a := by
                dsimp only [M']; rw [chartBlocksDeriv1_smul]; ext i j; rfl
              have h2 : M'' η₁ (c • a) = (c : ℂ) • M'' η₁ a := by
                dsimp only [M'']; rw [chartBlocksDeriv2_smul_right]; ext i j; rfl
              simp only [RingHom.id_apply]; dsimp only [term]
              rw [h1, h2]
              simp only [hF4_s1, hF4_s2, hF4_s3, hF4_s4, smul_add] }
        map_add' := fun a b => by
          ext η₂
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.add_apply]
          have h1 : M' (a + b) = M' a + M' b := by dsimp only [M']; rw [chartBlocksDeriv1_add]; ext i j; rfl
          have h2 : M'' (a + b) η₂ = M'' a η₂ + M'' b η₂ := by
            dsimp only [M'']; rw [chartBlocksDeriv2_add_left]; ext i j; rfl
          dsimp only [term]
          rw [h1, h2]
          simp only [hF4_a1, hF4_a2, hF4_a3, hF4_a4]
          abel
        map_smul' := fun c a => by
          ext η₂
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.smul_apply, RingHom.id_apply]
          have h1 : M' (c • a) = (c : ℂ) • M' a := by
            dsimp only [M']; rw [chartBlocksDeriv1_smul]; ext i j; rfl
          have h2 : M'' (c • a) η₂ = (c : ℂ) • M'' a η₂ := by
            dsimp only [M'']; rw [chartBlocksDeriv2_smul_left]; ext i j; rfl
          dsimp only [term]
          rw [h1, h2]
          simp only [hF4_s1, hF4_s2, hF4_s3, hF4_s4, smul_add] }
  else 0

/-- Helper: `HasFDerivAt` for any 4-product of entrywise-differentiable matrix curves fed into `cellFourCycleObs4`. -/
theorem hasFDerivAt_cellFourCycleObs4_comp {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (perm : Equiv.Perm (Fin D)) (s h : ℕ)
    (A₁ A₂ A₃ A₄ : HsHead s h → Matrix (Fin D) (Fin D) ℂ)
    (dA₁ dA₂ dA₃ dA₄ : HsHead s h →ₗ[ℝ] Matrix (Fin D) (Fin D) ℂ)
    (ξ : HsHead s h)
    (h1 : ∀ a b, HasFDerivAt (fun x => A₁ x a b)
      (LinearMap.toContinuousLinearMap
        { toFun := fun η => dA₁ η a b
          map_add' := fun x y => by simp
          map_smul' := fun c x => by rw [map_smul]; rfl }) ξ)
    (h2 : ∀ a b, HasFDerivAt (fun x => A₂ x a b)
      (LinearMap.toContinuousLinearMap
        { toFun := fun η => dA₂ η a b
          map_add' := fun x y => by simp
          map_smul' := fun c x => by rw [map_smul]; rfl }) ξ)
    (h3 : ∀ a b, HasFDerivAt (fun x => A₃ x a b)
      (LinearMap.toContinuousLinearMap
        { toFun := fun η => dA₃ η a b
          map_add' := fun x y => by simp
          map_smul' := fun c x => by rw [map_smul]; rfl }) ξ)
    (h4 : ∀ a b, HasFDerivAt (fun x => A₄ x a b)
      (LinearMap.toContinuousLinearMap
        { toFun := fun η => dA₄ η a b
          map_add' := fun x y => by simp
          map_smul' := fun c x => by rw [map_smul]; rfl }) ξ) :
    let F4 := cellFourCycleObs4 hl hJ₀ hJ perm s h
    HasFDerivAt (fun x => F4 (A₁ x) (A₂ x) (A₃ x) (A₄ x))
      (LinearMap.toContinuousLinearMap
        { toFun := fun η =>
            F4 (dA₁ η) (A₂ ξ) (A₃ ξ) (A₄ ξ) + F4 (A₁ ξ) (dA₂ η) (A₃ ξ) (A₄ ξ) +
            F4 (A₁ ξ) (A₂ ξ) (dA₃ η) (A₄ ξ) + F4 (A₁ ξ) (A₂ ξ) (A₃ ξ) (dA₄ η)
          map_add' := fun η₁ η₂ => by
            ext1; ext1
            simp only [F4, cellFourCycleObs4, HsHead.add_toSub, Submodule.coe_add,
              HsHead.toSubEquiv, LinearEquiv.coe_symm_mk, ← map_add]
            congr 1; funext m
            simp only [cellFourCycleCoord4, Pi.add_apply, map_add, Matrix.add_apply,
              ← mul_add, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
          map_smul' := fun (c : ℝ) η => by
            ext1; ext1
            simp only [F4, cellFourCycleObs4, RingHom.id_apply, HsHead.smul_toSub, HsHead.add_toSub,
              Submodule.coe_smul, Submodule.coe_add, HsHead.toSubEquiv, LinearEquiv.coe_symm_mk,
              ← map_add]
            rw [← map_smul (hermCyclicProj h)]
            congr 1; funext m
            simp only [cellFourCycleCoord4, Pi.add_apply, Pi.smul_apply, map_smul,
              Matrix.smul_apply, Complex.real_smul, ← mul_add, ← Finset.sum_add_distrib]
            rw [mul_left_comm]; congr 1
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring })
      ξ := by
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
  let Lcoord (m : HeadIdx4 h) : HsHead s h →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η =>
          cellFourCycleCoord4 hl hJ₀ hJ perm (dA₁ η) (A₂ ξ) (A₃ ξ) (A₄ ξ) m +
          cellFourCycleCoord4 hl hJ₀ hJ perm (A₁ ξ) (dA₂ η) (A₃ ξ) (A₄ ξ) m +
          cellFourCycleCoord4 hl hJ₀ hJ perm (A₁ ξ) (A₂ ξ) (dA₃ η) (A₄ ξ) m +
          cellFourCycleCoord4 hl hJ₀ hJ perm (A₁ ξ) (A₂ ξ) (A₃ ξ) (dA₄ η) m
        map_add' := fun η₁ η₂ => by
          simp only [cellFourCycleCoord4, map_add, Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        map_smul' := fun c η => by
          simp only [RingHom.id_apply, cellFourCycleCoord4, map_smul, Matrix.smul_apply,
            smul_eq_mul, Complex.real_smul, ← mul_add, ← Finset.sum_add_distrib]
          rw [mul_left_comm]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring }
  have hcoord : ∀ m : HeadIdx4 h,
      HasFDerivAt (fun x => cellFourCycleCoord4 hl hJ₀ hJ perm (A₁ x) (A₂ x) (A₃ x) (A₄ x) m)
        (Lcoord m) ξ := fun m => by
    let Labce (a b c e : Fin D) : HsHead s h →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun η =>
            chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
              (dA₁ η b a * A₂ ξ c b * A₃ ξ e c * A₄ ξ a e +
               A₁ ξ b a * dA₂ η c b * A₃ ξ e c * A₄ ξ a e +
               A₁ ξ b a * A₂ ξ c b * dA₃ η e c * A₄ ξ a e +
               A₁ ξ b a * A₂ ξ c b * A₃ ξ e c * dA₄ η a e)
          map_add' := fun η₁ η₂ => by simp only [map_add, Matrix.add_apply]; ring
          map_smul' := fun c' η => by
            simp only [RingHom.id_apply, map_smul, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring }
    have hsum : HasFDerivAt
        (fun x => ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
            A₁ x b a * A₂ x c b * A₃ x e c * A₄ x a e)
        (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D, Labce a b c e) ξ := by
      refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
        HasFDerivAt.fun_sum fun c _ => HasFDerivAt.fun_sum fun e _ => ?_
      have hd := ((((hasFDerivAt_const (chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e) ξ).mul
        (h1 b a)).mul (h2 c b)).mul (h3 e c)).mul (h4 a e)
      have hgoal : ∀ {f' g' : HsHead s h →L[ℝ] ℂ},
          HasFDerivAt (fun x => chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
            A₁ x b a * A₂ x c b * A₃ x e c * A₄ x a e) f' ξ →
          f' = g' →
          HasFDerivAt (fun x => chartProfileTensor hl hJ₀ hJ perm (Pi.single m (1 : ℂ)) a b c e *
            A₁ x b a * A₂ x c b * A₃ x e c * A₄ x a e) g' ξ := fun hf heq => heq ▸ hf
      refine hgoal hd ?_
      apply ContinuousLinearMap.ext; intro η
      simp only [Labce, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.zero_apply, smul_eq_mul, Pi.mul_apply]
      ring
    have hscaled := hsum.const_mul (((D : ℝ)⁻¹ : ℂ))
    have hLeq : Lcoord m = ((D : ℝ)⁻¹ : ℂ) • (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D, Labce a b c e) := by
      apply ContinuousLinearMap.ext; intro η
      simp only [Lcoord, Labce, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        cellFourCycleCoord4, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
    rw [hLeq]; exact hscaled
  have hpi : HasFDerivAt (fun x => cellFourCycleCoord4 hl hJ₀ hJ perm (A₁ x) (A₂ x) (A₃ x) (A₄ x))
      (ContinuousLinearMap.pi Lcoord) ξ :=
    hasFDerivAt_pi.mpr hcoord
  have hcomp := projCLM.hasFDerivAt.comp ξ hpi
  have hgoal2 : ∀ {f' g' : HsHead s h →L[ℝ] HsHead s h},
      HasFDerivAt (fun x => cellFourCycleObs4 hl hJ₀ hJ perm s h (A₁ x) (A₂ x) (A₃ x) (A₄ x)) f' ξ →
      f' = g' →
      HasFDerivAt (fun x => cellFourCycleObs4 hl hJ₀ hJ perm s h (A₁ x) (A₂ x) (A₃ x) (A₄ x)) g' ξ :=
    fun hf heq => heq ▸ hf
  refine hgoal2 hcomp ?_
  apply ContinuousLinearMap.ext; intro η; ext1; ext1
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    cellFourCycleObs4, HsHead.add_toSub, Submodule.coe_add, HsHead.toSubEquiv,
    LinearEquiv.coe_symm_mk, ContinuousLinearMap.comp_apply, projCLM, Lcoord, ← map_add]
  congr 1

/-- Exact 1st Fréchet derivative of `sampleFourCycle` at EVERY `ξ : HsHead s h` and EVERY `w`. -/
theorem hasFDerivAt_sampleFourCycle {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HasFDerivAt (sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w)
      (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) ξ := by
  unfold sampleFourCycle sampleFourCycleDeriv1
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · rw [if_pos hcond]
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    have hfun : (fun x : HsHead s h => (HsHead.toSubEquiv s h).symm
          (cellFourCycleObs hl hJ₀ hJ w.2.2 h
            (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))) =
        fun x => cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
          (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) := by
      funext x; rw [cellFourCycleObs4_diag]
      congr 2; unfold permChartMatrix; dsimp only; rw [if_pos hcond]; rfl
    rw [hfun]
    let dM : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
      { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
        map_add' := fun a b => by rw [chartBlocksDeriv1_add]; ext i j; rfl
        map_smul' := fun c a => by rw [chartBlocksDeriv1_smul]; ext i j; simp [unblocks, Complex.real_smul] }
    have hdM : ∀ a b : Fin (2 ^ d),
        HasFDerivAt (fun x => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x) a b)
          (LinearMap.toContinuousLinearMap
            { toFun := fun η => dM η a b
              map_add' := fun x y => by simp
              map_smul' := fun c x => by rw [map_smul]; rfl }) ξ := fun a b => by
      simpa [unblocks, Matrix.submatrix_apply, dM] using
        hasFDerivAt_chartBlocksMat_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z
          ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
    exact hasFDerivAt_cellFourCycleObs4_comp hl hJ₀ hJ w.2.2 s h _ _ _ _ dM dM dM dM ξ hdM hdM hdM hdM
  · rw [if_neg hcond]
    have hconst : (fun x : HsHead s h => (HsHead.toSubEquiv s h).symm
          (cellFourCycleObs hl hJ₀ hJ w.2.2 h
            (permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star (fun _ => x.toSub.val) w))) =
        fun _ => (HsHead.toSubEquiv s h).symm
          (cellFourCycleObs hl hJ₀ hJ w.2.2 h (factoryBaseMat hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀)) := by
      funext x; congr 2; unfold permChartMatrix factoryBaseMat; dsimp only; rw [if_neg hcond]
    rw [hconst]; exact hasFDerivAt_const _ ξ

/-- Exact 2nd Fréchet derivative of `sampleFourCycle` at EVERY `ξ : HsHead s h` and EVERY `w`. -/
theorem hasFDerivAt_sampleFourCycleDeriv1 {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (ξ : HsHead s h) :
    HasFDerivAt (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w)
      (sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) ξ := by
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · -- Use finite-dimensional basis of `HsHead s h` to lift pointwise `HasFDerivAt`!
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    obtain ⟨hQcore, _⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let dM : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
      { toFun := fun η => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)
        map_add' := fun a b => by rw [chartBlocksDeriv1_add]; ext i j; rfl
        map_smul' := fun c a => by rw [chartBlocksDeriv1_smul]; ext i j; simp [unblocks, Complex.real_smul] }
    have hdM : ∀ a b : Fin (2 ^ d),
        HasFDerivAt (fun x => unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x) a b)
          (LinearMap.toContinuousLinearMap
            { toFun := fun η => dM η a b
              map_add' := fun x y => by simp
              map_smul' := fun c x => by rw [map_smul]; rfl }) ξ := fun a b => by
      simpa [unblocks, Matrix.submatrix_apply, dM] using
        hasFDerivAt_chartBlocksMat_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z
          ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
    have hpt : ∀ η₁ : HsHead s h,
        HasFDerivAt
          (fun x => (LinearMap.toContinuousLinearMap
            { toFun := fun η =>
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
                  (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
                cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
                  (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η))
              map_add' := fun a b => by
                have h1 := chartBlocksDeriv1_add (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x a b
                ext1; ext1
                simp only [cellFourCycleObs4, HsHead.add_toSub, Submodule.coe_add,
                  HsHead.toSubEquiv, LinearEquiv.coe_symm_mk, ← map_add]
                congr 1; funext m
                simp only [cellFourCycleCoord4, Pi.add_apply, unblocks, Matrix.submatrix_apply, h1,
                  Matrix.add_apply, ← mul_add, ← Finset.sum_add_distrib]
                congr 1; refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
                  Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun e' _ => by ring
              map_smul' := fun c a => by
                have h1 := chartBlocksDeriv1_smul (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x c a
                ext1; ext1
                simp only [RingHom.id_apply, cellFourCycleObs4, HsHead.add_toSub, HsHead.smul_toSub,
                  Submodule.coe_add, Submodule.coe_smul, HsHead.toSubEquiv, LinearEquiv.coe_symm_mk,
                  ← map_add, ← map_smul]
                congr 1; funext m
                simp only [cellFourCycleCoord4, Pi.add_apply, Pi.smul_apply, unblocks,
                  Matrix.submatrix_apply, h1, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
                  ← mul_add, ← Finset.sum_add_distrib]
                rw [mul_left_comm]; congr 1
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e' _ => by ring } :
            HsHead s h →ₗ[ℝ] HsHead s h) η₁)
          ((sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).flip η₁) ξ := fun η₁ => by
      let dM1 : HsHead s h →ₗ[ℝ] Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ :=
        { toFun := fun η₂ => unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)
          map_add' := fun a b => by rw [chartBlocksDeriv2_add_right]; ext i j; rfl
          map_smul' := fun c a => by rw [chartBlocksDeriv2_smul_right]; ext i j; simp [unblocks, Complex.real_smul] }
      have hdM1 : ∀ a b : Fin (2 ^ d),
          HasFDerivAt (fun x => unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁) a b)
            (LinearMap.toContinuousLinearMap
              { toFun := fun η₂ => dM1 η₂ a b
                map_add' := fun x y => by simp
                map_smul' := fun c x => by rw [map_smul]; rfl }) ξ := fun a b => by
        simpa [unblocks, Matrix.submatrix_apply, dM1] using
          hasFDerivAt_chartBlocksDeriv1_entry (FibreOf sl) ((2 ^ d : ℕ) : ℝ) hQcore Z η₁
            ((rankEquiv sl).symm a) ((rankEquiv sl).symm b) ξ
      have ht1 := hasFDerivAt_cellFourCycleObs4_comp hl hJ₀ hJ w.2.2 s h _ _ _ _ dM1 dM dM dM ξ hdM1 hdM hdM hdM
      have ht2 := hasFDerivAt_cellFourCycleObs4_comp hl hJ₀ hJ w.2.2 s h _ _ _ _ dM dM1 dM dM ξ hdM hdM1 hdM hdM
      have ht3 := hasFDerivAt_cellFourCycleObs4_comp hl hJ₀ hJ w.2.2 s h _ _ _ _ dM dM dM1 dM ξ hdM hdM hdM1 hdM
      have ht4 := hasFDerivAt_cellFourCycleObs4_comp hl hJ₀ hJ w.2.2 s h _ _ _ _ dM dM dM dM1 ξ hdM hdM hdM hdM1
      have htot := ((ht1.add ht2).add ht3).add ht4
      have hgoal_pt : ∀ {f' g' : HsHead s h →L[ℝ] HsHead s h},
          HasFDerivAt (fun x =>
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))) f' ξ →
          f' = g' →
          HasFDerivAt (fun x =>
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x)) +
            cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x))
              (unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z x η₁))) g' ξ :=
        fun hf heq => heq ▸ hf
      refine hgoal_pt htot ?_
      apply ContinuousLinearMap.ext; intro η₂
      -- Verify symmetry `chartBlocksDeriv2 ξ η₂ η₁ = chartBlocksDeriv2 ξ η₁ η₂`
      have hgsym : ∀ u v,
          chartInvSqrtDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v ξ η₂ η₁ =
          chartInvSqrtDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v ξ η₁ η₂ := by
        intro u v
        simp only [chartInvSqrtDeriv2, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [chartCBilin_symm (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v η₂ η₁]; ring
      have hsym : unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₂ η₁) =
          unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂) := by
        ext i j
        simp only [unblocks, Matrix.submatrix_apply, chartBlocksDeriv2, Matrix.add_apply,
          schurMul, Matrix.of_apply, chartAlphaDeriv2, chartBetaDeriv2, chartBetaDeriv1]
        split_ifs with h1
        · rw [hgsym]; ring
        · ring
      dsimp only [ContinuousLinearMap.flip_apply, sampleFourCycleDeriv2]
      rw [if_pos hcond]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.add_apply, dM, dM1]
      change _ = _
      dsimp only [sl, Q_base, Q_mat, Z] at hsym ⊢
      rw [hsym]
      abel
    -- Lift pointwise `HasFDerivAt (fun x => F x η₁)` to `HasFDerivAt F` via finite basis of `HsHead s h`!
    let b := Module.finBasis ℝ (HsHead s h)
    let evalCLM : (Fin (Module.finrank ℝ (HsHead s h)) → HsHead s h) →L[ℝ] HsOp s h :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => LinearMap.toContinuousLinearMap
            { toFun := fun x => ∑ i, (b.repr x i) • v i
              map_add' := fun x y => by simp [map_add, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c x => by simp [map_smul, SemigroupAction.mul_smul, Finset.smul_sum] }
          map_add' := fun u v => by
            ext x; simp [smul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            ext x; simp [smul_comm _ c, Finset.smul_sum] }
    have heval_eq : ∀ T : HsOp s h, evalCLM (fun i => T (b i)) = T := fun T => by
      apply ContinuousLinearMap.ext; intro x
      simp only [evalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      conv_rhs => rw [← b.sum_repr x]
      rw [_root_.map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have hpi : HasFDerivAt
        (fun x => fun i =>
          sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x (b i))
        (ContinuousLinearMap.pi fun i =>
          (sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).flip (b i)) ξ := by
      refine hasFDerivAt_pi.mpr fun i => ?_
      simpa [sampleFourCycleDeriv1, if_pos hcond] using hpt (b i)
    have hcomp := evalCLM.hasFDerivAt.comp ξ hpi
    have hfeq : sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w =
        evalCLM ∘ (fun x i =>
          sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x (b i)) := by
      funext x
      exact (heval_eq (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x)).symm
    have hLeq : sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ =
        evalCLM.comp (ContinuousLinearMap.pi fun i =>
          (sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ).flip (b i)) := by
      apply ContinuousLinearMap.ext; intro η₂
      apply ContinuousLinearMap.ext; intro η₁
      have h1 := congrArg (fun T : HsOp s h => T η₁)
        (heval_eq (sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ η₂))
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.flip_apply] using h1.symm
    rw [hfeq, hLeq]; exact hcomp
  · unfold sampleFourCycleDeriv1 sampleFourCycleDeriv2
    simp_rw [if_neg hcond]
    exact hasFDerivAt_const (0 : HsOp s h) ξ

/-- **Uniform-in-`(w, ξ)` Operator-Norm Ceilings for `sampleFourCycle`, `Deriv1`, and `Deriv2`:**
on `‖ξ‖ ≤ chartFixedRadius A_star G_star`, ALL THREE have explicit polynomial-in-`(h + 1)`
(ZERO-`D`-loss!) bounds valid for EVERY `w : FactorySpace (2^d) J₀` (both good and failed branches). -/
theorem sampleFourCycle_uniform_bounds {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s)
    {Mbar A_star G_star : ℝ} (hMbar : 0 ≤ Mbar) (hA : 0 ≤ A_star) (hG : 0 ≤ G_star) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ {d : ℕ} (_hd : 1 ≤ d) {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
        (εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
        (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
        (h : ℕ) (w : FactorySpace (2 ^ d) J₀) {ξ : HsHead s h},
        ‖ξ‖ ≤ chartFixedRadius A_star G_star →
        ‖sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤
          C_B * ((h : ℝ) + 1) ^ (4 * s + 8) ∧
        ‖sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤
          C_B * ((h : ℝ) + 1) ^ (4 * s + 8) ∧
        ‖sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ‖ ≤
          C_B * ((h : ℝ) + 1) ^ (4 * s + 8) := by
  obtain ⟨C_Z, hCZ_pos, hCZ⟩ := chartTangent_head_uniform_opNorm_bounds hl hs
  let M₀ : ℝ := max (Mbar + 1) 3
  have hM₀_nn : 0 ≤ M₀ := le_trans (by norm_num) (le_max_right _ _)
  let r : ℝ := chartFixedRadius A_star G_star
  have hr_pos : 0 < r := chartFixedRadius_pos A_star G_star
  let Z_star : ℝ := C_Z * M₀ ^ 3
  have hZ_nn : 0 ≤ Z_star := by positivity
  let K_C : ℝ := G_star + A_star ^ 2
  let B₀ : ℝ := (3 / 2 : ℝ) * ((1 + A_star * r) * M₀ + 2 * (Z_star * r))
  let B₁ : ℝ := (27 / 8 : ℝ) * K_C * r * ((1 + A_star * r) * M₀ + Z_star * r) +
    (3 / 2 : ℝ) * (A_star * M₀ + 2 * Z_star)
  let B₂ : ℝ := (729 / 32 : ℝ) * K_C ^ 2 * r ^ 2 * ((1 + A_star * r) * M₀ + Z_star * r) +
    (27 / 8 : ℝ) * K_C * ((1 + A_star * r) * M₀ + Z_star * r) +
    (27 / 4 : ℝ) * K_C * r * (A_star * M₀ + Z_star)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, K_C]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂, K_C]; positivity
  let C_G : ℝ := (nativeG4_chebRep hl).norm * (qHermiteConst lam) ^ 4
  have hCG_nn : 0 ≤ C_G :=
    mul_nonneg ((nativeG4_chebRep hl).norm_nonneg (by linarith [chebR_gt_one hl])) (by positivity)
  let C_B : ℝ := C_G * (max B₀ M₀ ^ 4 + 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) + 1
  refine ⟨C_B, by dsimp only [C_B]; positivity, fun {d} hd {J₀ J} hJ₀ hJ εH εOcc nBar Q₀ h w {ξ} hξ => ?_⟩
  have hDpos : 0 < 2 ^ d := Nat.two_pow_pos d
  let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
  let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  let Q_mat := unblocks sl Q_base
  obtain ⟨hQcore, hQnorm⟩ := factoryBaseBlocks_core hd hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
  have hQmat_herm : Q_mat.IsHermitian := isHermitian_unblocks sl hQcore.self_adjoint
  have hQmat_norm : ‖Q_mat‖ ≤ M₀ := by rw [l2_opNorm_unblocks]; exact hQnorm
  by_cases hcond : goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
      chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1
  · let Z := chartZLin hl hJ₀ hJ w.2.2 Q_mat s h
    have hZ_norm : ∀ x : HsHead s h, ‖Z x‖ ≤ Z_star * ‖x‖ := fun x => by
      dsimp only [Z, chartZLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [l2_opNorm_asBlocks]
      have h1 := (hCZ hJ₀ hJ w.2.2 x.toSub.property).1 hQmat_herm
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 3) hCZ_pos.le)
        (Real.sqrt_nonneg _))
    have hA_norm : ∀ x : HsHead s h,
        ‖schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x)‖ ≤
          A_star * ‖x‖ := fun x => by
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v 0) = 0 := by
          ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
        rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, mul_zero]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by
          change ‖x₁‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        have hE1 := (hcond.2 x₁.toSub.val x₁.toSub.property hx₁).1
        have hsc : schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x) =
            ‖x‖ • schurMulCLM (E := FibreOf sl) (fun u v => chartALin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z u v x₁) := by
          ext1 A; ext p q
          simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply,
            schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul]
          push_cast; field_simp [hxp.ne']
        rw [hsc]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg hxp.le]
        exact (mul_le_mul_of_nonneg_left hE1 hxp.le).trans_eq (mul_comm _ _)
    have hG_norm : ∀ x : HsHead s h,
        ‖schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x x : ℂ))‖ ≤
          G_star * ‖x‖ ^ 2 := fun x => by
      by_cases hx0 : x = 0
      · subst hx0
        have h0 : schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v 0 0 : ℂ)) = 0 := by
          ext1 A; ext p q; simp [schurMulCLM_apply, schurMul]
        rw [h0, ContinuousLinearMap.opNorm_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let x₁ : HsHead s h := ‖x‖⁻¹ • x
        have hx₁ : hsNorm s x₁.toSub.val ≤ 1 := by
          change ‖x₁‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne']
        have hE2 := (hcond.2 x₁.toSub.val x₁.toSub.property hx₁).2
        have hsc : schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x x : ℂ)) =
            (‖x‖ ^ 2) • schurMulCLM (E := FibreOf sl) (fun u v => (chartGBilin (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z u v x₁ x₁ : ℂ)) := by
          ext1 A; ext p q
          simp only [ContinuousLinearMap.smul_apply, schurMulCLM_apply, Matrix.smul_apply,
            schurMul, Matrix.of_apply, Complex.real_smul, x₁, map_smul,
            LinearMap.smul_apply, smul_eq_mul]
          push_cast; field_simp [hxp.ne']
        rw [hsc]
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left hE2 (sq_nonneg _)).trans_eq (mul_comm _ _)
    obtain ⟨hM0, hM1, hM2⟩ := chartBlocks_c2_opNorm_bounds (FibreOf sl) ((2 ^ d : ℕ) : ℝ)
      hM₀_nn hA hG hZ_nn hQcore hQnorm Z hZ_norm hA_norm hG_norm hξ
    have hM0u : ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ≤ B₀ := by
      rw [l2_opNorm_unblocks]; exact hM0
    have hM1u : ∀ η, ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)‖ ≤ B₁ * ‖η‖ := fun η => by
      rw [l2_opNorm_unblocks]; exact hM1 η
    have hM2u : ∀ η₁ η₂, ‖unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)‖ ≤
        B₂ * ‖η₁‖ * ‖η₂‖ := fun η₁ η₂ => by
      rw [l2_opNorm_unblocks]; exact hM2 η₁ η₂
    have hF4_bd : ∀ M₁ M₂ M₃ M₄ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ,
        ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄‖ ≤
          C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := fun M₁ M₂ M₃ M₄ =>
      norm_cellFourCycleObs4_le hl hDpos hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄
    have hH_nn : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ (4 * s + 8) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · -- Part 0
      have heq : sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ =
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)) := by
        rw [cellFourCycleObs4_diag]; unfold sampleFourCycle permChartMatrix; dsimp only; rw [if_pos hcond]; rfl
      rw [heq]
      have h1 : ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))‖ ≤
          C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * max B₀ M₀ ^ 4 := by
        refine (hF4_bd _ _ _ _).trans ?_
        have h4 : ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ^ 4 ≤ B₀ ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hM0u 4
        have h4' : B₀ ^ 4 ≤ max B₀ M₀ ^ 4 := pow_le_pow_left₀ hB₀ (le_max_left _ _) 4
        have hmul : C_G * ((h : ℝ) + 1) ^ (4 * s + 8) *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ =
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ^ 4 := by ring
        rw [hmul]
        exact mul_le_mul_of_nonneg_left (h4.trans h4') (by positivity)
      refine h1.trans ?_
      have hle : C_G * max B₀ M₀ ^ 4 ≤ C_B := by
        dsimp only [C_B]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hCG_nn) (le_add_of_nonneg_right zero_le_one)
        have hpos : 0 ≤ 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 := by positivity
        linarith
      calc C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * max B₀ M₀ ^ 4
          = (C_G * max B₀ M₀ ^ 4) * ((h : ℝ) + 1) ^ (4 * s + 8) := by ring
        _ ≤ C_B * ((h : ℝ) + 1) ^ (4 * s + 8) := mul_le_mul_of_nonneg_right hle hH_nn
    · -- Part 1
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
      unfold sampleFourCycleDeriv1; rw [if_pos hcond]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ {M₁ M₂ M₃ M₄ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ},
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ ≤ B₁ * B₀ ^ 3 * ‖η‖ →
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄‖ ≤
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (B₁ * B₀ ^ 3 * ‖η‖) := fun {M₁ M₂ M₃ M₄} hprod => by
        refine (hF4_bd M₁ M₂ M₃ M₄).trans ?_
        have hrew : C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ =
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
      have hp1 : ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ≤ B₁ * B₀ ^ 3 * ‖η‖ := by
        have h1 := hM1u η; have h0 := hM0u
        calc _ ≤ (B₁ * ‖η‖) * B₀ * B₀ * B₀ := by gcongr
          _ = B₁ * B₀ ^ 3 * ‖η‖ := by ring
      have hp2 : ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ≤ B₁ * B₀ ^ 3 * ‖η‖ := by
        linear_combination hp1
      have hp3 : ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ≤ B₁ * B₀ ^ 3 * ‖η‖ := by
        linear_combination hp1
      have hp4 : ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ *
          ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η)‖ ≤ B₁ * B₀ ^ 3 * ‖η‖ := by
        linear_combination hp1
      have hsum4 := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add (hterm hp1) (hterm hp2))) (hterm hp3))) (hterm hp4)))
      refine hsum4.trans ?_
      have hle : C_G * (4 * B₁ * B₀ ^ 3) ≤ C_B := by
        dsimp only [C_B]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hCG_nn) (le_add_of_nonneg_right zero_le_one)
        have hpos : 0 ≤ max B₀ M₀ ^ 4 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 := by positivity
        linarith
      calc C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (B₁ * B₀ ^ 3 * ‖η‖) +
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (B₁ * B₀ ^ 3 * ‖η‖) +
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (B₁ * B₀ ^ 3 * ‖η‖) +
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (B₁ * B₀ ^ 3 * ‖η‖)
          = (C_G * (4 * B₁ * B₀ ^ 3)) * (((h : ℝ) + 1) ^ (4 * s + 8) * ‖η‖) := by ring
        _ ≤ C_B * (((h : ℝ) + 1) ^ (4 * s + 8) * ‖η‖) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg hH_nn (norm_nonneg η))
        _ = C_B * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖η‖ := by ring
    · -- Part 2
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η₁ =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η₂ => ?_
      unfold sampleFourCycleDeriv2; rw [if_pos hcond]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      have hterm2 : ∀ {M₁ M₂ M₃ M₄ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ} {P : ℝ},
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ ≤ P →
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄‖ ≤
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * P := fun {M₁ M₂ M₃ M₄} {P} hprod => by
        refine (hF4_bd M₁ M₂ M₃ M₄).trans ?_
        have hrew : C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ =
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
      have ha : ‖unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ^ 3 ≤
          B₂ * B₀ ^ 3 * ‖η₁‖ * ‖η₂‖ := by
        have h2 := hM2u η₁ η₂; have h0 := hM0u
        calc _ ≤ (B₂ * ‖η₁‖ * ‖η₂‖) * B₀ ^ 3 :=
              mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) h0 3) (pow_nonneg (norm_nonneg _) 3) (by positivity)
          _ = B₂ * B₀ ^ 3 * ‖η₁‖ * ‖η₂‖ := by ring
      have hb : ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁)‖ *
          ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₂)‖ *
          ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ^ 2 ≤
          B₁ ^ 2 * B₀ ^ 2 * ‖η₁‖ * ‖η₂‖ := by
        have h11 := hM1u η₁; have h12 := hM1u η₂; have h0 := hM0u
        calc _ ≤ ((B₁ * ‖η₁‖) * (B₁ * ‖η₂‖)) * B₀ ^ 2 :=
              mul_le_mul (mul_le_mul h11 h12 (norm_nonneg _) (by positivity))
                (pow_le_pow_left₀ (norm_nonneg _) h0 2) (pow_nonneg (norm_nonneg _) 2) (by positivity)
          _ = B₁ ^ 2 * B₀ ^ 2 * ‖η₁‖ * ‖η₂‖ := by ring
      let Pa : ℝ := B₂ * B₀ ^ 3 * ‖η₁‖ * ‖η₂‖
      let Pb : ℝ := B₁ ^ 2 * B₀ ^ 2 * ‖η₁‖ * ‖η₂‖
      have hmul4 : ∀ {a b c d x y z : ℝ},
          ((a = x ∧ b = y ∧ c = z ∧ d = z) ∨ (a = x ∧ b = z ∧ c = y ∧ d = z) ∨
           (a = x ∧ b = z ∧ c = z ∧ d = y) ∨ (a = y ∧ b = x ∧ c = z ∧ d = z) ∨
           (a = z ∧ b = x ∧ c = y ∧ d = z) ∨ (a = z ∧ b = x ∧ c = z ∧ d = y) ∨
           (a = y ∧ b = z ∧ c = x ∧ d = z) ∨ (a = z ∧ b = y ∧ c = x ∧ d = z) ∨
           (a = z ∧ b = z ∧ c = x ∧ d = y) ∨ (a = y ∧ b = z ∧ c = z ∧ d = x) ∨
           (a = z ∧ b = y ∧ c = z ∧ d = x) ∨ (a = z ∧ b = z ∧ c = y ∧ d = x)) →
          a * b * c * d = x * y * z ^ 2 := by
        intro a b c d x y z hcase
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> ring
      have hmul4a : ∀ {a b c d x z : ℝ},
          ((a = x ∧ b = z ∧ c = z ∧ d = z) ∨ (a = z ∧ b = x ∧ c = z ∧ d = z) ∨
           (a = z ∧ b = z ∧ c = x ∧ d = z) ∨ (a = z ∧ b = z ∧ c = z ∧ d = x)) →
          a * b * c * d = x * z ^ 3 := by
        intro a b c d x z hcase
        rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> ring
      have hA_one : ∀ {M₁ M₂ M₃ M₄ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ},
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ =
            ‖unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂)‖ *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ^ 3 →
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄‖ ≤
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pa := fun heq => hterm2 (P := Pa) (heq ▸ ha)
      have hadd4 : ∀ {x₁ x₂ x₃ x₄ : HsHead s h} {R : ℝ},
          ‖x₁‖ ≤ R → ‖x₂‖ ≤ R → ‖x₃‖ ≤ R → ‖x₄‖ ≤ R →
          ‖x₁ + x₂ + x₃ + x₄‖ ≤ 4 * R := by
        intro x₁ x₂ x₃ x₄ R h1 h2 h3 h4
        have hsum := (norm_add_le _ x₄).trans (add_le_add
          ((norm_add_le _ x₃).trans (add_le_add ((norm_add_le x₁ x₂).trans (add_le_add h1 h2)) h3)) h4)
        linarith
      have hA4' : ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
            (unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)) +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)) +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)) +
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ))
            (unblocks sl (chartBlocksDeriv2 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁ η₂))‖ ≤
          4 * (C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pa) :=
        hadd4
          (hA_one (hmul4a (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
          (hA_one (hmul4a (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
          (hA_one (hmul4a (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
          (hA_one (hmul4a (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))
      have hadd12 : ∀ {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ : HsHead s h} {R : ℝ},
          ‖x₁‖ ≤ R → ‖x₂‖ ≤ R → ‖x₃‖ ≤ R → ‖x₄‖ ≤ R → ‖x₅‖ ≤ R → ‖x₆‖ ≤ R →
          ‖x₇‖ ≤ R → ‖x₈‖ ≤ R → ‖x₉‖ ≤ R → ‖x₁₀‖ ≤ R → ‖x₁₁‖ ≤ R → ‖x₁₂‖ ≤ R →
          ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀ + x₁₁ + x₁₂‖ ≤ 12 * R := by
        intro x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ x₁₂ R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        have hsum := (norm_add_le _ x₁₂).trans (add_le_add ((norm_add_le _ x₁₁).trans (add_le_add
          ((norm_add_le _ x₁₀).trans (add_le_add ((norm_add_le _ x₉).trans (add_le_add
          ((norm_add_le _ x₈).trans (add_le_add ((norm_add_le _ x₇).trans (add_le_add
          ((norm_add_le _ x₆).trans (add_le_add ((norm_add_le _ x₅).trans (add_le_add
          ((norm_add_le _ x₄).trans (add_le_add ((norm_add_le _ x₃).trans (add_le_add
          ((norm_add_le x₁ x₂).trans (add_le_add h1 h2)) h3)) h4)) h5)) h6)) h7)) h8)) h9)) h10)) h11)) h12)
        linarith
      have hB_one : ∀ {M₁ M₂ M₃ M₄ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ},
          ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ =
            ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₁)‖ *
            ‖unblocks sl (chartBlocksDeriv1 (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ η₂)‖ *
            ‖unblocks sl (chartBlocksMat (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z ξ)‖ ^ 2 →
          ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h M₁ M₂ M₃ M₄‖ ≤
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pb := fun heq => hterm2 (P := Pb) (heq ▸ hb)
      refine le_trans (b := 4 * (C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pa) +
          12 * (C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pb))
        ((norm_add_le _ _).trans (add_le_add hA4' ?_)) ?_
      · exact hadd12
          (hB_one (hmul4 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))
          (hB_one (hmul4 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))))))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))))))))))))
          (hB_one (hmul4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))))))))))))
      have hle : C_G * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) ≤ C_B := by
        have hpos1 : 0 ≤ max B₀ M₀ ^ 4 := pow_nonneg (le_trans hM₀_nn (le_max_right _ _)) 4
        have hpos2 : 0 ≤ 4 * B₁ * B₀ ^ 3 := mul_nonneg (mul_nonneg (by norm_num) hB₁) (pow_nonneg hB₀ 3)
        have hsum_le : 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 ≤
            max B₀ M₀ ^ 4 + 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 := by
          have h1 : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → w ≤ u + v + w := fun u v w hu hv => by linarith
          simpa only [add_assoc] using h1 (max B₀ M₀ ^ 4) (4 * B₁ * B₀ ^ 3) (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2) hpos1 hpos2
        exact (mul_le_mul_of_nonneg_left hsum_le hCG_nn).trans (le_add_of_nonneg_right zero_le_one)
      have hfact : ∀ (cg H b0 b1 b2 n1 n2 : ℝ),
          4 * (cg * H * (b2 * b0 ^ 3 * n1 * n2)) + 12 * (cg * H * (b1 ^ 2 * b0 ^ 2 * n1 * n2)) =
          (cg * (4 * b2 * b0 ^ 3 + 12 * b1 ^ 2 * b0 ^ 2)) * (H * n1 * n2) := fun _ _ _ _ _ _ _ => by ring
      have hassoc : ∀ (a b c d : ℝ), a * (b * c * d) = a * b * c * d := fun _ _ _ _ => by ring
      calc 4 * (C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pa) +
            12 * (C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * Pb)
          = (C_G * (4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2)) *
              (((h : ℝ) + 1) ^ (4 * s + 8) * ‖η₁‖ * ‖η₂‖) := hfact C_G (((h : ℝ) + 1) ^ (4 * s + 8)) B₀ B₁ B₂ ‖η₁‖ ‖η₂‖
        _ ≤ C_B * (((h : ℝ) + 1) ^ (4 * s + 8) * ‖η₁‖ * ‖η₂‖) :=
            mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hH_nn (norm_nonneg η₁)) (norm_nonneg η₂))
        _ = C_B * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖η₁‖ * ‖η₂‖ := hassoc C_B (((h : ℝ) + 1) ^ (4 * s + 8)) ‖η₁‖ ‖η₂‖
  · -- Off `goodAdmitted ∧ chartEventE`: `sampleFourCycle` uses `Q_mat` (`‖Q_mat‖ ≤ M₀`), derivs are `0`!
    refine ⟨?_, ?_, ?_⟩
    · have heq : sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ =
          cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Q_mat Q_mat Q_mat Q_mat := by
        rw [cellFourCycleObs4_diag]; unfold sampleFourCycle permChartMatrix; dsimp only; rw [if_neg hcond]
      rw [heq]
      have h1 : ‖cellFourCycleObs4 hl hJ₀ hJ w.2.2 s h Q_mat Q_mat Q_mat Q_mat‖ ≤
          C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * max B₀ M₀ ^ 4 := by
        refine (norm_cellFourCycleObs4_le hl hDpos hJ₀ hJ w.2.2 s h Q_mat Q_mat Q_mat Q_mat).trans ?_
        have h4 : ‖Q_mat‖ ^ 4 ≤ M₀ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hQmat_norm 4
        have h4' : M₀ ^ 4 ≤ max B₀ M₀ ^ 4 := pow_le_pow_left₀ hM₀_nn (le_max_right _ _) 4
        have hrew : C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖Q_mat‖ * ‖Q_mat‖ * ‖Q_mat‖ * ‖Q_mat‖ =
            C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * ‖Q_mat‖ ^ 4 := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left (h4.trans h4') (by positivity)
      refine h1.trans ?_
      have hle : C_G * max B₀ M₀ ^ 4 ≤ C_B := by
        dsimp only [C_B]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hCG_nn) (le_add_of_nonneg_right zero_le_one)
        have hpos : 0 ≤ 4 * B₁ * B₀ ^ 3 + 4 * B₂ * B₀ ^ 3 + 12 * B₁ ^ 2 * B₀ ^ 2 := by positivity
        linarith
      calc C_G * ((h : ℝ) + 1) ^ (4 * s + 8) * max B₀ M₀ ^ 4
          = (C_G * max B₀ M₀ ^ 4) * ((h : ℝ) + 1) ^ (4 * s + 8) := by ring
        _ ≤ C_B * ((h : ℝ) + 1) ^ (4 * s + 8) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    · unfold sampleFourCycleDeriv1; rw [if_neg hcond, ContinuousLinearMap.opNorm_zero]; positivity
    · unfold sampleFourCycleDeriv2; rw [if_neg hcond, ContinuousLinearMap.opNorm_zero]; positivity

/-- Measurability of `w ↦ sampleFourCycle ... w ξ`. -/
theorem sampleFourCycle_measurable {lam : ℝ} (hl : 0 < lam) {d J₀ J : ℕ}
    (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (ξ : HsHead s h) :
    Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) := by
  have hpiece : ∀ (f : FactorySpace (2 ^ d) J₀ → HsHead s h),
      (∀ perm : Equiv.Perm (Fin (2 ^ d)),
        Measurable (fun w : FactorySpace (2 ^ d) J₀ => f (w.1, w.2.1, perm))) →
      Measurable f := fun f hf => by
    have heq : f = fun w => ∑ perm : Equiv.Perm (Fin (2 ^ d)),
        Set.indicator {w' : FactorySpace (2 ^ d) J₀ | w'.2.2 = perm}
          (fun w' => f (w'.1, w'.2.1, perm)) w := by
      funext w
      rw [Finset.sum_eq_single w.2.2]
      · simp [Set.indicator_of_mem]
      · intro perm _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    rw [heq]
    refine Finset.measurable_sum _ fun perm _ => Measurable.indicator (hf perm)
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton perm))
  refine hpiece _ fun perm => ?_
  have hpm := permChartMatrix_measurable hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
    (fun _ => ξ.toSub.val) measurable_const
  have hsub : Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      permChartMatrix hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star
        (fun _ => ξ.toSub.val) (w.1, w.2.1, perm)) :=
    hpm.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  let projCLM : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
  have hF_cont : Continuous (fun M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ =>
      (HsHead.toSubEquiv s h).symm (cellFourCycleObs hl hJ₀ hJ perm h M)) := by
    refine projCLM.continuous.comp (continuous_pi fun m => ?_)
    unfold cellFourCycleCoord
    refine continuous_const.mul (continuous_finset_sum _ fun a _ =>
      continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun c _ =>
      continuous_finset_sum _ fun e _ => ?_)
    have hM : ∀ p q : Fin (2 ^ d), Continuous (fun M : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ => M p q) :=
      fun p q => (continuous_apply q).comp (continuous_apply p)
    exact (((continuous_const.mul (hM b a)).mul (hM c b)).mul (hM e c)).mul (hM a e)
  exact hF_cont.measurable.comp hsub

/-- Helper: if `F : α → HsHead s h → E` is measurable in `α` for every `ξ` and has Fréchet derivative
`F' w ξ : HsHead s h →L[ℝ] E` for every `w`, then `w ↦ F' w ξ` is measurable! -/
private theorem measurable_fderiv_of_measurable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {s h : ℕ} (F : α → HsHead s h → E) (F' : α → HsHead s h → (HsHead s h →L[ℝ] E))
    (hF_meas : ∀ ξ, Measurable (fun w => F w ξ))
    (hF_diff : ∀ w ξ, HasFDerivAt (F w) (F' w ξ) ξ) (ξ : HsHead s h) :
    Measurable (fun w => F' w ξ) := by
  let b := Module.finBasis ℝ (HsHead s h)
  let evalCLM : (Fin (Module.finrank ℝ (HsHead s h)) → E) →L[ℝ] (HsHead s h →L[ℝ] E) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => LinearMap.toContinuousLinearMap
          { toFun := fun x => ∑ i, (b.repr x i) • v i
            map_add' := fun x y => by simp [map_add, add_smul, Finset.sum_add_distrib]
            map_smul' := fun c x => by simp [map_smul, SemigroupAction.mul_smul, Finset.smul_sum] }
        map_add' := fun u v => by
          ext x; simp [smul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          ext x; simp [smul_comm _ c, Finset.smul_sum] }
  have heval : ∀ T : HsHead s h →L[ℝ] E, evalCLM (fun i => T (b i)) = T := fun T => by
    ext x
    simp only [evalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    conv_rhs => rw [← b.sum_repr x]
    rw [_root_.map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have hrew : (fun w => F' w ξ) = evalCLM ∘ fun w i => F' w ξ (b i) := by
    funext w; exact (heval _).symm
  rw [hrew]
  refine evalCLM.continuous.measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (w : α) => ((n : ℝ) + 1) • (F w (ξ + ((n : ℝ) + 1)⁻¹ • b i) - F w ξ))
    (fun n => measurable_const.smul ((hF_meas _).sub (hF_meas _)))
    (tendsto_pi_nhds.mpr fun w => ?_)
  have hline : HasDerivAt (fun t : ℝ => ξ + t • b i) (b i) (0 : ℝ) := by
    simpa only [zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) ξ).add ((hasDerivAt_id (0 : ℝ)).smul_const (b i))
  have hd : HasDerivAt (fun t : ℝ => F w (ξ + t • b i)) (F' w ξ (b i)) (0 : ℝ) := by
    have h0 : HasFDerivAt (F w) (F' w ξ) (ξ + (0 : ℝ) • b i) := by
      simpa only [zero_smul, add_zero] using hF_diff w ξ
    exact h0.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
      Eventually.of_forall fun n => inv_ne_zero (by positivity)⟩
  have hlim := hslope.comp hseq
  refine hlim.congr fun n => ?_
  simp only [Function.comp_apply, inv_inv, zero_smul, add_zero, zero_add]

/-- Measurability of `w ↦ sampleFourCycleDeriv1 ... w ξ` (`1 ≤ d`). -/
theorem sampleFourCycleDeriv1_measurable {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (ξ : HsHead s h) :
    Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) :=
  measurable_fderiv_of_measurable
    (sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
    (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
    (fun x => sampleFourCycle_measurable hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star x)
    (fun w x => hasFDerivAt_sampleFourCycle hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x)
    ξ

/-- Measurability of `w ↦ sampleFourCycleDeriv2 ... w ξ` (`1 ≤ d`). -/
theorem sampleFourCycleDeriv2_measurable {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J) (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (ξ : HsHead s h) :
    Measurable (fun w : FactorySpace (2 ^ d) J₀ =>
      sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w ξ) :=
  measurable_fderiv_of_measurable
    (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
    (sampleFourCycleDeriv2 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star)
    (fun x => sampleFourCycleDeriv1_measurable hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star x)
    (fun w x => hasFDerivAt_sampleFourCycleDeriv1 hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w x)
    ξ

/-- **Exact Scalar Pairing of `sampleFourCycleDeriv1` at `ξ = 0`:**
recovers the exact bilinear expression of `hasDerivAt_permChartMatrix_cellFourCycleObs`! -/
theorem sampleFourCycleDeriv1_zero_inner_eq {lam : ℝ} (hl : 0 < lam) {d : ℕ} (hd : 1 ≤ d)
    {J₀ J : ℕ} (hJ₀ : 0 < J₀) (hJ : 0 < J)
    (Mbar εH εOcc : ℝ) (nBar : Fin J₀ × Fin J → ℝ)
    (Q₀ : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ)
    (s h : ℕ) (A_star G_star : ℝ) (w : FactorySpace (2 ^ d) J₀) (χ ξ : HsHead s h) :
    let sl := jointSlot (2 ^ d) J₀ J hJ₀ hJ w.2.2
    let Q_base := factoryBaseBlocks hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀
    let Q_mat := unblocks sl Q_base
    let Z_χ := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 χ.toSub.val Q_mat)
    let Z_ξ := asBlocks sl (chartTangent hl hJ₀ hJ w.2.2 ξ.toSub.val Q_mat)
    realInner4 χ.toSub.val
      (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w 0 ξ).toSub.val =
    if goodAdmitted hJ₀ hJ Mbar εH εOcc nBar w.2.2 w.2.1 Q₀ ∧
        chartEventE hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w.2.2 w.2.1 then
      ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
        (Joint.size (FibreOf sl u) / ((2 ^ d : ℕ) : ℝ)) *
          (Joint.size (FibreOf sl v) / ((2 ^ d : ℕ) : ℝ)) *
          (measGamma (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Z_χ Z_ξ u v -
            (star (measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_χ u v) *
              measA (FibreOf sl) ((2 ^ d : ℕ) : ℝ) Q_base Z_ξ u v).re)
    else 0 := by
  intro sl Q_base Q_mat Z_χ Z_ξ
  let φ : HsHead s h →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => realInner4 χ.toSub.val v.toSub.val
      map_add' := fun u v => by
        simp only [HsHead.add_toSub, Submodule.coe_add, realInner4, Pi.add_apply, mul_add,
          Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [HsHead.smul_toSub, Submodule.coe_smul, realInner4, Pi.smul_apply,
          Complex.real_smul, RingHom.id_apply, smul_eq_mul]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul] }
  have hline : HasDerivAt (fun t : ℝ => t • ξ) ξ (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ξ
  have hd1 : HasDerivAt
      (fun t : ℝ => realInner4 χ.toSub.val
        (sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w (t • ξ)).toSub.val)
      (realInner4 χ.toSub.val
        (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w 0 ξ).toSub.val) (0 : ℝ) := by
    have h0 : HasFDerivAt (φ ∘ sampleFourCycle hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w)
        (φ.comp (sampleFourCycleDeriv1 hl hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w 0)) ((0 : ℝ) • ξ) := by
      simpa only [zero_smul] using φ.hasFDerivAt.comp (0 : HsHead s h)
        (hasFDerivAt_sampleFourCycle hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w 0)
    have hcomp := h0.comp_hasDerivAt (0 : ℝ) hline
    simpa [φ] using hcomp
  have hd2 := hasDerivAt_permChartMatrix_cellFourCycleObs hl hd hJ₀ hJ Mbar εH εOcc nBar Q₀ s h A_star G_star w
    χ.toSub ξ.toSub
  exact hd1.unique hd2

end SampleFourCycleC2

/-! ### Section 3: Full Physical Mean Map `physMeanMap` and Bochner `C²` Differentiation -/

section PhysMeanMapC2

/-- **Full Physical Centered Mean Head Map `F_D(ξ)` on `effFactoryMeasure`:**
includes ALL failed branches and the all-`D` deterministic prefix (`J₀ = J = 1`, `θ = 1`, `sylvesterRef`),
centered at `nativeFourCycleTarget hl h 0` (Kill Criterion #11). -/
def physMeanMap {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ) (ξ : HsHead s (hSeq i)) :
    HsHead s (hSeq i) :=
  (∫ w, sampleFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
    ∂effFactoryMeasure hl c L i) -
  (HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0)

/-- Expected 1st Fréchet derivative `DF_D(ξ)` on `effFactoryMeasure`. -/
def physMeanMapDeriv1 {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ) (ξ : HsHead s (hSeq i)) :
    HsOp s (hSeq i) :=
  ∫ w, sampleFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
    ∂effFactoryMeasure hl c L i

/-- Expected 2nd Fréchet derivative `D²F_D(ξ)` on `effFactoryMeasure`. -/
def physMeanMapDeriv2 {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    (s : ℕ) (hSeq : ℕ → ℕ) (A_star G_star : ℝ) (i : ℕ) (ξ : HsHead s (hSeq i)) :
    HsHead s (hSeq i) →L[ℝ] HsOp s (hSeq i) :=
  ∫ w, sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ
    ∂effFactoryMeasure hl c L i

/-- **Exact 1st-Order Bochner Differentiation Under `effFactoryMeasure`:**
for every `ξ₀ ∈ Metric.ball 0 (chartFixedRadius A_star G_star)`,
`HasFDerivAt (physMeanMap ...) (physMeanMapDeriv1 ... ξ₀) ξ₀`. -/
theorem hasFDerivAt_physMeanMap {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ) {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star)
    {i : ℕ} (hN1 : 1 ≤ L.N i) {ξ₀ : HsHead s (hSeq i)}
    (hξ₀ : ξ₀ ∈ Metric.ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star)) :
    HasFDerivAt (physMeanMap (c := c) hl L s hSeq A_star G_star i)
      (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i ξ₀) ξ₀ := by
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) :=
    effFactoryMeasure_isProbability hl c L hN1
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨C_B, _, hCB⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_nn hA hG
  let r := chartFixedRadius A_star G_star
  let B : ℝ := C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
  have hmem : Metric.ball (0 : HsHead s (hSeq i)) r ∈ 𝓝 ξ₀ := Metric.isOpen_ball.mem_nhds hξ₀
  have hξ₀_le : ‖ξ₀‖ ≤ r := by
    have h1 := Metric.mem_ball.mp hξ₀; rw [dist_zero_right] at h1; exact h1.le
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := effFactoryMeasure hl c L i)
    (F := fun ξ w => sampleFourCycle hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
    (F' := fun ξ w => sampleFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
    (bound := fun _ => B) hmem
    (Eventually.of_forall fun ξ =>
      (sampleFourCycle_measurable hl _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ).aestronglyMeasurable)
    (Integrable.of_bound
      (sampleFourCycle_measurable hl _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ₀).aestronglyMeasurable
      B (ae_of_all _ fun w => (hCB hN1 _ _ _ _ _ _ (hSeq i) w hξ₀_le).1))
    (sampleFourCycleDeriv1_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ₀).aestronglyMeasurable
    (ae_of_all _ fun w ξ hξ => by
      have hle : ‖ξ‖ ≤ r := by have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
      exact (hCB hN1 _ _ _ _ _ _ (hSeq i) w hle).2.1)
    (integrable_const B)
    (ae_of_all _ fun w ξ _ =>
      hasFDerivAt_sampleFourCycle hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star w ξ)
  simpa [physMeanMap, physMeanMapDeriv1] using
    hint.sub (hasFDerivAt_const ((HsHead.toSubEquiv s (hSeq i)).symm (nativeFourCycleTarget hl (hSeq i) 0)) ξ₀)

/-- **Exact 2nd-Order Bochner Differentiation Under `effFactoryMeasure`:**
for every `ξ₀ ∈ Metric.ball 0 (chartFixedRadius A_star G_star)`,
`HasFDerivAt (physMeanMapDeriv1 ...) (physMeanMapDeriv2 ... ξ₀) ξ₀`. -/
theorem hasFDerivAt_physMeanMap_deriv {lam c : ℝ} (hl : 0 < lam) (L : ComplexLaboratory lam)
    {s : ℕ} (hs : 2 ≤ s) (hSeq : ℕ → ℕ) {A_star G_star : ℝ} (hA : 0 ≤ A_star) (hG : 0 ≤ G_star)
    {i : ℕ} (hN1 : 1 ≤ L.N i) {ξ₀ : HsHead s (hSeq i)}
    (hξ₀ : ξ₀ ∈ Metric.ball (0 : HsHead s (hSeq i)) (chartFixedRadius A_star G_star)) :
    HasFDerivAt (physMeanMapDeriv1 (c := c) hl L s hSeq A_star G_star i)
      (physMeanMapDeriv2 (c := c) hl L s hSeq A_star G_star i ξ₀) ξ₀ := by
  haveI : IsProbabilityMeasure (effFactoryMeasure hl c L i) :=
    effFactoryMeasure_isProbability hl c L hN1
  have hMbar_nn : 0 ≤ selectedMbar lam := le_trans zero_le_one (selectedMbar_ge_one lam)
  obtain ⟨C_B, _, hCB⟩ := sampleFourCycle_uniform_bounds hl hs hMbar_nn hA hG
  let r := chartFixedRadius A_star G_star
  let B : ℝ := C_B * ((hSeq i : ℝ) + 1) ^ (4 * s + 8)
  have hmem : Metric.ball (0 : HsHead s (hSeq i)) r ∈ 𝓝 ξ₀ := Metric.isOpen_ball.mem_nhds hξ₀
  have hξ₀_le : ‖ξ₀‖ ≤ r := by
    have h1 := Metric.mem_ball.mp hξ₀; rw [dist_zero_right] at h1; exact h1.le
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := effFactoryMeasure hl c L i)
    (F := fun ξ w => sampleFourCycleDeriv1 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
    (F' := fun ξ w => sampleFourCycleDeriv2 hl (effJ0_pos hl c L i) (effJ_pos hl c L i)
      (selectedMbar lam) (factoryHaarTol L.N i) (factoryOccTol L.N i)
      (effMeanCount hl c L i) (effQ0 hl c L i) s (hSeq i) A_star G_star w ξ)
    (bound := fun _ => B) hmem
    (Eventually.of_forall fun ξ =>
      (sampleFourCycleDeriv1_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ).aestronglyMeasurable)
    (Integrable.of_bound
      (sampleFourCycleDeriv1_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ₀).aestronglyMeasurable
      B (ae_of_all _ fun w => (hCB hN1 _ _ _ _ _ _ (hSeq i) w hξ₀_le).2.1))
    (sampleFourCycleDeriv2_measurable hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star ξ₀).aestronglyMeasurable
    (ae_of_all _ fun w ξ hξ => by
      have hle : ‖ξ‖ ≤ r := by have h1 := Metric.mem_ball.mp hξ; rw [dist_zero_right] at h1; exact h1.le
      exact (hCB hN1 _ _ _ _ _ _ (hSeq i) w hle).2.2)
    (integrable_const B)
    (ae_of_all _ fun w ξ _ =>
      hasFDerivAt_sampleFourCycleDeriv1 hl hN1 _ _ _ _ _ _ _ s (hSeq i) A_star G_star w ξ)

end PhysMeanMapC2

end SixBirdsBH.Replica.Gravitational.WallChart



