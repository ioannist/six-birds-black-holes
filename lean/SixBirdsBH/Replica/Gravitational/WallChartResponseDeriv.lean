import SixBirdsBH.Replica.Gravitational.WallChartResponseModel

/-!
# M4B.3 Derivative Model: Bilinear `k = 6` Model Form, Exact 15-Cactus Classification, 8-Term Cancellation, Diagonal Restoration, and Coarsening Excess (eq. (14a))

Establishes the exact finite-to-six-term algebraic decomposition of the geodesic derivative model
operator `modelDerivOp` on `HermCyclicHead h`:

1. **Section 1 (`modelGammaBilin`, `modelDerivForm`, `modelDerivOp`, `modelDerivHsOp`):**
   defines the exact bilinear `k = 6` geodesic form matching `measGamma` via polarization, the
   exact derivative form `modelDerivForm` matching `hasDerivAt_permChartMatrix_cellFourCycleObs`,
   and its Hermitian-cyclic operator `modelDerivOp : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h` and
   `HsOp s h` lift `modelDerivHsOp`.
2. **Section 2 (`cactusBlocks`, `cumulantProdFlat`, and Universal Flat-`κ₂` Reduction):**
   factors `cumulantProd` over the decidable list `cactusBlocks T` and controls replacing every
   degree-2 cumulant `κ₂(α, β) = 1 - δ_{α,β} n₀⁻²` by `1` uniformly across all singleton-free
   cacti (`O(n₀⁻²)`).
3. **Section 3 (Exact 15-Cactus Classification of `RootedCactus 6` and 8-Term Cancellation):**
   classifies all 15 singleton-free `T : RootedCactus 6` via `condNCCactusVal_div_J0_eq`, evaluates
   their `cactusBlocks` and `krewerasBlocks`, proves exact 8-term cancellation against
   `star(modelAMatFlat χ u v) * modelAMatFlat ξ u v` (and `u ≠ v` annihilation of `#4`), leaving
   the exact 6 surviving terms `I + A₁ + A₂ + B + OddA + OddB` on `u ≠ v`.
4. **Section 4 (Diagonal Restoration `u = v`, Flat-`κ₂` Operator Difference, and Coarsening Excess eq. (14a)):**
   restores the `u = v` diagonal at pure `E_fast` cost `O((h+1)^P (1 + ε_3^2 + ε_4^2 + ε_6)(δ_PM + J⁻¹ + n₀⁻²))`
   and instantiates `coarsening_pythagorean_excess` directly on `coarseCellSet hl hJ₀` (Kill Criterion #5).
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

/-! ### Section 1: `modelGammaBilin`, `modelDerivForm`, `modelDerivOp`, and Polarization -/

section ModelDerivDefs

/-- Exact bilinear `k = 6` geodesic model matrix for `measGamma Z_χ Z_ξ u v`:
on `u ≠ v ∧ 0 < p u ∧ 0 < p v`,
`16 * (p u * p v)⁻¹ * ∑ w t t' w', star (κ_χ u w' t' v) * κ_ξ u w t v * geodesicWordMean [u, w, t, v, t', w']`. -/
def modelGammaBilin {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) : ℂ :=
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  if u ≠ v ∧ 0 < p u ∧ 0 < p v then
    16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
    ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
      geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']
  else 0

theorem modelGammaBilin_diag {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelGammaBilin hl (D := D) hJ nCell m ξ ξ u v =
      modelGammaMat hl (D := D) hJ nCell m ξ u v := rfl

theorem cellDressedTensor_add {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (χ₁ χ₂ : HeadIdx4 h → ℂ) (u w t v : Fin J₀ × Fin J) :
    cellDressedTensor hl hJ (χ₁ + χ₂) u w t v =
      cellDressedTensor hl hJ χ₁ u w t v + cellDressedTensor hl hJ χ₂ u w t v := by
  unfold cellDressedTensor profileVal
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem cellDressedTensor_smul_real {lam : ℝ} (hl : 0 < lam) {J₀ J h : ℕ} (hJ : 0 < J)
    (r : ℝ) (χ : HeadIdx4 h → ℂ) (u w t v : Fin J₀ × Fin J) :
    cellDressedTensor hl hJ (r • χ) u w t v =
      (r : ℂ) * cellDressedTensor hl hJ χ u w t v := by
  unfold cellDressedTensor profileVal
  simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, Finset.mul_sum]
  ring

theorem modelAMat_add {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (ξ₁ ξ₂ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelAMat hl (D := D) hJ nCell m (ξ₁ + ξ₂) u v =
      modelAMat hl (D := D) hJ nCell m ξ₁ u v + modelAMat hl (D := D) hJ nCell m ξ₂ u v := by
  unfold modelAMat; dsimp only
  split_ifs
  · simp_rw [cellDressedTensor_add, add_mul, Finset.sum_add_distrib, mul_add]
  · simp

theorem modelAMat_smul_real {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (r : ℝ) (ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelAMat hl (D := D) hJ nCell m (r • ξ) u v =
      (r : ℂ) * modelAMat hl (D := D) hJ nCell m ξ u v := by
  unfold modelAMat; dsimp only
  split_ifs
  · simp_rw [cellDressedTensor_smul_real, mul_assoc, ← Finset.mul_sum]; ring
  · simp

theorem modelGammaBilin_addL {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (χ₁ χ₂ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelGammaBilin hl (D := D) hJ nCell m (χ₁ + χ₂) ξ u v =
      modelGammaBilin hl (D := D) hJ nCell m χ₁ ξ u v +
      modelGammaBilin hl (D := D) hJ nCell m χ₂ ξ u v := by
  unfold modelGammaBilin; dsimp only
  split_ifs
  · simp_rw [cellDressedTensor_add, star_add, add_mul, Finset.sum_add_distrib, mul_add]
  · simp

theorem modelGammaBilin_addR {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (χ ξ₁ ξ₂ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelGammaBilin hl (D := D) hJ nCell m χ (ξ₁ + ξ₂) u v =
      modelGammaBilin hl (D := D) hJ nCell m χ ξ₁ u v +
      modelGammaBilin hl (D := D) hJ nCell m χ ξ₂ u v := by
  unfold modelGammaBilin; dsimp only
  split_ifs
  · simp_rw [cellDressedTensor_add, mul_add, add_mul, Finset.sum_add_distrib, mul_add]
  · simp

theorem modelGammaBilin_smulL {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (r : ℝ) (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelGammaBilin hl (D := D) hJ nCell m (r • χ) ξ u v =
      (r : ℂ) * modelGammaBilin hl (D := D) hJ nCell m χ ξ u v := by
  unfold modelGammaBilin; dsimp only
  split_ifs
  · have hrew : ∀ w t t' w',
        star ((r : ℂ) * cellDressedTensor hl hJ χ u w' t' v) *
          cellDressedTensor hl hJ ξ u w t v *
          geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] =
        (r : ℂ) * (star (cellDressedTensor hl hJ χ u w' t' v) *
          cellDressedTensor hl hJ ξ u w t v *
          geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) := by
      intro _ _ _ _
      rw [StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
    simp_rw [cellDressedTensor_smul_real, hrew, ← Finset.mul_sum]; ring
  · simp

theorem modelGammaBilin_smulR {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (r : ℝ) (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    modelGammaBilin hl (D := D) hJ nCell m χ (r • ξ) u v =
      (r : ℂ) * modelGammaBilin hl (D := D) hJ nCell m χ ξ u v := by
  unfold modelGammaBilin; dsimp only
  split_ifs
  · have hrew : ∀ w t t' w',
        star (cellDressedTensor hl hJ χ u w' t' v) *
          ((r : ℂ) * cellDressedTensor hl hJ ξ u w t v) *
          geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w'] =
        (r : ℂ) * (star (cellDressedTensor hl hJ χ u w' t' v) *
          cellDressedTensor hl hJ ξ u w t v *
          geodesicWordMean (D / J₀) nCell m [.joint u, .joint w, .joint t, .joint v, .joint t', .joint w']) := by
      intro _ _ _ _; ring
    simp_rw [cellDressedTensor_smul_real, hrew, ← Finset.mul_sum]; ring
  · simp

/-- Exact polarization identity for the symmetrized real part of `modelGammaBilin`:
`2 * ((modelGammaBilin χ ξ u v).re + (modelGammaBilin ξ χ u v).re) = (modelGammaMat (χ + ξ) u v).re - (modelGammaMat (χ - ξ) u v).re`. -/
theorem modelGammaBilin_polarization_symm {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) :
    2 * ((modelGammaBilin hl (D := D) hJ nCell m χ ξ u v).re +
         (modelGammaBilin hl (D := D) hJ nCell m ξ χ u v).re) =
      (modelGammaMat hl (D := D) hJ nCell m (χ + ξ) u v).re -
      (modelGammaMat hl (D := D) hJ nCell m (χ - ξ) u v).re := by
  have hsub : χ - ξ = χ + (-1 : ℝ) • ξ := by ext k; simp [sub_eq_add_neg]
  have h1 : modelGammaMat hl (D := D) hJ nCell m (χ + ξ) u v =
      modelGammaBilin hl (D := D) hJ nCell m χ χ u v +
      modelGammaBilin hl (D := D) hJ nCell m χ ξ u v +
      modelGammaBilin hl (D := D) hJ nCell m ξ χ u v +
      modelGammaBilin hl (D := D) hJ nCell m ξ ξ u v := by
    rw [← modelGammaBilin_diag, modelGammaBilin_addL, modelGammaBilin_addR, modelGammaBilin_addR]; ring
  have h2 : modelGammaMat hl (D := D) hJ nCell m (χ - ξ) u v =
      modelGammaBilin hl (D := D) hJ nCell m χ χ u v -
      modelGammaBilin hl (D := D) hJ nCell m χ ξ u v -
      modelGammaBilin hl (D := D) hJ nCell m ξ χ u v +
      modelGammaBilin hl (D := D) hJ nCell m ξ ξ u v := by
    rw [hsub, ← modelGammaBilin_diag, modelGammaBilin_addL, modelGammaBilin_addR, modelGammaBilin_addR,
      modelGammaBilin_smulR, modelGammaBilin_smulL, modelGammaBilin_smulL, modelGammaBilin_smulR]
    push_cast; ring
  rw [h1, h2]
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- **Exact Geodesic Derivative Bilinear Form `modelDerivForm`:**
matches `hasDerivAt_permChartMatrix_cellFourCycleObs` with `measGamma` and `measA` replaced by
the exact geodesic model `modelGammaBilin` (symmetrized real part) and `modelAMat`. -/
def modelDerivForm {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (χ ξ : HeadIdx4 h → ℂ) : ℝ :=
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
    (p u * p v) * ((modelGammaBilin hl (D := D) hJ nCell m χ ξ u v).re -
      (star (modelAMat hl (D := D) hJ nCell m χ u v) *
       modelAMat hl (D := D) hJ nCell m ξ u v).re)

theorem modelDerivForm_addL {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (χ₁ χ₂ ξ : HeadIdx4 h → ℂ) :
    modelDerivForm hl (D := D) hJ nCell m (χ₁ + χ₂) ξ =
      modelDerivForm hl (D := D) hJ nCell m χ₁ ξ +
      modelDerivForm hl (D := D) hJ nCell m χ₂ ξ := by
  unfold modelDerivForm
  simp_rw [modelGammaBilin_addL, modelAMat_add, star_add, add_mul, Complex.add_re]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem modelDerivForm_addR {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (χ ξ₁ ξ₂ : HeadIdx4 h → ℂ) :
    modelDerivForm hl (D := D) hJ nCell m χ (ξ₁ + ξ₂) =
      modelDerivForm hl (D := D) hJ nCell m χ ξ₁ +
      modelDerivForm hl (D := D) hJ nCell m χ ξ₂ := by
  unfold modelDerivForm
  simp_rw [modelGammaBilin_addR, modelAMat_add, mul_add, Complex.add_re]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

theorem modelDerivForm_smulL {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (r : ℝ) (χ ξ : HeadIdx4 h → ℂ) :
    modelDerivForm hl (D := D) hJ nCell m (r • χ) ξ =
      r * modelDerivForm hl (D := D) hJ nCell m χ ξ := by
  unfold modelDerivForm
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [modelGammaBilin_smulL, modelAMat_smul_real, StarMul.star_mul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, mul_comm (star _), mul_assoc (r : ℂ),
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem modelDerivForm_smulR {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (r : ℝ) (χ ξ : HeadIdx4 h → ℂ) :
    modelDerivForm hl (D := D) hJ nCell m χ (r • ξ) =
      r * modelDerivForm hl (D := D) hJ nCell m χ ξ := by
  unfold modelDerivForm
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [modelGammaBilin_smulR, modelAMat_smul_real, mul_left_comm, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- Hermitian-cyclic linear operator `modelDerivOp : HermCyclicHead h →ₗ[ℝ] HermCyclicHead h`
representing `modelDerivForm`. -/
def modelDerivOp {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (h : ℕ) :
    HermCyclicHead h →ₗ[ℝ] HermCyclicHead h :=
  opOfBilin (modelDerivForm hl (D := D) hJ nCell m)
    (modelDerivForm_addR hl (D := D) hJ nCell m)
    (modelDerivForm_smulR hl (D := D) hJ nCell m)

/-- Continuous `HsOp s h` operator lift of `modelDerivOp`. -/
def modelDerivHsOp {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (s h : ℕ) : HsOp s h :=
  hsOpOfLinearMap (s := s) (modelDerivOp hl (D := D) hJ nCell m h)

theorem realInner4_modelDerivOp {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ) (h : ℕ)
    (χ ξ : HermCyclicHead h) :
    realInner4 χ.val (modelDerivOp hl (D := D) hJ nCell m h ξ).val =
      modelDerivForm hl (D := D) hJ nCell m χ.val ξ.val :=
  realInner4_opOfBilin _ (modelDerivForm_addL hl (D := D) hJ nCell m)
    (modelDerivForm_smulL hl (D := D) hJ nCell m)
    (modelDerivForm_addR hl (D := D) hJ nCell m)
    (modelDerivForm_smulR hl (D := D) hJ nCell m) χ ξ

end ModelDerivDefs

/-! ### Section 2: `cactusBlocks`, `cumulantProdFlat`, and Universal Flat-`κ₂` Reduction -/

section CactusBlocksAndFlat

/-- Decidable list of all cumulant blocks of `T : RootedCactus k`, in exact recursion order. -/
def cactusBlocks : {k : ℕ} → RootedCactus k → List (List (Fin k))
  | 0, RootedCactus.empty => []
  | _ + 1, RootedCactus.node V _ children =>
      (List.ofFn fun i : Fin V.card => outerIdx V i) ::
      (List.finRange V.card).flatMap fun s =>
        if 0 < gapLen V s then
          (cactusBlocks (children s)).map fun B => B.map (gapEmbed V s)
        else []

/-- Exact product of `normCumulantArray` over `cactusBlocks T`. -/
def cumulantListProd (J₀ : ℕ) (m : List (Fin J₀) → ℂ) {k : ℕ}
    (L : List (List (Fin k))) (αs : Fin k → Fin J₀) : ℂ :=
  (L.map fun B => normCumulantArray J₀ m B.length (fun i => αs (B.get i))).prod

/-- Flat-`κ₂` version of `cumulantProd`: every degree-2 block contributes `1` instead of `κ₂`. -/
def cumulantProdFlat (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    {k : ℕ} → RootedCactus k → (Fin k → Fin J₀) → ℂ
  | 0, RootedCactus.empty, _ => 1
  | _ + 1, RootedCactus.node V _ children, αs =>
      (if V.card = 2 then (1 : ℂ) else normCumulantArray J₀ m V.card (outerBlockLabels V αs)) *
      ∏ s : Fin V.card,
        if 0 < gapLen V s then
          cumulantProdFlat J₀ m (children s) (fun i => αs (gapEmbed V s i))
        else 1

/-- Flat-`κ₂` version of `cumulantListProd`. -/
def cumulantListProdFlat (J₀ : ℕ) (m : List (Fin J₀) → ℂ) {k : ℕ}
    (L : List (List (Fin k))) (αs : Fin k → Fin J₀) : ℂ :=
  (L.map fun B => if B.length = 2 then (1 : ℂ)
    else normCumulantArray J₀ m B.length (fun i => αs (B.get i))).prod

private theorem normCumulantArray_congr_len {J₀ a b : ℕ} (hab : a = b) (m : List (Fin J₀) → ℂ)
    (f₁ : Fin a → Fin J₀) (f₂ : Fin b → Fin J₀)
    (hf : ∀ i : Fin a, f₁ i = f₂ (i.cast hab)) :
    normCumulantArray J₀ m a f₁ = normCumulantArray J₀ m b f₂ := by
  subst hab; congr 1; funext i; exact hf i

private theorem list_prod_flatMap {α β : Type*} [Monoid β] (L : List α) (f : α → List β) :
    (L.flatMap f).prod = (L.map (fun a => (f a).prod)).prod := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem fin_prod_eq_list_prod_finRange {n : ℕ} {β : Type*} [CommMonoid β] (f : Fin n → β) :
    (∏ i : Fin n, f i) = ((List.finRange n).map f).prod := by
  rw [← List.prod_toFinset f (List.nodup_finRange n)]
  congr 1
  ext i
  simp

private theorem cactusNoSingletons_of_eq_zero {r : ℕ} (hr : r = 0) (c : RootedCactus r) :
    cactusNoSingletons c = true := by
  subst hr; cases c; rfl

theorem cumulantProd_eq_listProd (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    ∀ {k : ℕ} (T : RootedCactus k) (αs : Fin k → Fin J₀),
      cumulantProd J₀ m T αs = cumulantListProd J₀ m (cactusBlocks T) αs
  | 0, RootedCactus.empty, _ => by simp [cumulantProd, cumulantListProd, cactusBlocks]
  | k + 1, RootedCactus.node V h0 children, αs => by
      simp only [cumulantProd, cumulantListProd, cactusBlocks, List.map_cons, List.prod_cons,
        List.map_flatMap, list_prod_flatMap]
      congr 1
      · refine normCumulantArray_congr_len (List.length_ofFn).symm m _ _ fun i => ?_
        unfold outerBlockLabels; simp
      · rw [fin_prod_eq_list_prod_finRange]
        congr 1
        refine List.map_congr_left fun s _ => ?_
        split_ifs with hpos
        · rw [cumulantProd_eq_listProd J₀ m (children s), cumulantListProd, List.map_map]
          congr 1
          refine List.map_congr_left fun B _ => ?_
          dsimp only [Function.comp_def]
          refine normCumulantArray_congr_len (List.length_map _).symm m _ _ fun i => by simp
        · simp

theorem cumulantProdFlat_eq_listProdFlat (J₀ : ℕ) (m : List (Fin J₀) → ℂ) :
    ∀ {k : ℕ} (T : RootedCactus k) (αs : Fin k → Fin J₀),
      cumulantProdFlat J₀ m T αs = cumulantListProdFlat J₀ m (cactusBlocks T) αs
  | 0, RootedCactus.empty, _ => by simp [cumulantProdFlat, cumulantListProdFlat, cactusBlocks]
  | k + 1, RootedCactus.node V h0 children, αs => by
      simp only [cumulantProdFlat, cumulantListProdFlat, cactusBlocks, List.map_cons, List.prod_cons,
        List.map_flatMap, list_prod_flatMap]
      congr 1
      · simp only [List.length_ofFn]
        split_ifs with h2
        · rfl
        · refine normCumulantArray_congr_len (List.length_ofFn).symm m _ _ fun i => ?_
          unfold outerBlockLabels; simp
      · rw [fin_prod_eq_list_prod_finRange]
        congr 1
        refine List.map_congr_left fun s _ => ?_
        split_ifs with hpos
        · rw [cumulantProdFlat_eq_listProdFlat J₀ m (children s), cumulantListProdFlat, List.map_map]
          congr 1
          refine List.map_congr_left fun B _ => ?_
          dsimp only [Function.comp_def]
          simp only [List.length_map]
          split_ifs with h2
          · rfl
          · refine normCumulantArray_congr_len (List.length_map _).symm m _ _ fun i => by simp
        · simp

/-- If `κ₁ = 0` and `cactusNoSingletons T = false`, then `cumulantProd = 0` and `cumulantProdFlat = 0`. -/
theorem cumulantProd_eq_zero_of_singleton {J₀ : ℕ} (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0) :
    ∀ {k : ℕ} (T : RootedCactus k) (αs : Fin k → Fin J₀),
      cactusNoSingletons T = false →
      cumulantProd J₀ m T αs = 0 ∧ cumulantProdFlat J₀ m T αs = 0
  | 0, RootedCactus.empty, _, h => by simp [cactusNoSingletons] at h
  | k + 1, RootedCactus.node V h0 children, αs, h => by
      simp only [cactusNoSingletons, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le,
        List.all_eq_false, List.mem_finRange, true_and] at h
      rcases h with hlt | ⟨s, hs⟩
      · have hcard1 : V.card = 1 := by
          have hp : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩; omega
        have hz : normCumulantArray J₀ m V.card (outerBlockLabels V αs) = 0 := by
          rw [normCumulantArray_congr_len hcard1 m _ (fun i => outerBlockLabels V αs (i.cast hcard1.symm))
            (fun i => by simp)]
          exact hm1 _
        constructor
        · simp [cumulantProd, hz]
        · simp [cumulantProdFlat, hcard1, hz]
      · have hpos : 0 < gapLen V s := by
          cases hg : gapLen V s with
          | zero =>
            exfalso
            have hch := cactusNoSingletons_of_eq_zero hg (children s)
            exact hs hch
          | succ g => omega
        have hs_false : cactusNoSingletons (children s) = false := Bool.eq_false_iff.mpr hs
        have ih := cumulantProd_eq_zero_of_singleton m hm1 (children s) (fun i => αs (gapEmbed V s i)) hs_false
        constructor
        · change normCumulantArray J₀ m V.card (outerBlockLabels V αs) *
            (∏ t : Fin V.card, if 0 < gapLen V t then
              cumulantProd J₀ m (children t) (fun i => αs (gapEmbed V t i)) else 1) = 0
          rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [if_pos hpos, ih.1]), mul_zero]
        · change (if V.card = 2 then (1 : ℂ) else normCumulantArray J₀ m V.card (outerBlockLabels V αs)) *
            (∏ t : Fin V.card, if 0 < gapLen V t then
              cumulantProdFlat J₀ m (children t) (fun i => αs (gapEmbed V t i)) else 1) = 0
          rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [if_pos hpos, ih.2]), mul_zero]

/-- Universal flat-`κ₂` perturbation bound across ANY `T : RootedCactus k` when
`∀ α, ‖κ₂ α - 1‖ ≤ e`, `∀ α, ‖κ₂ α‖ ≤ M`, and every block of size `≠ 2` has `‖κ_r‖ ≤ M` (`1 ≤ M`):
`‖cumulantProd T αs - cumulantProdFlat T αs‖ ≤ (cactusBlocks T).length * e * M ^ (cactusBlocks T).length`. -/
theorem cumulantProd_sub_flat_le {J₀ k : ℕ} (m : List (Fin J₀) → ℂ)
    {e M : ℝ} (he0 : 0 ≤ e) (hM1 : 1 ≤ M)
    (h2 : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 α - 1‖ ≤ e)
    (h2_le : ∀ α : Fin 2 → Fin J₀, ‖normCumulantArray J₀ m 2 α‖ ≤ M)
    (hge : ∀ r : ℕ, r ≠ 2 → r ≤ k → ∀ α : Fin r → Fin J₀, ‖normCumulantArray J₀ m r α‖ ≤ M)
    (T : RootedCactus k) (hBlen : ∀ B ∈ cactusBlocks T, B.length ≤ k)
    (αs : Fin k → Fin J₀) :
    ‖cumulantProd J₀ m T αs - cumulantProdFlat J₀ m T αs‖ ≤
      ((cactusBlocks T).length : ℝ) * e * M ^ (cactusBlocks T).length := by
  rw [cumulantProd_eq_listProd, cumulantProdFlat_eq_listProdFlat]
  unfold cumulantListProd cumulantListProdFlat
  have hM0 : 0 ≤ M := by linarith
  have hlist : ∀ (L : List (List (Fin k))), (∀ B ∈ L, B.length ≤ k) →
      ‖(L.map fun B => normCumulantArray J₀ m B.length (fun i => αs (B.get i))).prod -
       (L.map fun B => if B.length = 2 then (1 : ℂ) else normCumulantArray J₀ m B.length (fun i => αs (B.get i))).prod‖ ≤
        (L.length : ℝ) * e * M ^ L.length ∧
      ‖(L.map fun B => normCumulantArray J₀ m B.length (fun i => αs (B.get i))).prod‖ ≤ M ^ L.length ∧
      ‖(L.map fun B => if B.length = 2 then (1 : ℂ) else normCumulantArray J₀ m B.length (fun i => αs (B.get i))).prod‖ ≤ M ^ L.length := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons B tl ih =>
      intro hlen
      obtain ⟨ih_diff, ih_a, ih_b⟩ := ih fun B' hB' => hlen B' (List.mem_cons_of_mem B hB')
      have hB_le : B.length ≤ k := hlen B List.mem_cons_self
      let a : ℂ := normCumulantArray J₀ m B.length (fun i => αs (B.get i))
      let b : ℂ := if B.length = 2 then (1 : ℂ) else a
      have ha_le : ‖a‖ ≤ M := by
        by_cases h2B : B.length = 2
        · dsimp only [a]
          rw [normCumulantArray_congr_len h2B m _ (fun i => αs (B.get (i.cast h2B.symm))) (fun i => by simp)]
          exact h2_le _
        · exact hge B.length h2B hB_le _
      have hb_le : ‖b‖ ≤ M := by
        dsimp only [b]; split_ifs
        · simpa using hM1
        · exact ha_le
      have hab_le : ‖a - b‖ ≤ e := by
        dsimp only [b]; split_ifs with h2B
        · dsimp only [a]
          rw [normCumulantArray_congr_len h2B m _ (fun i => αs (B.get (i.cast h2B.symm))) (fun i => by simp)]
          exact h2 _
        · simp [he0]
      let Pa : ℂ := (tl.map fun B' => normCumulantArray J₀ m B'.length (fun i => αs (B'.get i))).prod
      let Pb : ℂ := (tl.map fun B' => if B'.length = 2 then (1 : ℂ) else normCumulantArray J₀ m B'.length (fun i => αs (B'.get i))).prod
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · have hsplit : a * Pa - b * Pb = (a - b) * Pa + b * (Pa - Pb) := by ring
        change ‖a * Pa - b * Pb‖ ≤ _
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h1 : ‖a - b‖ * ‖Pa‖ ≤ e * M ^ tl.length :=
          mul_le_mul hab_le ih_a (norm_nonneg _) he0
        have h1' : e * M ^ tl.length ≤ e * (M ^ tl.length * M) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hM0 _) hM1) he0
        have h2' : ‖b‖ * ‖Pa - Pb‖ ≤ M * ((tl.length : ℝ) * e * M ^ tl.length) :=
          mul_le_mul hb_le ih_diff (norm_nonneg _) hM0
        linarith
      · change ‖a * Pa‖ ≤ M ^ tl.length * M
        rw [norm_mul, mul_comm (M ^ tl.length)]
        exact mul_le_mul ha_le ih_a (norm_nonneg _) hM0
      · change ‖b * Pb‖ ≤ M ^ tl.length * M
        rw [norm_mul, mul_comm (M ^ tl.length)]
        exact mul_le_mul hb_le ih_b (norm_nonneg _) hM0
  exact (hlist (cactusBlocks T) hBlen).1

theorem cactusBlocks_length_le :
    ∀ {k : ℕ} (T : RootedCactus k) (B : List (Fin k)), B ∈ cactusBlocks T → B.length ≤ k
  | 0, RootedCactus.empty, _, hB => by simp [cactusBlocks] at hB
  | k + 1, RootedCactus.node V h0 children, B, hB => by
      simp only [cactusBlocks, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hB
      rcases hB with rfl | ⟨s, hs⟩
      · rw [List.length_ofFn]
        simpa [Fintype.card_fin] using Finset.card_le_univ V
      · split_ifs at hs with hpos
        · simp only [List.mem_map] at hs
          obtain ⟨B', hB', rfl⟩ := hs
          rw [List.length_map]
          have h1 := cactusBlocks_length_le (children s) B' hB'
          have h2 := gapLen_lt V s
          omega
        · simp at hs

end CactusBlocksAndFlat

/-! ### Section 3: Exact 15-Cactus Classification of `RootedCactus 6` and 8-Term Algebraic Cancellation -/

section FifteenCacti

/-- Helper: unique `RootedCactus 0` equality. -/
private theorem rootedCactus_zero_eq {r : ℕ} (hr : r = 0) (a b : RootedCactus r) : a = b := by
  subst hr; cases a; cases b; rfl

private theorem cactusNoSingletons_of_eq_one {r : ℕ} (hr : r = 1) (c : RootedCactus r) :
    cactusNoSingletons c = false := by
  subst hr
  cases c with | node U h0U _ =>
  have hU : U = Finset.univ := by
    ext x; fin_cases x; simp only [Finset.mem_univ, iff_true]; exact h0U
  subst hU; simp [cactusNoSingletons]

/-- If `x ∉ W` is isolated (both `x - 1` and `x + 1` — or `k + 1` — lie in `W`), then some gap of `W`
has length `1`. This lets us classify singleton-free outer blocks on `Fin 3, Fin 4, Fin 6` by pure
`Finset` `decide` with zero `Finset.sort` reduction! -/
private theorem exists_gapLen_eq_one_of_isolated {k : ℕ} (W : Finset (Fin (k + 1)))
    (x : Fin (k + 1)) (hx : x ∉ W) (hxpos : 0 < x.val)
    (hprev : (⟨x.val - 1, by omega⟩ : Fin (k + 1)) ∈ W)
    (hnext : if hlt : x.val + 1 < k + 1 then (⟨x.val + 1, hlt⟩ : Fin (k + 1)) ∈ W else True) :
    ∃ s : Fin W.card, gapLen W s = 1 := by
  let a : Fin (k + 1) := ⟨x.val - 1, by omega⟩
  have ha_mem : a ∈ outerSorted W := (Finset.mem_sort (· ≤ ·)).mpr hprev
  obtain ⟨i, hi, hai⟩ := List.mem_iff_getElem.mp ha_mem
  let s : Fin W.card := ⟨i, by rw [← outerSorted_length W]; exact hi⟩
  have hs_eq : outerIdx W s = a := by
    unfold outerIdx; simpa [s, List.get_eq_getElem] using hai
  refine ⟨s, ?_⟩
  unfold gapLen gapEnd gapStart
  rw [hs_eq]
  have hmem_of_idx : ∀ t : Fin W.card, outerIdx W t ∈ W := fun t =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  have hex_idx : ∀ y : Fin (k + 1), y ∈ W → ∃ t : Fin W.card, outerIdx W t = y := fun y hy => by
    obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
    exact ⟨⟨j, by rw [← outerSorted_length W]; exact hj⟩, by unfold outerIdx; simpa [List.get_eq_getElem] using hyj⟩
  split_ifs with hs1
  · let b := outerIdx W ⟨s.val + 1, hs1⟩
    have hab : a < b := by
      rw [← hs_eq]; exact outerIdx_strictMono W (show s < ⟨s.val + 1, hs1⟩ from Nat.lt_succ_self s.val)
    have hbx : b ≠ x := fun h => hx (h ▸ hmem_of_idx ⟨s.val + 1, hs1⟩)
    have hge : x.val + 1 ≤ b.val := by
      have h1 : x.val - 1 < b.val := hab
      have h2 : b.val ≠ x.val := fun h => hbx (Fin.ext h)
      omega
    have hlt : x.val + 1 < k + 1 := lt_of_le_of_lt hge b.isLt
    rw [dif_pos hlt] at hnext
    obtain ⟨t, ht⟩ := hex_idx ⟨x.val + 1, hlt⟩ hnext
    have hst : s < t := by
      by_contra hle; push_neg at hle
      have hle' : outerIdx W t ≤ outerIdx W s := (outerIdx_strictMono W).monotone hle
      rw [ht, hs_eq] at hle'
      change x.val + 1 ≤ x.val - 1 at hle'; omega
    have hs1_le : (⟨s.val + 1, hs1⟩ : Fin W.card) ≤ t := Nat.succ_le_of_lt hst
    have hle_b : b ≤ outerIdx W t := (outerIdx_strictMono W).monotone hs1_le
    rw [ht] at hle_b
    change b.val ≤ x.val + 1 at hle_b
    change b.val - (x.val - 1) - 1 = 1
    omega
  · by_cases hlt : x.val + 1 < k + 1
    · rw [dif_pos hlt] at hnext
      obtain ⟨t, ht⟩ := hex_idx ⟨x.val + 1, hlt⟩ hnext
      have ht_le : t ≤ s := by
        have := t.isLt; exact show t.val ≤ s.val by omega
      have hle' : outerIdx W t ≤ outerIdx W s := (outerIdx_strictMono W).monotone ht_le
      rw [ht, hs_eq] at hle'
      change x.val + 1 ≤ x.val - 1 at hle'; omega
    · change (k + 1) - (x.val - 1) - 1 = 1
      have := x.isLt; omega

/-- Helper: exact `outerSorted` for the 14 explicit outer blocks on `Fin 3, Fin 4, Fin 6`. -/
private theorem outerSorted_fin3_univ : outerSorted (Finset.univ : Finset (Fin 3)) = [0, 1, 2] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin4_01 : outerSorted ({0, 1} : Finset (Fin 4)) = [0, 1] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin4_03 : outerSorted ({0, 3} : Finset (Fin 4)) = [0, 3] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin4_univ : outerSorted (Finset.univ : Finset (Fin 4)) = [0, 1, 2, 3] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_01 : outerSorted ({0, 1} : Finset (Fin 6)) = [0, 1] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_012 : outerSorted ({0, 1, 2} : Finset (Fin 6)) = [0, 1, 2] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_03 : outerSorted ({0, 3} : Finset (Fin 6)) = [0, 3] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_0123 : outerSorted ({0, 1, 2, 3} : Finset (Fin 6)) = [0, 1, 2, 3] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_05 : outerSorted ({0, 5} : Finset (Fin 6)) = [0, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_015 : outerSorted ({0, 1, 5} : Finset (Fin 6)) = [0, 1, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_0125 : outerSorted ({0, 1, 2, 5} : Finset (Fin 6)) = [0, 1, 2, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_045 : outerSorted ({0, 4, 5} : Finset (Fin 6)) = [0, 4, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_0145 : outerSorted ({0, 1, 4, 5} : Finset (Fin 6)) = [0, 1, 4, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_0345 : outerSorted ({0, 3, 4, 5} : Finset (Fin 6)) = [0, 3, 4, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)
private theorem outerSorted_fin6_univ : outerSorted (Finset.univ : Finset (Fin 6)) = [0, 1, 2, 3, 4, 5] :=
  outerSorted_eq_of_sorted _ _ (by decide) (by intro x; fin_cases x <;> decide)

/-- Helper: prove `gapLen V s = g` from `outerSorted V = L` for a specific index `s`. -/
private theorem gapLen_of_sorted_at {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) (s : Fin V.card) (g : ℕ)
    (hs : s.val < L.length)
    (hval : (if hnext : s.val + 1 < L.length then L[s.val + 1].val else k) - L[s.val].val - 1 = g) :
    gapLen V s = g := by
  rw [gapLen_eq_of_sorted hL s hs]; exact hval

private theorem gapLen_of_sorted_all_zero {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L)
    (hval : ∀ i : Fin L.length,
      (if hnext : i.val + 1 < L.length then L[i.val + 1].val else k) - L[i.val].val - 1 = 0)
    (s : Fin V.card) : gapLen V s = 0 := by
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  have hs : s.val < L.length := by have := s.isLt; omega
  rw [gapLen_eq_of_sorted hL s hs]
  exact hval ⟨s.val, hs⟩

private theorem gapLen_of_sorted_other_zero {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) (s₀ : Fin V.card)
    (hval : ∀ i : Fin L.length, i.val ≠ s₀.val →
      (if hnext : i.val + 1 < L.length then L[i.val + 1].val else k) - L[i.val].val - 1 = 0)
    (s : Fin V.card) (hne : s ≠ s₀) : gapLen V s = 0 := by
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  have hs : s.val < L.length := by have := s.isLt; omega
  rw [gapLen_eq_of_sorted hL s hs]
  exact hval ⟨s.val, hs⟩ (fun h => hne (Fin.ext h))

/-- Unique singleton-free `RootedCactus 2`. -/
theorem cactus2_noSingletons_unique (c : RootedCactus 2) (hc : cactusNoSingletons c = true) :
    c = cactus2_full := by
  cases c with | node W h0W chW =>
  simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hWeq : W = Finset.univ := by
    ext x; fin_cases x
    · simp only [Finset.mem_univ, iff_true]; exact h0W
    · simp only [Finset.mem_univ, iff_true]
      by_contra h1
      have hW0 : W = {0} := by ext y; fin_cases y <;> simp_all
      subst hW0; exact absurd hc.1 (by decide)
  subst hWeq
  exact congrArg (RootedCactus.node Finset.univ h0W) (funext fun s =>
    rootedCactus_zero_eq (gapLen_univ_fin2 s) _ _)

/-- Unique singleton-free `RootedCactus 3` (all-3 outer block). -/
def cactus3_full : RootedCactus 3 :=
  RootedCactus.node Finset.univ (Finset.mem_univ _) fun s =>
    RootedCactus.empty.cast (gapLen_of_sorted_all_zero outerSorted_fin3_univ (by decide) s).symm

theorem cactus3_noSingletons_unique (c : RootedCactus 3) (hc : cactusNoSingletons c = true) :
    c = cactus3_full := by
  have hvalid : ∀ W : Finset (Fin 3), (0 : Fin 3) ∈ W → 2 ≤ W.card →
      (∀ x : Fin 3, x ∉ W → 0 < x.val → (⟨x.val - 1, by omega⟩ : Fin 3) ∈ W →
        (if hlt : x.val + 1 < 3 then (⟨x.val + 1, hlt⟩ : Fin 3) ∈ W else True) → False) →
      W = Finset.univ := by decide
  cases c with | node W h0W chW =>
  simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hc
  have hnogap1 : ∀ s : Fin W.card, gapLen W s ≠ 1 := fun s hg1 => by
    have hch := hc.2 s
    rw [cactusNoSingletons_of_eq_one hg1 (chW s)] at hch; simp at hch
  have hWeq : W = Finset.univ := hvalid W h0W hc.1 fun x hx hxpos hprev hnext => by
    obtain ⟨s, hs⟩ := exists_gapLen_eq_one_of_isolated W x hx hxpos hprev hnext
    exact hnogap1 s hs
  subst hWeq
  exact congrArg (RootedCactus.node Finset.univ h0W) (funext fun s =>
    rootedCactus_zero_eq (gapLen_of_sorted_all_zero outerSorted_fin3_univ (by decide) s) _ _)

/-- The 3 explicit singleton-free `RootedCactus 4` values (`P1`, `P2`, `C4`). -/
private theorem gapLen_fin4_01_0 : gapLen ({0, 1} : Finset (Fin 4)) ⟨0, by decide⟩ = 0 :=
  gapLen_of_sorted_at outerSorted_fin4_01 ⟨0, by decide⟩ 0 (by decide) (by decide)
private theorem gapLen_fin4_01_1 : gapLen ({0, 1} : Finset (Fin 4)) ⟨1, by decide⟩ = 2 :=
  gapLen_of_sorted_at outerSorted_fin4_01 ⟨1, by decide⟩ 2 (by decide) (by decide)
private theorem gapLen_fin4_03_0 : gapLen ({0, 3} : Finset (Fin 4)) ⟨0, by decide⟩ = 2 :=
  gapLen_of_sorted_at outerSorted_fin4_03 ⟨0, by decide⟩ 2 (by decide) (by decide)
private theorem gapLen_fin4_03_1 : gapLen ({0, 3} : Finset (Fin 4)) ⟨1, by decide⟩ = 0 :=
  gapLen_of_sorted_at outerSorted_fin4_03 ⟨1, by decide⟩ 0 (by decide) (by decide)

def cactus4_P1 : RootedCactus 4 :=
  RootedCactus.node ({0, 1} : Finset (Fin 4)) (by decide) fun s =>
    if hs : s.val = 0 then
      RootedCactus.empty.cast (by
        have hseq : s = ⟨0, by decide⟩ := Fin.ext hs; rw [hseq]; exact gapLen_fin4_01_0.symm)
    else
      cactus2_full.cast (by
        have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
        have hlt : s.val < 2 := lt_of_lt_of_eq s.isLt hcard
        have hseq : s = ⟨1, by decide⟩ := Fin.ext (show s.val = 1 by omega)
        rw [hseq]; exact gapLen_fin4_01_1.symm)

def cactus4_P2 : RootedCactus 4 :=
  RootedCactus.node ({0, 3} : Finset (Fin 4)) (by decide) fun s =>
    if hs : s.val = 0 then
      cactus2_full.cast (by
        have hseq : s = ⟨0, by decide⟩ := Fin.ext hs; rw [hseq]; exact gapLen_fin4_03_0.symm)
    else
      RootedCactus.empty.cast (by
        have hcard : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
        have hlt : s.val < 2 := lt_of_lt_of_eq s.isLt hcard
        have hseq : s = ⟨1, by decide⟩ := Fin.ext (show s.val = 1 by omega)
        rw [hseq]; exact gapLen_fin4_03_1.symm)

def cactus4_C4 : RootedCactus 4 :=
  RootedCactus.node Finset.univ (Finset.mem_univ _) fun s =>
    RootedCactus.empty.cast (gapLen_of_sorted_all_zero outerSorted_fin4_univ (by decide) s).symm

theorem cactus4_noSingletons_cases (c : RootedCactus 4) (hc : cactusNoSingletons c = true) :
    c = cactus4_P1 ∨ c = cactus4_P2 ∨ c = cactus4_C4 := by
  have hvalid : ∀ W : Finset (Fin 4), (0 : Fin 4) ∈ W → 2 ≤ W.card →
      (∀ x : Fin 4, x ∉ W → 0 < x.val → (⟨x.val - 1, by omega⟩ : Fin 4) ∈ W →
        (if hlt : x.val + 1 < 4 then (⟨x.val + 1, hlt⟩ : Fin 4) ∈ W else True) → False) →
      W = ({0, 1} : Finset (Fin 4)) ∨ W = ({0, 3} : Finset (Fin 4)) ∨ W = Finset.univ := by decide
  cases c with | node W h0W chW =>
  simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hc
  have hnogap1 : ∀ s : Fin W.card, gapLen W s ≠ 1 := fun s hg1 => by
    have hch := hc.2 s
    rw [cactusNoSingletons_of_eq_one hg1 (chW s)] at hch; simp at hch
  have haux2 : ∀ {r : ℕ} (hr : r = 2) (a : RootedCactus r), cactusNoSingletons a = true →
      a = cactus2_full.cast hr.symm := fun hr a ha => by subst hr; exact cactus2_noSingletons_unique a ha
  rcases hvalid W h0W hc.1 (fun x hx hxpos hprev hnext => by
      obtain ⟨s, hs⟩ := exists_gapLen_eq_one_of_isolated W x hx hxpos hprev hnext
      exact hnogap1 s hs) with hW | hW | hW
  · left; subst hW
    exact congrArg (RootedCactus.node ({0, 1} : Finset (Fin 4)) h0W) (funext fun s => by
      by_cases hs : s.val = 0
      · rw [dif_pos hs]; have hseq : s = ⟨0, by decide⟩ := Fin.ext hs
        exact rootedCactus_zero_eq (by rw [hseq]; exact gapLen_fin4_01_0) _ _
      · rw [dif_neg hs]; have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
        have hlt : s.val < 2 := lt_of_lt_of_eq s.isLt hcard
        have hseq : s = ⟨1, by decide⟩ := Fin.ext (show s.val = 1 by omega)
        exact haux2 (by rw [hseq]; exact gapLen_fin4_01_1) _ (hc.2 s))
  · right; left; subst hW
    exact congrArg (RootedCactus.node ({0, 3} : Finset (Fin 4)) h0W) (funext fun s => by
      by_cases hs : s.val = 0
      · rw [dif_pos hs]; have hseq : s = ⟨0, by decide⟩ := Fin.ext hs
        exact haux2 (by rw [hseq]; exact gapLen_fin4_03_0) _ (hc.2 s)
      · rw [dif_neg hs]; have hcard : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
        have hlt : s.val < 2 := lt_of_lt_of_eq s.isLt hcard
        have hseq : s = ⟨1, by decide⟩ := Fin.ext (show s.val = 1 by omega)
        exact rootedCactus_zero_eq (by rw [hseq]; exact gapLen_fin4_03_1) _ _)
  · right; right; subst hW
    exact congrArg (RootedCactus.node Finset.univ h0W) (funext fun s =>
      rootedCactus_zero_eq (gapLen_of_sorted_all_zero outerSorted_fin4_univ (by decide) s) _ _)

/-- Helper constructor for a `RootedCactus 6` with outer block `V` where at most one gap `s₀` has
a nontrivial child `child : RootedCactus g` (and all other gaps have length 0). -/
private def mkCactus6One (V : Finset (Fin 6)) (h0 : (0 : Fin 6) ∈ V) {g : ℕ}
    (s₀ : Fin V.card) (hg : gapLen V s₀ = g)
    (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
    (child : RootedCactus g) : RootedCactus 6 :=
  RootedCactus.node V h0 fun s =>
    if hs : s = s₀ then child.cast (by rw [hs, hg])
    else RootedCactus.empty.cast (hother s hs).symm

/-- Exact gap-length lemmas for the 11 valid outer blocks in `Fin 6`. -/
private theorem gapLen_fin6_01_1 : gapLen ({0, 1} : Finset (Fin 6)) ⟨1, by decide⟩ = 4 :=
  gapLen_of_sorted_at outerSorted_fin6_01 ⟨1, by decide⟩ 4 (by decide) (by decide)
private theorem gapLen_fin6_01_other (s : Fin ({0, 1} : Finset (Fin 6)).card) (hs : s ≠ ⟨1, by decide⟩) :
    gapLen ({0, 1} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_01 ⟨1, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_012_2 : gapLen ({0, 1, 2} : Finset (Fin 6)) ⟨2, by decide⟩ = 3 :=
  gapLen_of_sorted_at outerSorted_fin6_012 ⟨2, by decide⟩ 3 (by decide) (by decide)
private theorem gapLen_fin6_012_other (s : Fin ({0, 1, 2} : Finset (Fin 6)).card) (hs : s ≠ ⟨2, by decide⟩) :
    gapLen ({0, 1, 2} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_012 ⟨2, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_03_all (s : Fin ({0, 3} : Finset (Fin 6)).card) :
    gapLen ({0, 3} : Finset (Fin 6)) s = 2 := by
  have hcard : ({0, 3} : Finset (Fin 6)).card = 2 := by decide
  have hs : s.val < 2 := by have := s.isLt; omega
  rw [gapLen_eq_of_sorted outerSorted_fin6_03 s hs]
  have : s.val = 0 ∨ s.val = 1 := by omega
  rcases this with h | h <;> simp [h]

private theorem gapLen_fin6_0123_3 : gapLen ({0, 1, 2, 3} : Finset (Fin 6)) ⟨3, by decide⟩ = 2 :=
  gapLen_of_sorted_at outerSorted_fin6_0123 ⟨3, by decide⟩ 2 (by decide) (by decide)
private theorem gapLen_fin6_0123_other (s : Fin ({0, 1, 2, 3} : Finset (Fin 6)).card) (hs : s ≠ ⟨3, by decide⟩) :
    gapLen ({0, 1, 2, 3} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_0123 ⟨3, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_05_0 : gapLen ({0, 5} : Finset (Fin 6)) ⟨0, by decide⟩ = 4 :=
  gapLen_of_sorted_at outerSorted_fin6_05 ⟨0, by decide⟩ 4 (by decide) (by decide)
private theorem gapLen_fin6_05_other (s : Fin ({0, 5} : Finset (Fin 6)).card) (hs : s ≠ ⟨0, by decide⟩) :
    gapLen ({0, 5} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_05 ⟨0, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_015_1 : gapLen ({0, 1, 5} : Finset (Fin 6)) ⟨1, by decide⟩ = 3 :=
  gapLen_of_sorted_at outerSorted_fin6_015 ⟨1, by decide⟩ 3 (by decide) (by decide)
private theorem gapLen_fin6_015_other (s : Fin ({0, 1, 5} : Finset (Fin 6)).card) (hs : s ≠ ⟨1, by decide⟩) :
    gapLen ({0, 1, 5} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_015 ⟨1, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_0125_2 : gapLen ({0, 1, 2, 5} : Finset (Fin 6)) ⟨2, by decide⟩ = 2 :=
  gapLen_of_sorted_at outerSorted_fin6_0125 ⟨2, by decide⟩ 2 (by decide) (by decide)
private theorem gapLen_fin6_0125_other (s : Fin ({0, 1, 2, 5} : Finset (Fin 6)).card) (hs : s ≠ ⟨2, by decide⟩) :
    gapLen ({0, 1, 2, 5} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_0125 ⟨2, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_045_0 : gapLen ({0, 4, 5} : Finset (Fin 6)) ⟨0, by decide⟩ = 3 :=
  gapLen_of_sorted_at outerSorted_fin6_045 ⟨0, by decide⟩ 3 (by decide) (by decide)
private theorem gapLen_fin6_045_other (s : Fin ({0, 4, 5} : Finset (Fin 6)).card) (hs : s ≠ ⟨0, by decide⟩) :
    gapLen ({0, 4, 5} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_045 ⟨0, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_0145_1 : gapLen ({0, 1, 4, 5} : Finset (Fin 6)) ⟨1, by decide⟩ = 2 :=
  gapLen_of_sorted_at outerSorted_fin6_0145 ⟨1, by decide⟩ 2 (by decide) (by decide)
private theorem gapLen_fin6_0145_other (s : Fin ({0, 1, 4, 5} : Finset (Fin 6)).card) (hs : s ≠ ⟨1, by decide⟩) :
    gapLen ({0, 1, 4, 5} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_0145 ⟨1, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_0345_0 : gapLen ({0, 3, 4, 5} : Finset (Fin 6)) ⟨0, by decide⟩ = 2 :=
  gapLen_of_sorted_at outerSorted_fin6_0345 ⟨0, by decide⟩ 2 (by decide) (by decide)
private theorem gapLen_fin6_0345_other (s : Fin ({0, 3, 4, 5} : Finset (Fin 6)).card) (hs : s ≠ ⟨0, by decide⟩) :
    gapLen ({0, 3, 4, 5} : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin6_0345 ⟨0, by decide⟩ (by decide) s hs

private theorem gapLen_fin6_univ_all (s : Fin (Finset.univ : Finset (Fin 6)).card) :
    gapLen (Finset.univ : Finset (Fin 6)) s = 0 :=
  gapLen_of_sorted_all_zero outerSorted_fin6_univ (by decide) s

/-- The 15 explicit singleton-free `RootedCactus 6` elements (in exact order `6.1`–`6.15`). -/
def T6_01 : RootedCactus 6 :=
  mkCactus6One {0, 1} (by decide) ⟨1, by decide⟩ gapLen_fin6_01_1 gapLen_fin6_01_other cactus4_P1
def T6_02 : RootedCactus 6 :=
  mkCactus6One {0, 1} (by decide) ⟨1, by decide⟩ gapLen_fin6_01_1 gapLen_fin6_01_other cactus4_P2
def T6_03 : RootedCactus 6 :=
  mkCactus6One {0, 1} (by decide) ⟨1, by decide⟩ gapLen_fin6_01_1 gapLen_fin6_01_other cactus4_C4
def T6_04 : RootedCactus 6 :=
  mkCactus6One {0, 1, 2} (by decide) ⟨2, by decide⟩ gapLen_fin6_012_2 gapLen_fin6_012_other cactus3_full
def T6_05 : RootedCactus 6 :=
  RootedCactus.node ({0, 3} : Finset (Fin 6)) (by decide) fun s =>
    cactus2_full.cast (gapLen_fin6_03_all s).symm
def T6_06 : RootedCactus 6 :=
  mkCactus6One {0, 1, 2, 3} (by decide) ⟨3, by decide⟩ gapLen_fin6_0123_3 gapLen_fin6_0123_other cactus2_full
def T6_07 : RootedCactus 6 :=
  mkCactus6One {0, 5} (by decide) ⟨0, by decide⟩ gapLen_fin6_05_0 gapLen_fin6_05_other cactus4_P1
def T6_08 : RootedCactus 6 :=
  mkCactus6One {0, 5} (by decide) ⟨0, by decide⟩ gapLen_fin6_05_0 gapLen_fin6_05_other cactus4_P2
def T6_09 : RootedCactus 6 :=
  mkCactus6One {0, 5} (by decide) ⟨0, by decide⟩ gapLen_fin6_05_0 gapLen_fin6_05_other cactus4_C4
def T6_10 : RootedCactus 6 :=
  mkCactus6One {0, 1, 5} (by decide) ⟨1, by decide⟩ gapLen_fin6_015_1 gapLen_fin6_015_other cactus3_full
def T6_11 : RootedCactus 6 :=
  mkCactus6One {0, 1, 2, 5} (by decide) ⟨2, by decide⟩ gapLen_fin6_0125_2 gapLen_fin6_0125_other cactus2_full
def T6_12 : RootedCactus 6 :=
  mkCactus6One {0, 4, 5} (by decide) ⟨0, by decide⟩ gapLen_fin6_045_0 gapLen_fin6_045_other cactus3_full
def T6_13 : RootedCactus 6 :=
  mkCactus6One {0, 1, 4, 5} (by decide) ⟨1, by decide⟩ gapLen_fin6_0145_1 gapLen_fin6_0145_other cactus2_full
def T6_14 : RootedCactus 6 :=
  mkCactus6One {0, 3, 4, 5} (by decide) ⟨0, by decide⟩ gapLen_fin6_0345_0 gapLen_fin6_0345_other cactus2_full
def T6_15 : RootedCactus 6 :=
  RootedCactus.node Finset.univ (Finset.mem_univ _) fun s =>
    RootedCactus.empty.cast (gapLen_fin6_univ_all s).symm

/-- The complete list of all 15 singleton-free `RootedCactus 6` elements. -/
def cactus6List : List (RootedCactus 6) :=
  [T6_01, T6_02, T6_03, T6_04, T6_05, T6_06, T6_07, T6_08, T6_09, T6_10, T6_11, T6_12, T6_13, T6_14, T6_15]

/-- Exact `cactusBlocks` and `krewerasBlocks` evaluation helpers (zero `Finset.sort` reduction!). -/
private theorem cactusBlocks_cast {a b : ℕ} (h : a = b) (T : RootedCactus a) :
    cactusBlocks (T.cast h) = (cactusBlocks T).map (List.map (Fin.cast h)) := by
  subst h; simp [RootedCactus.cast]

private theorem rightSpineSet_cast {a b : ℕ} (h : a = b) (T : RootedCactus a) :
    rightSpineSet (T.cast h) = (rightSpineSet T).image (Fin.cast h) := by
  subst h; simp [RootedCactus.cast]

private theorem krewerasBlocksCore_cast {a b : ℕ} (h : a = b) (T : RootedCactus a) :
    krewerasBlocksCore (T.cast h) = (krewerasBlocksCore T).map (Finset.image (Fin.cast h)) := by
  subst h
  change krewerasBlocksCore T = (krewerasBlocksCore T).map (Finset.image (Fin.cast rfl))
  symm
  exact List.map_id'' (fun B => by ext x; simp) _

private theorem outerIdx_list_of_sorted {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) :
    (List.ofFn fun i : Fin V.card => outerIdx V i) = L := by
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  refine List.ext_getElem (by simp [hcard]) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn]
  exact outerIdx_eq_of_sorted hL ⟨i, by omega⟩ h2

private theorem cactusBlocks_all_zero {k : ℕ} {V : Finset (Fin (k + 1))} {L : List (Fin (k + 1))}
    (hL : outerSorted V = L) (h0 : (0 : Fin (k + 1)) ∈ V)
    (hzero : ∀ s : Fin V.card, gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s)) :
    cactusBlocks (RootedCactus.node V h0 ch) = [L] := by
  have hnil : ((List.finRange V.card).flatMap fun s =>
      if 0 < gapLen V s then (cactusBlocks (ch s)).map fun B => B.map (gapEmbed V s) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro s _; rw [if_neg (by rw [hzero s]; omega)]
  change (List.ofFn fun i : Fin V.card => outerIdx V i) :: _ = [L]
  rw [outerIdx_list_of_sorted hL, hnil]

private theorem rightSpineSet_all_zero {k : ℕ} {V : Finset (Fin (k + 1))}
    (h0 : (0 : Fin (k + 1)) ∈ V) (hzero : ∀ s : Fin V.card, gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s)) :
    rightSpineSet (RootedCactus.node V h0 ch) = {0} := by
  simp only [rightSpineSet, hzero, lt_self_iff_false, ↓reduceIte]; rfl

private theorem krewerasBlocksCore_all_zero {k : ℕ} {V : Finset (Fin (k + 1))} {L : List (Fin (k + 1))}
    (hL : outerSorted V = L) (h0 : (0 : Fin (k + 1)) ∈ V)
    (hzero : ∀ s : Fin V.card, gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s)) :
    krewerasBlocksCore (RootedCactus.node V h0 ch) = (L.tail).map fun x => ({x} : Finset (Fin (k + 1))) := by
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  have hposV : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  simp only [krewerasBlocksCore, hzero, lt_self_iff_false, ↓reduceIte, List.append_nil]
  have hLlen : 0 < L.length := by omega
  have herase : (List.finRange V.card).erase ⟨V.card - 1, Nat.sub_lt hposV Nat.one_pos⟩ =
      List.ofFn fun i : Fin (V.card - 1) => (⟨i.val, by omega⟩ : Fin V.card) := by
    have h1 : List.finRange V.card =
        (List.ofFn fun i : Fin (V.card - 1) => (⟨i.val, by omega⟩ : Fin V.card)) ++
        [⟨V.card - 1, Nat.sub_lt hposV Nat.one_pos⟩] := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      by_cases hlt : j < V.card - 1
      · simp [List.getElem_append_left, hlt]
      · have hj : j = V.card - 1 := by simp at hj1; omega
        subst hj; simp [List.getElem_append_right]
    rw [h1, List.erase_append_right]
    · simp
    · intro hmem; simp only [List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      have := congrArg Fin.val hi; dsimp at this; omega
  rw [herase]
  have hflat : ((List.ofFn fun i : Fin (V.card - 1) => (⟨i.val, by omega⟩ : Fin V.card)).flatMap fun s =>
        if hs : s.val + 1 < V.card then [({outerIdx V ⟨s.val + 1, hs⟩} : Finset (Fin (k + 1)))] else []) =
      List.ofFn fun i : Fin (V.card - 1) =>
        ({outerIdx V ⟨i.val + 1, by omega⟩} : Finset (Fin (k + 1))) := by
    have : ∀ (n : ℕ) (f : Fin n → Finset (Fin (k + 1))),
        ((List.ofFn fun i : Fin n => [f i]).flatten) = List.ofFn f := fun n f => by
      induction n with
      | zero => simp
      | succ m ih => simp [List.ofFn_succ, ih]
    rw [List.flatMap_def, List.map_ofFn]
    have hfn : ((fun s : Fin V.card =>
        if hs : s.val + 1 < V.card then [({outerIdx V ⟨s.val + 1, hs⟩} : Finset (Fin (k + 1)))] else []) ∘
        fun i : Fin (V.card - 1) => (⟨i.val, by omega⟩ : Fin V.card)) =
        fun i : Fin (V.card - 1) => [({outerIdx V ⟨i.val + 1, by omega⟩} : Finset (Fin (k + 1)))] := by
      funext i; dsimp only [Function.comp_def]; rw [dif_pos (by omega)]
    rw [hfn, this]
  rw [hflat]
  refine List.ext_getElem (by simp [hcard]) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_tail]
  have hi_lt : i < V.card - 1 := by simpa [List.length_ofFn] using h1
  congr 1
  exact outerIdx_eq_of_sorted hL ⟨i + 1, by omega⟩ (by omega)

/-- Exact `cactusBlocks` and `krewerasBlocks` for `cactus2_full` and `cactus3_full`. -/
theorem cactusBlocks_cactus2_full : cactusBlocks cactus2_full = [[0, 1]] :=
  cactusBlocks_all_zero outerSorted_univ_fin2 (Finset.mem_univ _) gapLen_univ_fin2 _
theorem rightSpineSet_cactus2_full : rightSpineSet cactus2_full = {0} :=
  rightSpineSet_all_zero (Finset.mem_univ _) gapLen_univ_fin2 _
theorem krewerasBlocksCore_cactus2_full : krewerasBlocksCore cactus2_full = [{1}] := by
  rw [cactus2_full, krewerasBlocksCore_all_zero outerSorted_univ_fin2 (Finset.mem_univ _) gapLen_univ_fin2]; rfl

theorem cactusBlocks_cactus3_full : cactusBlocks cactus3_full = [[0, 1, 2]] :=
  cactusBlocks_all_zero outerSorted_fin3_univ (Finset.mem_univ _)
    (gapLen_of_sorted_all_zero outerSorted_fin3_univ (by decide)) _
theorem rightSpineSet_cactus3_full : rightSpineSet cactus3_full = {0} :=
  rightSpineSet_all_zero (Finset.mem_univ _) (gapLen_of_sorted_all_zero outerSorted_fin3_univ (by decide)) _
theorem krewerasBlocksCore_cactus3_full : krewerasBlocksCore cactus3_full = [{1}, {2}] := by
  rw [cactus3_full, krewerasBlocksCore_all_zero outerSorted_fin3_univ (Finset.mem_univ _)
    (gapLen_of_sorted_all_zero outerSorted_fin3_univ (by decide))]; rfl

/-- Universal evaluation of `cactusBlocks`, `rightSpineSet`, `krewerasBlocksCore`, `krewerasBlocks`
for ANY one-child node `node V h0 (if s = s₀ then child.cast _ else empty.cast _)`. -/
private theorem fin_lt_of_sorted {k : ℕ} {V : Finset (Fin k)} {L : List (Fin k)}
    (hL : outerSorted V = L) (s : Fin V.card) : s.val < L.length := by
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  exact hcard ▸ s.isLt

private theorem cactusBlocks_one_child {k g : ℕ} {V : Finset (Fin (k + 1))} {L : List (Fin (k + 1))}
    (hL : outerSorted V = L) (h0 : (0 : Fin (k + 1)) ∈ V) (s₀ : Fin V.card)
    (hg : gapLen V s₀ = g) (hgpos : 0 < g)
    (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (child : RootedCactus g) (hch : ch s₀ = child.cast hg.symm) :
    let off : ℕ := (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val + 1
    let emb : Fin g → Fin (k + 1) := fun i => ⟨off + i.val, by
      have h1 := i.isLt; have h2 := gapEnd_le V s₀
      have h3 : gapStart V s₀ = (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val :=
        gapStart_eq_of_sorted hL s₀ (fin_lt_of_sorted hL s₀)
      unfold gapLen at hg; omega⟩
    cactusBlocks (RootedCactus.node V h0 ch) =
      L :: (cactusBlocks child).map fun B => B.map emb := by
  intro off emb
  have hs₀L : s₀.val < L.length := fin_lt_of_sorted hL s₀
  have hemb : ∀ i : Fin g, gapEmbed V s₀ (i.cast hg.symm) = emb i := fun i => by
    apply Fin.ext; simp only [gapEmbed, emb, off, Fin.val_cast]
    rw [outerIdx_eq_of_sorted hL s₀ hs₀L]
  simp only [cactusBlocks, outerIdx_list_of_sorted hL]
  congr 1
  have hsingle : ∀ (M : List (Fin V.card)) (f : Fin V.card → List (List (Fin (k + 1)))),
      M.Nodup → s₀ ∈ M → (∀ s ∈ M, s ≠ s₀ → f s = []) → M.flatMap f = f s₀ := fun M f hnd hmem h0f => by
    induction M with
    | nil => simp at hmem
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      by_cases ha : a = s₀
      · subst ha
        have htl : tl.flatMap f = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro s hs; exact h0f s (List.mem_cons_of_mem _ hs) (fun h => hnd.1 (h ▸ hs))
        rw [htl, List.append_nil]
      · rw [h0f a List.mem_cons_self ha, List.nil_append]
        exact ih hnd.2 (by rcases List.mem_cons.mp hmem with rfl | h; exact (ha rfl).elim; exact h)
          (fun s hs => h0f s (List.mem_cons_of_mem _ hs))
  rw [hsingle (List.finRange V.card) _ (List.nodup_finRange V.card) (List.mem_finRange s₀) (fun s _ hs => by
    rw [if_neg (by rw [hother s hs]; omega)])]
  rw [if_pos (by omega), hch, cactusBlocks_cast, List.map_map]
  refine List.map_congr_left fun B _ => ?_
  dsimp only [Function.comp_def]; rw [List.map_map]
  exact List.map_congr_left fun i _ => hemb i

private theorem rightSpineSet_one_child {k g : ℕ} {V : Finset (Fin (k + 1))} {L : List (Fin (k + 1))}
    (hL : outerSorted V = L) (h0 : (0 : Fin (k + 1)) ∈ V) (s₀ : Fin V.card)
    (hg : gapLen V s₀ = g) (hgpos : 0 < g)
    (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (child : RootedCactus g) (hch : ch s₀ = child.cast hg.symm) :
    let off : ℕ := (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val + 1
    let emb : Fin g → Fin (k + 1) := fun i => ⟨off + i.val, by
      have h1 := i.isLt; have h2 := gapEnd_le V s₀
      have h3 : gapStart V s₀ = (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val :=
        gapStart_eq_of_sorted hL s₀ (fin_lt_of_sorted hL s₀)
      unfold gapLen at hg; omega⟩
    rightSpineSet (RootedCactus.node V h0 ch) =
      if s₀.val + 1 = L.length then insert 0 ((rightSpineSet child).image emb) else {0} := by
  intro off emb
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  have hs₀L : s₀.val < L.length := fin_lt_of_sorted hL s₀
  have hemb : ∀ i : Fin g, gapEmbed V s₀ (i.cast hg.symm) = emb i := fun i => by
    apply Fin.ext; simp only [gapEmbed, emb, off, Fin.val_cast]
    rw [outerIdx_eq_of_sorted hL s₀ hs₀L]
  simp only [rightSpineSet]
  have hposV : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hposV Nat.one_pos⟩
  by_cases hlast : s₀.val + 1 = L.length
  · have hseq : sLast = s₀ := Fin.ext (by dsimp [sLast]; omega)
    rw [if_pos hlast]
    change (if 0 < gapLen V sLast then insert 0 ((rightSpineSet (ch sLast)).image (gapEmbed V sLast)) else {0}) = _
    rw [hseq, if_pos (by omega), hch, rightSpineSet_cast, Finset.image_image]
    congr 1; ext x; simp only [Finset.mem_image, Function.comp_def, hemb]
  · have hne : sLast ≠ s₀ := fun h => hlast (by have := congrArg Fin.val h; dsimp [sLast] at this; omega)
    rw [if_neg hlast]
    change (if 0 < gapLen V sLast then insert 0 ((rightSpineSet (ch sLast)).image (gapEmbed V sLast)) else {0}) = {0}
    rw [if_neg (by rw [hother sLast hne]; omega)]

private theorem krewerasBlocksCore_one_child {k g : ℕ} {V : Finset (Fin (k + 1))} {L : List (Fin (k + 1))}
    (hL : outerSorted V = L) (h0 : (0 : Fin (k + 1)) ∈ V) (s₀ : Fin V.card)
    (hg : gapLen V s₀ = g) (hgpos : 0 < g)
    (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
    (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s))
    (child : RootedCactus g) (hch : ch s₀ = child.cast hg.symm) :
    let off : ℕ := (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val + 1
    let emb : Fin g → Fin (k + 1) := fun i => ⟨off + i.val, by
      have h1 := i.isLt; have h2 := gapEnd_le V s₀
      have h3 : gapStart V s₀ = (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val :=
        gapStart_eq_of_sorted hL s₀ (fin_lt_of_sorted hL s₀)
      unfold gapLen at hg; omega⟩
    krewerasBlocksCore (RootedCactus.node V h0 ch) =
      ((List.finRange (L.length - 1)).flatMap fun i =>
        let idxR : Fin (k + 1) := L[i.val + 1]'(by have := i.isLt; omega)
        if i.val = s₀.val then
          ((krewerasBlocksCore child).map fun B => B.image emb) ++
          [(rightSpineSet child).image emb ∪ {idxR}]
        else [{idxR}]) ++
      (if s₀.val + 1 = L.length then
        (krewerasBlocksCore child).map fun B => B.image emb
      else []) := by
  intro off emb
  have hcard : V.card = L.length := by rw [← outerSorted_length V, hL]
  have hs₀L : s₀.val < L.length := fin_lt_of_sorted hL s₀
  have hposV : 0 < V.card := Finset.card_pos.mpr ⟨_, h0⟩
  have hemb : ∀ i : Fin g, gapEmbed V s₀ (i.cast hg.symm) = emb i := fun i => by
    apply Fin.ext; simp only [gapEmbed, emb, off, Fin.val_cast]
    rw [outerIdx_eq_of_sorted hL s₀ hs₀L]
  let sLast : Fin V.card := ⟨V.card - 1, Nat.sub_lt hposV Nat.one_pos⟩
  have herase : (List.finRange V.card).erase sLast =
      (List.finRange (L.length - 1)).map fun i => (⟨i.val, by have := i.isLt; omega⟩ : Fin V.card) := by
    have h1 : List.finRange V.card =
        ((List.finRange (L.length - 1)).map fun i => (⟨i.val, by have := i.isLt; omega⟩ : Fin V.card)) ++ [sLast] := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      by_cases hlt : j < L.length - 1
      · simp [List.getElem_append_left, hlt]
      · have hj : j = L.length - 1 := by simp at hj1; omega
        subst hj; simp [List.getElem_append_right, sLast, hcard]
    rw [h1, List.erase_append_right]
    · simp
    · intro hmem; simp only [List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨i, hi⟩ := hmem
      have := congrArg Fin.val hi; dsimp [sLast] at this; have := i.isLt; omega
  change (((List.finRange V.card).erase sLast).flatMap _) ++ _ = _
  rw [herase, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i _ => ?_
    dsimp only [Function.comp_def]
    have hltV : i.val + 1 < V.card := by have := i.isLt; omega
    rw [dif_pos hltV]
    have hidx : outerIdx V ⟨i.val + 1, hltV⟩ = L[i.val + 1]'(by have := i.isLt; omega) :=
      outerIdx_eq_of_sorted hL ⟨i.val + 1, hltV⟩ (by have := i.isLt; omega)
    rw [hidx]
    by_cases his : i.val = s₀.val
    · have hseq : (⟨i.val, by have := i.isLt; omega⟩ : Fin V.card) = s₀ := Fin.ext his
      rw [if_pos his, hseq, if_pos (by omega), hch, krewerasBlocksCore_cast, rightSpineSet_cast,
        List.map_map, Finset.image_image]
      congr 1
      · refine List.map_congr_left fun B _ => ?_
        dsimp only [Function.comp_def]; rw [Finset.image_image]
        ext x; simp only [Finset.mem_image, Function.comp_def, hemb]
      · congr 1; congr 1; ext x; simp only [Finset.mem_image, Function.comp_def, hemb]
    · have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin V.card) ≠ s₀ := fun h => his (congrArg Fin.val h)
      rw [if_neg his, if_neg (by rw [hother _ hne]; omega)]
  · change (if 0 < gapLen V sLast then (krewerasBlocksCore (ch sLast)).map fun B => B.image (gapEmbed V sLast) else []) = _
    by_cases hlast : s₀.val + 1 = L.length
    · have hseq : sLast = s₀ := Fin.ext (by dsimp [sLast]; omega)
      rw [if_pos hlast, hseq, if_pos (by omega), hch, krewerasBlocksCore_cast, List.map_map]
      refine List.map_congr_left fun B _ => ?_
      dsimp only [Function.comp_def]; rw [Finset.image_image]
      ext x; simp only [Finset.mem_image, Function.comp_def, hemb]
    · have hne : sLast ≠ s₀ := fun h => hlast (by have := congrArg Fin.val h; dsimp [sLast] at this; omega)
      rw [if_neg hlast, if_neg (by rw [hother sLast hne]; omega)]

/-- Exported `cactusBlocks`, `rightSpineSet`, `krewerasBlocksCore`, `krewerasBlocks` for `cactus4_*`. -/
private theorem gapLen_fin4_01_other (s : Fin ({0, 1} : Finset (Fin 4)).card) (hs : s ≠ ⟨1, by decide⟩) :
    gapLen ({0, 1} : Finset (Fin 4)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin4_01 ⟨1, by decide⟩ (by decide) s hs

private theorem gapLen_fin4_03_other (s : Fin ({0, 3} : Finset (Fin 4)).card) (hs : s ≠ ⟨0, by decide⟩) :
    gapLen ({0, 3} : Finset (Fin 4)) s = 0 :=
  gapLen_of_sorted_other_zero outerSorted_fin4_03 ⟨0, by decide⟩ (by decide) s hs

theorem cactusBlocks_cactus4_P1 : cactusBlocks cactus4_P1 = [[0, 1], [2, 3]] := by
  rw [cactus4_P1]
  refine (cactusBlocks_one_child outerSorted_fin4_01 (by decide) ⟨1, by decide⟩ gapLen_fin4_01_1 (by norm_num)
    gapLen_fin4_01_other _ cactus2_full (by dsimp only; rw [dif_neg (by decide)])).trans ?_
  rw [cactusBlocks_cactus2_full]; decide

theorem rightSpineSet_cactus4_P1 : rightSpineSet cactus4_P1 = {0, 2} := by
  rw [cactus4_P1]
  refine (rightSpineSet_one_child outerSorted_fin4_01 (by decide) ⟨1, by decide⟩ gapLen_fin4_01_1 (by norm_num)
    gapLen_fin4_01_other _ cactus2_full (by dsimp only; rw [dif_neg (by decide)])).trans ?_
  rw [rightSpineSet_cactus2_full]; decide

theorem krewerasBlocksCore_cactus4_P1 : krewerasBlocksCore cactus4_P1 = [{1}, {3}] := by
  rw [cactus4_P1]
  refine (krewerasBlocksCore_one_child outerSorted_fin4_01 (by decide) ⟨1, by decide⟩ gapLen_fin4_01_1 (by norm_num)
    gapLen_fin4_01_other _ cactus2_full (by dsimp only; rw [dif_neg (by decide)])).trans ?_
  rw [krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full]; decide

theorem krewerasBlocks_cactus4_P1 : krewerasBlocks cactus4_P1 = [{1}, {3}, {0, 2}] := by
  simp [krewerasBlocks, krewerasBlocksCore_cactus4_P1, rightSpineSet_cactus4_P1]

theorem cactusBlocks_cactus4_P2 : cactusBlocks cactus4_P2 = [[0, 3], [1, 2]] := by
  rw [cactus4_P2]
  refine (cactusBlocks_one_child outerSorted_fin4_03 (by decide) ⟨0, by decide⟩ gapLen_fin4_03_0 (by norm_num)
    gapLen_fin4_03_other _ cactus2_full (by dsimp only; rw [dif_pos rfl])).trans ?_
  rw [cactusBlocks_cactus2_full]; decide

theorem rightSpineSet_cactus4_P2 : rightSpineSet cactus4_P2 = {0} := by
  rw [cactus4_P2]
  refine (rightSpineSet_one_child outerSorted_fin4_03 (by decide) ⟨0, by decide⟩ gapLen_fin4_03_0 (by norm_num)
    gapLen_fin4_03_other _ cactus2_full (by dsimp only; rw [dif_pos rfl])).trans ?_
  rw [rightSpineSet_cactus2_full]; decide

theorem krewerasBlocksCore_cactus4_P2 : krewerasBlocksCore cactus4_P2 = [{2}, {3, 1}] := by
  rw [cactus4_P2]
  refine (krewerasBlocksCore_one_child outerSorted_fin4_03 (by decide) ⟨0, by decide⟩ gapLen_fin4_03_0 (by norm_num)
    gapLen_fin4_03_other _ cactus2_full (by dsimp only; rw [dif_pos rfl])).trans ?_
  rw [krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full]; decide

theorem krewerasBlocks_cactus4_P2 : krewerasBlocks cactus4_P2 = [{2}, {3, 1}, {0}] := by
  simp [krewerasBlocks, krewerasBlocksCore_cactus4_P2, rightSpineSet_cactus4_P2]

theorem cactusBlocks_cactus4_C4 : cactusBlocks cactus4_C4 = [[0, 1, 2, 3]] :=
  cactusBlocks_all_zero outerSorted_fin4_univ (Finset.mem_univ _)
    (gapLen_of_sorted_all_zero outerSorted_fin4_univ (by decide)) _

theorem rightSpineSet_cactus4_C4 : rightSpineSet cactus4_C4 = {0} :=
  rightSpineSet_all_zero (Finset.mem_univ _) (gapLen_of_sorted_all_zero outerSorted_fin4_univ (by decide)) _

theorem krewerasBlocksCore_cactus4_C4 : krewerasBlocksCore cactus4_C4 = [{1}, {2}, {3}] := by
  rw [cactus4_C4, krewerasBlocksCore_all_zero outerSorted_fin4_univ (Finset.mem_univ _)
    (gapLen_of_sorted_all_zero outerSorted_fin4_univ (by decide))]; rfl

theorem krewerasBlocks_cactus4_C4 : krewerasBlocks cactus4_C4 = [{1}, {2}, {3}, {0}] := by
  simp [krewerasBlocks, krewerasBlocksCore_cactus4_C4, rightSpineSet_cactus4_C4]

/-- Exported `cactusBlocks` and `krewerasBlocks` for all 15 `T6_01 .. T6_15`! -/
private theorem cactusBlocks_mkCactus6One {V : Finset (Fin 6)} {L : List (Fin 6)}
    (hL : outerSorted V = L) (h0 : (0 : Fin 6) ∈ V) {g : ℕ}
    (s₀ : Fin V.card) (hg : gapLen V s₀ = g) (hgpos : 0 < g)
    (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
    (child : RootedCactus g) :
    let off : ℕ := (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val + 1
    let emb : Fin g → Fin 6 := fun i => ⟨off + i.val, by
      have h1 := i.isLt; have h2 := gapEnd_le V s₀
      have h3 : gapStart V s₀ = (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val :=
        gapStart_eq_of_sorted hL s₀ (fin_lt_of_sorted hL s₀)
      unfold gapLen at hg; omega⟩
    cactusBlocks (mkCactus6One V h0 s₀ hg hother child) =
      L :: (cactusBlocks child).map fun B => B.map emb :=
  cactusBlocks_one_child hL h0 s₀ hg hgpos hother _ child (by simp [mkCactus6One])

private theorem krewerasBlocks_mkCactus6One {V : Finset (Fin 6)} {L : List (Fin 6)}
    (hL : outerSorted V = L) (h0 : (0 : Fin 6) ∈ V) {g : ℕ}
    (s₀ : Fin V.card) (hg : gapLen V s₀ = g) (hgpos : 0 < g)
    (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
    (child : RootedCactus g) :
    let off : ℕ := (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val + 1
    let emb : Fin g → Fin 6 := fun i => ⟨off + i.val, by
      have h1 := i.isLt; have h2 := gapEnd_le V s₀
      have h3 : gapStart V s₀ = (L[s₀.val]'(fin_lt_of_sorted hL s₀)).val :=
        gapStart_eq_of_sorted hL s₀ (fin_lt_of_sorted hL s₀)
      unfold gapLen at hg; omega⟩
    krewerasBlocks (mkCactus6One V h0 s₀ hg hother child) =
      (((List.finRange (L.length - 1)).flatMap fun i =>
        let idxR : Fin 6 := L[i.val + 1]'(by have := i.isLt; omega)
        if i.val = s₀.val then
          ((krewerasBlocksCore child).map fun B => B.image emb) ++
          [(rightSpineSet child).image emb ∪ {idxR}]
        else [{idxR}]) ++
      (if s₀.val + 1 = L.length then
        (krewerasBlocksCore child).map fun B => B.image emb
      else [])) ++
      [if s₀.val + 1 = L.length then insert 0 ((rightSpineSet child).image emb) else {0}] := by
  change krewerasBlocksCore (mkCactus6One V h0 s₀ hg hother child) ++
    [rightSpineSet (mkCactus6One V h0 s₀ hg hother child)] = _
  rw [mkCactus6One, krewerasBlocksCore_one_child hL h0 s₀ hg hgpos hother _ child (by simp),
    rightSpineSet_one_child hL h0 s₀ hg hgpos hother _ child (by simp)]

theorem cactusBlocks_T6_01 : cactusBlocks T6_01 = [[0, 1], [2, 3], [4, 5]] := by
  rw [T6_01, cactusBlocks_mkCactus6One outerSorted_fin6_01 _ _ _ (by norm_num), cactusBlocks_cactus4_P1]; decide
theorem krewerasBlocks_T6_01 : krewerasBlocks T6_01 = [{1}, {3}, {5}, {0, 2, 4}] := by
  rw [T6_01, krewerasBlocks_mkCactus6One outerSorted_fin6_01 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus4_P1, rightSpineSet_cactus4_P1]; decide

theorem cactusBlocks_T6_02 : cactusBlocks T6_02 = [[0, 1], [2, 5], [3, 4]] := by
  rw [T6_02, cactusBlocks_mkCactus6One outerSorted_fin6_01 _ _ _ (by norm_num), cactusBlocks_cactus4_P2]; decide
theorem krewerasBlocks_T6_02 : krewerasBlocks T6_02 = [{1}, {4}, {3, 5}, {0, 2}] := by
  rw [T6_02, krewerasBlocks_mkCactus6One outerSorted_fin6_01 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus4_P2, rightSpineSet_cactus4_P2]; decide

theorem cactusBlocks_T6_03 : cactusBlocks T6_03 = [[0, 1], [2, 3, 4, 5]] := by
  rw [T6_03, cactusBlocks_mkCactus6One outerSorted_fin6_01 _ _ _ (by norm_num), cactusBlocks_cactus4_C4]; decide
theorem krewerasBlocks_T6_03 : krewerasBlocks T6_03 = [{1}, {3}, {4}, {5}, {0, 2}] := by
  rw [T6_03, krewerasBlocks_mkCactus6One outerSorted_fin6_01 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus4_C4, rightSpineSet_cactus4_C4]; decide

theorem cactusBlocks_T6_04 : cactusBlocks T6_04 = [[0, 1, 2], [3, 4, 5]] := by
  rw [T6_04, cactusBlocks_mkCactus6One outerSorted_fin6_012 _ _ _ (by norm_num), cactusBlocks_cactus3_full]; decide
theorem krewerasBlocks_T6_04 : krewerasBlocks T6_04 = [{1}, {2}, {4}, {5}, {0, 3}] := by
  rw [T6_04, krewerasBlocks_mkCactus6One outerSorted_fin6_012 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus3_full, rightSpineSet_cactus3_full]; decide

theorem cactusBlocks_T6_05 : cactusBlocks T6_05 = [[0, 3], [1, 2], [4, 5]] := by
  have hcard : ({0, 3} : Finset (Fin 6)).card = 2 := by decide
  have he0 : ∀ i : Fin 2, gapEmbed ({0, 3} : Finset (Fin 6)) ⟨0, by decide⟩ (i.cast (gapLen_fin6_03_all _).symm) =
      ⟨1 + i.val, by omega⟩ := fun i => by
    apply Fin.ext; simp only [gapEmbed, Fin.val_cast]
    rw [outerIdx_eq_of_sorted outerSorted_fin6_03 ⟨0, by decide⟩ (by decide)]; simp
  have he1 : ∀ i : Fin 2, gapEmbed ({0, 3} : Finset (Fin 6)) ⟨1, by decide⟩ (i.cast (gapLen_fin6_03_all _).symm) =
      ⟨4 + i.val, by omega⟩ := fun i => by
    apply Fin.ext; simp only [gapEmbed, Fin.val_cast]
    rw [outerIdx_eq_of_sorted outerSorted_fin6_03 ⟨1, by decide⟩ (by decide)]; simp
  have hfr : List.finRange ({0, 3} : Finset (Fin 6)).card = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
    refine List.ext_getElem (by simp [hcard]) fun j hj1 hj2 => ?_
    have hj : j = 0 ∨ j = 1 := by simp [hcard] at hj1; omega
    rcases hj with rfl | rfl <;> rfl
  simp only [T6_05, cactusBlocks, outerIdx_list_of_sorted outerSorted_fin6_03, hfr,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, gapLen_fin6_03_all, Nat.reduceLT, ↓reduceIte,
    cactusBlocks_cast, cactusBlocks_cactus2_full, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_def, he0, he1]; decide

theorem krewerasBlocks_T6_05 : krewerasBlocks T6_05 = [{2}, {3, 1}, {5}, {0, 4}] := by
  have hcard : ({0, 3} : Finset (Fin 6)).card = 2 := by decide
  have he0 : ∀ i : Fin 2, gapEmbed ({0, 3} : Finset (Fin 6)) ⟨0, by decide⟩ (i.cast (gapLen_fin6_03_all _).symm) =
      ⟨1 + i.val, by omega⟩ := fun i => by
    apply Fin.ext; simp only [gapEmbed, Fin.val_cast]
    rw [outerIdx_eq_of_sorted outerSorted_fin6_03 ⟨0, by decide⟩ (by decide)]; simp
  have he1 : ∀ i : Fin 2, gapEmbed ({0, 3} : Finset (Fin 6)) ⟨1, by decide⟩ (i.cast (gapLen_fin6_03_all _).symm) =
      ⟨4 + i.val, by omega⟩ := fun i => by
    apply Fin.ext; simp only [gapEmbed, Fin.val_cast]
    rw [outerIdx_eq_of_sorted outerSorted_fin6_03 ⟨1, by decide⟩ (by decide)]; simp
  have hsLast : (⟨({0, 3} : Finset (Fin 6)).card - 1, by decide⟩ : Fin ({0, 3} : Finset (Fin 6)).card) =
      ⟨1, by decide⟩ := Fin.ext (by simp [hcard])
  have hfr : (List.finRange ({0, 3} : Finset (Fin 6)).card).erase ⟨({0, 3} : Finset (Fin 6)).card - 1, by decide⟩ =
      [⟨0, by decide⟩] := by
    have hfr0 : List.finRange ({0, 3} : Finset (Fin 6)).card = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
      refine List.ext_getElem (by simp [hcard]) fun j hj1 hj2 => ?_
      have hj : j = 0 ∨ j = 1 := by simp [hcard] at hj1; omega
      rcases hj with rfl | rfl <;> rfl
    rw [hfr0, hsLast]; simp
  have hidx1 : outerIdx ({0, 3} : Finset (Fin 6)) ⟨1, by decide⟩ = 3 :=
    outerIdx_eq_of_sorted outerSorted_fin6_03 ⟨1, by decide⟩ (by decide)
  change krewerasBlocksCore T6_05 ++ [rightSpineSet T6_05] = [{2}, {3, 1}, {5}, {0, 4}]
  have hcore : krewerasBlocksCore T6_05 = [{2}, {3, 1}, {5}] := by
    change (((List.finRange ({0, 3} : Finset (Fin 6)).card).erase
      ⟨({0, 3} : Finset (Fin 6)).card - 1, by decide⟩).flatMap _) ++ _ = _
    rw [hfr]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hsLast]
    have hlt1 : (0 : ℕ) + 1 < ({0, 3} : Finset (Fin 6)).card := by rw [hcard]; omega
    rw [dif_pos hlt1, if_pos (by rw [gapLen_fin6_03_all]; omega), if_pos (by rw [gapLen_fin6_03_all]; omega)]
    have hidx1' : outerIdx ({0, 3} : Finset (Fin 6)) ⟨0 + 1, hlt1⟩ = 3 := hidx1
    rw [hidx1', krewerasBlocksCore_cast, rightSpineSet_cast, krewerasBlocksCore_cast,
      krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full, List.map_map, List.map_map, Finset.image_image]
    have hfn0 : (fun x : Fin 2 => gapEmbed ({0, 3} : Finset (Fin 6)) ⟨0, by decide⟩
        (Fin.cast (gapLen_fin6_03_all _).symm x)) = fun i : Fin 2 => (⟨1 + i.val, by omega⟩ : Fin 6) := funext he0
    have he1_last : gapEmbed ({0, 3} : Finset (Fin 6)) ⟨({0, 3} : Finset (Fin 6)).card - 1, by decide⟩
        (Fin.cast (gapLen_fin6_03_all _).symm (1 : Fin 2)) = (5 : Fin 6) := by
      apply Fin.ext; simp only [gapEmbed, Fin.val_cast, hsLast]
      exact (congrArg Fin.val (he1 1)).trans (by decide)
    simp only [List.map_cons, List.map_nil, Function.comp_def, Finset.image_image, hfn0,
      Finset.image_singleton, List.cons_append, List.nil_append, List.cons.injEq, and_true, he1_last]
    exact ⟨by ext x; fin_cases x <;> simp, by ext x; fin_cases x <;> simp⟩
  have hrsp : rightSpineSet T6_05 = {0, 4} := by
    change (if 0 < gapLen ({0, 3} : Finset (Fin 6)) ⟨({0, 3} : Finset (Fin 6)).card - 1, by decide⟩ then
      insert 0 ((rightSpineSet (cactus2_full.cast (gapLen_fin6_03_all _).symm)).image
        (gapEmbed ({0, 3} : Finset (Fin 6)) ⟨({0, 3} : Finset (Fin 6)).card - 1, by decide⟩)) else {0}) = {0, 4}
    rw [hsLast, if_pos (by rw [gapLen_fin6_03_all]; omega), rightSpineSet_cast, rightSpineSet_cactus2_full,
      Finset.image_image]
    have hfn1 : (fun x : Fin 2 => gapEmbed ({0, 3} : Finset (Fin 6)) ⟨1, by decide⟩
        (Fin.cast (gapLen_fin6_03_all _).symm x)) = fun i : Fin 2 => (⟨4 + i.val, by omega⟩ : Fin 6) := funext he1
    simp only [Function.comp_def, hfn1]; decide
  rw [hcore, hrsp]; rfl

theorem cactusBlocks_T6_06 : cactusBlocks T6_06 = [[0, 1, 2, 3], [4, 5]] := by
  rw [T6_06, cactusBlocks_mkCactus6One outerSorted_fin6_0123 _ _ _ (by norm_num), cactusBlocks_cactus2_full]; decide
theorem krewerasBlocks_T6_06 : krewerasBlocks T6_06 = [{1}, {2}, {3}, {5}, {0, 4}] := by
  rw [T6_06, krewerasBlocks_mkCactus6One outerSorted_fin6_0123 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full]; decide

theorem cactusBlocks_T6_07 : cactusBlocks T6_07 = [[0, 5], [1, 2], [3, 4]] := by
  rw [T6_07, cactusBlocks_mkCactus6One outerSorted_fin6_05 _ _ _ (by norm_num), cactusBlocks_cactus4_P1]; decide
theorem krewerasBlocks_T6_07 : krewerasBlocks T6_07 = [{2}, {4}, {3, 1, 5}, {0}] := by
  rw [T6_07, krewerasBlocks_mkCactus6One outerSorted_fin6_05 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus4_P1, rightSpineSet_cactus4_P1]; decide

theorem cactusBlocks_T6_08 : cactusBlocks T6_08 = [[0, 5], [1, 4], [2, 3]] := by
  rw [T6_08, cactusBlocks_mkCactus6One outerSorted_fin6_05 _ _ _ (by norm_num), cactusBlocks_cactus4_P2]; decide
theorem krewerasBlocks_T6_08 : krewerasBlocks T6_08 = [{3}, {2, 4}, {1, 5}, {0}] := by
  rw [T6_08, krewerasBlocks_mkCactus6One outerSorted_fin6_05 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus4_P2, rightSpineSet_cactus4_P2]; decide

theorem cactusBlocks_T6_09 : cactusBlocks T6_09 = [[0, 5], [1, 2, 3, 4]] := by
  rw [T6_09, cactusBlocks_mkCactus6One outerSorted_fin6_05 _ _ _ (by norm_num), cactusBlocks_cactus4_C4]; decide
theorem krewerasBlocks_T6_09 : krewerasBlocks T6_09 = [{2}, {3}, {4}, {1, 5}, {0}] := by
  rw [T6_09, krewerasBlocks_mkCactus6One outerSorted_fin6_05 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus4_C4, rightSpineSet_cactus4_C4]; decide

theorem cactusBlocks_T6_10 : cactusBlocks T6_10 = [[0, 1, 5], [2, 3, 4]] := by
  rw [T6_10, cactusBlocks_mkCactus6One outerSorted_fin6_015 _ _ _ (by norm_num), cactusBlocks_cactus3_full]; decide
theorem krewerasBlocks_T6_10 : krewerasBlocks T6_10 = [{1}, {3}, {4}, {2, 5}, {0}] := by
  rw [T6_10, krewerasBlocks_mkCactus6One outerSorted_fin6_015 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus3_full, rightSpineSet_cactus3_full]; decide

theorem cactusBlocks_T6_11 : cactusBlocks T6_11 = [[0, 1, 2, 5], [3, 4]] := by
  rw [T6_11, cactusBlocks_mkCactus6One outerSorted_fin6_0125 _ _ _ (by norm_num), cactusBlocks_cactus2_full]; decide
theorem krewerasBlocks_T6_11 : krewerasBlocks T6_11 = [{1}, {2}, {4}, {3, 5}, {0}] := by
  rw [T6_11, krewerasBlocks_mkCactus6One outerSorted_fin6_0125 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full]; decide

theorem cactusBlocks_T6_12 : cactusBlocks T6_12 = [[0, 4, 5], [1, 2, 3]] := by
  rw [T6_12, cactusBlocks_mkCactus6One outerSorted_fin6_045 _ _ _ (by norm_num), cactusBlocks_cactus3_full]; decide
theorem krewerasBlocks_T6_12 : krewerasBlocks T6_12 = [{2}, {3}, {1, 4}, {5}, {0}] := by
  rw [T6_12, krewerasBlocks_mkCactus6One outerSorted_fin6_045 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus3_full, rightSpineSet_cactus3_full]; decide

theorem cactusBlocks_T6_13 : cactusBlocks T6_13 = [[0, 1, 4, 5], [2, 3]] := by
  rw [T6_13, cactusBlocks_mkCactus6One outerSorted_fin6_0145 _ _ _ (by norm_num), cactusBlocks_cactus2_full]; decide
theorem krewerasBlocks_T6_13 : krewerasBlocks T6_13 = [{1}, {3}, {2, 4}, {5}, {0}] := by
  rw [T6_13, krewerasBlocks_mkCactus6One outerSorted_fin6_0145 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full]; decide

theorem cactusBlocks_T6_14 : cactusBlocks T6_14 = [[0, 3, 4, 5], [1, 2]] := by
  rw [T6_14, cactusBlocks_mkCactus6One outerSorted_fin6_0345 _ _ _ (by norm_num), cactusBlocks_cactus2_full]; decide
theorem krewerasBlocks_T6_14 : krewerasBlocks T6_14 = [{2}, {3, 1}, {4}, {5}, {0}] := by
  rw [T6_14, krewerasBlocks_mkCactus6One outerSorted_fin6_0345 _ _ _ (by norm_num),
    krewerasBlocksCore_cactus2_full, rightSpineSet_cactus2_full]; decide

theorem cactusBlocks_T6_15 : cactusBlocks T6_15 = [[0, 1, 2, 3, 4, 5]] :=
  cactusBlocks_all_zero outerSorted_fin6_univ (Finset.mem_univ _) gapLen_fin6_univ_all _
theorem krewerasBlocks_T6_15 : krewerasBlocks T6_15 = [{1}, {2}, {3}, {4}, {5}, {0}] := by
  change krewerasBlocksCore T6_15 ++ [rightSpineSet T6_15] = _
  rw [T6_15, krewerasBlocksCore_all_zero outerSorted_fin6_univ (Finset.mem_univ _) gapLen_fin6_univ_all,
    rightSpineSet_all_zero (Finset.mem_univ _) gapLen_fin6_univ_all]; rfl

/-- All 15 cacti in `cactus6List` are pairwise distinct! -/
theorem cactus6List_nodup : cactus6List.Nodup := by
  refine List.Nodup.of_map cactusBlocks ?_
  simp only [cactus6List, List.map_cons, List.map_nil,
    cactusBlocks_T6_01, cactusBlocks_T6_02, cactusBlocks_T6_03, cactusBlocks_T6_04, cactusBlocks_T6_05,
    cactusBlocks_T6_06, cactusBlocks_T6_07, cactusBlocks_T6_08, cactusBlocks_T6_09, cactusBlocks_T6_10,
    cactusBlocks_T6_11, cactusBlocks_T6_12, cactusBlocks_T6_13, cactusBlocks_T6_14, cactusBlocks_T6_15]
  decide

/-- Every singleton-free `T : RootedCactus 6` belongs to `cactus6List`. -/
theorem cactus6_noSingletons_mem (T : RootedCactus 6) (hT : cactusNoSingletons T = true) :
    T ∈ cactus6List := by
  have hvalid : ∀ W : Finset (Fin 6), (0 : Fin 6) ∈ W → 2 ≤ W.card →
      (∀ x : Fin 6, x ∉ W → 0 < x.val → (⟨x.val - 1, by omega⟩ : Fin 6) ∈ W →
        (if hlt : x.val + 1 < 6 then (⟨x.val + 1, hlt⟩ : Fin 6) ∈ W else True) → False) →
      W = {0, 1} ∨ W = {0, 1, 2} ∨ W = {0, 3} ∨ W = {0, 1, 2, 3} ∨
      W = {0, 5} ∨ W = {0, 1, 5} ∨ W = {0, 1, 2, 5} ∨ W = {0, 4, 5} ∨
      W = {0, 1, 4, 5} ∨ W = {0, 3, 4, 5} ∨ W = Finset.univ := fun W h0W hcard hno => by
    let mkW (b1 b2 b3 b4 b5 : Bool) : Finset (Fin 6) :=
      insert 0 ((if b1 then {1} else ∅) ∪ (if b2 then {2} else ∅) ∪
        (if b3 then {3} else ∅) ∪ (if b4 then {4} else ∅) ∪ (if b5 then {5} else ∅))
    have hW_eq : W = mkW (decide ((1 : Fin 6) ∈ W)) (decide ((2 : Fin 6) ∈ W))
        (decide ((3 : Fin 6) ∈ W)) (decide ((4 : Fin 6) ∈ W)) (decide ((5 : Fin 6) ∈ W)) := by
      have hite : ∀ (a b : Fin 6) (P : Prop) [Decidable P],
          a ∈ (if P then ({b} : Finset (Fin 6)) else ∅) ↔ P ∧ a = b := by
        intro a b P _; split_ifs <;> simp_all
      ext x; fin_cases x <;> simp [mkW, h0W, hite]
    have hbool : ∀ b1 b2 b3 b4 b5 : Bool,
        2 ≤ (mkW b1 b2 b3 b4 b5).card →
        ¬(b1 = false ∧ b2 = true) →
        ¬(b2 = false ∧ b1 = true ∧ b3 = true) →
        ¬(b3 = false ∧ b2 = true ∧ b4 = true) →
        ¬(b4 = false ∧ b3 = true ∧ b5 = true) →
        ¬(b5 = false ∧ b4 = true) →
        mkW b1 b2 b3 b4 b5 = {0, 1} ∨ mkW b1 b2 b3 b4 b5 = {0, 1, 2} ∨ mkW b1 b2 b3 b4 b5 = {0, 3} ∨
        mkW b1 b2 b3 b4 b5 = {0, 1, 2, 3} ∨ mkW b1 b2 b3 b4 b5 = {0, 5} ∨ mkW b1 b2 b3 b4 b5 = {0, 1, 5} ∨
        mkW b1 b2 b3 b4 b5 = {0, 1, 2, 5} ∨ mkW b1 b2 b3 b4 b5 = {0, 4, 5} ∨
        mkW b1 b2 b3 b4 b5 = {0, 1, 4, 5} ∨ mkW b1 b2 b3 b4 b5 = {0, 3, 4, 5} ∨
        mkW b1 b2 b3 b4 b5 = Finset.univ := by decide
    rw [hW_eq]
    refine hbool _ _ _ _ _ (hW_eq ▸ hcard) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h1, h2⟩; exact hno 1 (by simpa using h1) (by decide) h0W (by simpa using h2)
    · rintro ⟨h2, h1, h3⟩; exact hno 2 (by simpa using h2) (by decide) (by simpa using h1) (by simpa using h3)
    · rintro ⟨h3, h2, h4⟩; exact hno 3 (by simpa using h3) (by decide) (by simpa using h2) (by simpa using h4)
    · rintro ⟨h4, h3, h5⟩; exact hno 4 (by simpa using h4) (by decide) (by simpa using h3) (by simpa using h5)
    · rintro ⟨h5, h4⟩; exact hno 5 (by simpa using h5) (by decide) (by simpa using h4) (by simp)
  cases T with | node W h0W chW =>
  simp only [cactusNoSingletons, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left] at hT
  have hnogap1 : ∀ s : Fin W.card, gapLen W s ≠ 1 := fun s hg1 => by
    have hch := hT.2 s
    rw [cactusNoSingletons_of_eq_one hg1 (chW s)] at hch; simp at hch
  have haux2 : ∀ {r : ℕ} (hr : r = 2) (a : RootedCactus r), cactusNoSingletons a = true →
      a = cactus2_full.cast hr.symm := fun hr a ha => by subst hr; exact cactus2_noSingletons_unique a ha
  have haux3 : ∀ {r : ℕ} (hr : r = 3) (a : RootedCactus r), cactusNoSingletons a = true →
      a = cactus3_full.cast hr.symm := fun hr a ha => by subst hr; exact cactus3_noSingletons_unique a ha
  have haux4 : ∀ {r : ℕ} (hr : r = 4) (a : RootedCactus r), cactusNoSingletons a = true →
      a = cactus4_P1.cast hr.symm ∨ a = cactus4_P2.cast hr.symm ∨ a = cactus4_C4.cast hr.symm :=
    fun hr a ha => by subst hr; exact cactus4_noSingletons_cases a ha
  have hmk : ∀ (V : Finset (Fin 6)) (h0 : (0 : Fin 6) ∈ V) {g : ℕ}
      (s₀ : Fin V.card) (hg : gapLen V s₀ = g)
      (hother : ∀ s : Fin V.card, s ≠ s₀ → gapLen V s = 0)
      (ch : ∀ s : Fin V.card, RootedCactus (gapLen V s)) (child : RootedCactus g),
      ch s₀ = child.cast hg.symm →
      RootedCactus.node V h0 ch = mkCactus6One V h0 s₀ hg hother child :=
    fun V h0 {g} s₀ hg hother ch child hch =>
      congrArg (RootedCactus.node V h0) (funext fun s => by
        by_cases hs : s = s₀
        · subst hs; rw [dif_pos rfl]; exact hch
        · rw [dif_neg hs]; exact rootedCactus_zero_eq (hother s hs) _ _)
  rcases hvalid W h0W hT.1 (fun x hx hxpos hprev hnext => by
      obtain ⟨s, hs⟩ := exists_gapLen_eq_one_of_isolated W x hx hxpos hprev hnext
      exact hnogap1 s hs) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `{0, 1}` -> `T6_01, T6_02, T6_03`
    rcases haux4 gapLen_fin6_01_1 _ (hT.2 ⟨1, by decide⟩) with h1 | h2 | h3
    · rw [hmk _ _ ⟨1, by decide⟩ gapLen_fin6_01_1 gapLen_fin6_01_other chW cactus4_P1 h1]; simp [cactus6List, T6_01]
    · rw [hmk _ _ ⟨1, by decide⟩ gapLen_fin6_01_1 gapLen_fin6_01_other chW cactus4_P2 h2]; simp [cactus6List, T6_02]
    · rw [hmk _ _ ⟨1, by decide⟩ gapLen_fin6_01_1 gapLen_fin6_01_other chW cactus4_C4 h3]; simp [cactus6List, T6_03]
  · -- `{0, 1, 2}` -> `T6_04`
    have h1 := haux3 gapLen_fin6_012_2 _ (hT.2 ⟨2, by decide⟩)
    rw [hmk _ _ ⟨2, by decide⟩ gapLen_fin6_012_2 gapLen_fin6_012_other chW cactus3_full h1]; simp [cactus6List, T6_04]
  · -- `{0, 3}` -> `T6_05`
    have heq : RootedCactus.node ({0, 3} : Finset (Fin 6)) h0W chW = T6_05 :=
      congrArg (RootedCactus.node ({0, 3} : Finset (Fin 6)) h0W) (funext fun s =>
        haux2 (gapLen_fin6_03_all s) _ (hT.2 s))
    rw [heq]; simp [cactus6List]
  · -- `{0, 1, 2, 3}` -> `T6_06`
    have h1 := haux2 gapLen_fin6_0123_3 _ (hT.2 ⟨3, by decide⟩)
    rw [hmk _ _ ⟨3, by decide⟩ gapLen_fin6_0123_3 gapLen_fin6_0123_other chW cactus2_full h1]; simp [cactus6List, T6_06]
  · -- `{0, 5}` -> `T6_07, T6_08, T6_09`
    rcases haux4 gapLen_fin6_05_0 _ (hT.2 ⟨0, by decide⟩) with h1 | h2 | h3
    · rw [hmk _ _ ⟨0, by decide⟩ gapLen_fin6_05_0 gapLen_fin6_05_other chW cactus4_P1 h1]; simp [cactus6List, T6_07]
    · rw [hmk _ _ ⟨0, by decide⟩ gapLen_fin6_05_0 gapLen_fin6_05_other chW cactus4_P2 h2]; simp [cactus6List, T6_08]
    · rw [hmk _ _ ⟨0, by decide⟩ gapLen_fin6_05_0 gapLen_fin6_05_other chW cactus4_C4 h3]; simp [cactus6List, T6_09]
  · -- `{0, 1, 5}` -> `T6_10`
    have h1 := haux3 gapLen_fin6_015_1 _ (hT.2 ⟨1, by decide⟩)
    rw [hmk _ _ ⟨1, by decide⟩ gapLen_fin6_015_1 gapLen_fin6_015_other chW cactus3_full h1]; simp [cactus6List, T6_10]
  · -- `{0, 1, 2, 5}` -> `T6_11`
    have h1 := haux2 gapLen_fin6_0125_2 _ (hT.2 ⟨2, by decide⟩)
    rw [hmk _ _ ⟨2, by decide⟩ gapLen_fin6_0125_2 gapLen_fin6_0125_other chW cactus2_full h1]; simp [cactus6List, T6_11]
  · -- `{0, 4, 5}` -> `T6_12`
    have h1 := haux3 gapLen_fin6_045_0 _ (hT.2 ⟨0, by decide⟩)
    rw [hmk _ _ ⟨0, by decide⟩ gapLen_fin6_045_0 gapLen_fin6_045_other chW cactus3_full h1]; simp [cactus6List, T6_12]
  · -- `{0, 1, 4, 5}` -> `T6_13`
    have h1 := haux2 gapLen_fin6_0145_1 _ (hT.2 ⟨1, by decide⟩)
    rw [hmk _ _ ⟨1, by decide⟩ gapLen_fin6_0145_1 gapLen_fin6_0145_other chW cactus2_full h1]; simp [cactus6List, T6_13]
  · -- `{0, 3, 4, 5}` -> `T6_14`
    have h1 := haux2 gapLen_fin6_0345_0 _ (hT.2 ⟨0, by decide⟩)
    rw [hmk _ _ ⟨0, by decide⟩ gapLen_fin6_0345_0 gapLen_fin6_0345_other chW cactus2_full h1]; simp [cactus6List, T6_14]
  · -- `Finset.univ` -> `T6_15`
    have heq : RootedCactus.node (Finset.univ : Finset (Fin 6)) h0W chW = T6_15 :=
      congrArg (RootedCactus.node (Finset.univ : Finset (Fin 6)) h0W) (funext fun s =>
        rootedCactus_zero_eq (gapLen_fin6_univ_all s) _ _)
    rw [heq]; simp [cactus6List]

/-- Flat-`κ₂` geodesic word mean on a pure-cell tuple `xs : Fin (k + 1) → Fin J₀ × Fin J`. -/
def geodesicWordMeanFlat {k D J₀ J : ℕ} (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (xs : Fin (k + 1) → Fin J₀ × Fin J) : ℂ :=
  ∑ T : RootedCactus (k + 1),
    cumulantProdFlat J₀ m T (fun i => (xs i).1) *
    ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod

/-- Exact `RootedCactus` expansion of `geodesicWordMean` on pure-cell tuples `xs`. -/
theorem geodesicWordMean_eq_cactus_sum {k D J₀ J : ℕ} (hJ₀ : 0 < J₀) (hD_eq : D = J₀ * (D / J₀))
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    (hm_cyc : ∀ (a : Fin J₀) (l : List (Fin J₀)), m (a :: l) = m (l ++ [a]))
    (xs : Fin (k + 1) → Fin J₀ × Fin J) :
    geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) =
      ∑ T : RootedCactus (k + 1),
        cumulantProd J₀ m T (fun i => (xs i).1) *
        ((krewerasBlocks T).map fun B => krewerasBlockWeight (fun u => nCell u / (D : ℝ)) xs B).prod := by
  have hmul := geodesicWordMean_mul_J0_eq_condNCMoment hJ₀ (D / J₀) nCell m hm_cyc
    (w := List.ofFn fun i => WordFactor.joint (xs i)) (by simp)
  have hJ₀c : (J₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ₀.ne'
  have h1 : geodesicWordMean (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) =
      condNCMoment J₀ (D / J₀) nCell m (List.ofFn fun i => WordFactor.joint (xs i)) / (J₀ : ℂ) := by
    rw [← hmul]; field_simp [hJ₀c]
  rw [h1]
  unfold condNCMoment
  rw [Finset.sum_div]
  let L : List (WordFactor J₀ J) := List.ofFn fun i => WordFactor.joint (xs i)
  have hlen : L.length = k + 1 := List.length_ofFn
  let e : RootedCactus (k + 1) ≃ RootedCactus L.length :=
    Equiv.cast (congrArg RootedCactus hlen.symm)
  change (∑ T : RootedCactus L.length,
      condNCCactusVal J₀ (D / J₀) nCell m T (fun i => L.get i) / (J₀ : ℂ)) = _
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hgen : ∀ {a b : ℕ} (hab : a = b) (S : RootedCactus a)
      (f : Fin b → WordFactor J₀ J) (g : Fin a → WordFactor J₀ J),
      (∀ i : Fin a, g i = f (i.cast hab)) →
      condNCCactusVal J₀ (D / J₀) nCell m (Equiv.cast (congrArg RootedCactus hab) S) f =
      condNCCactusVal J₀ (D / J₀) nCell m S g := by
    intro a b hab S f g hfg; subst hab; congr 1; funext i; exact (hfg i).symm
  have hcast_eq : condNCCactusVal J₀ (D / J₀) nCell m (e T) (fun i => L.get i) =
      condNCCactusVal J₀ (D / J₀) nCell m T (fun i => WordFactor.joint (xs i)) :=
    hgen hlen.symm T (fun i => L.get i) (fun i => WordFactor.joint (xs i)) fun i => by
      simp only [L, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
  rw [hcast_eq]
  exact condNCCactusVal_div_J0_eq hJ₀ hD_eq nCell m T xs

/-- Helper: exact evaluation of `krewerasBlockWeight` on singletons, pairs, and triples. -/
private theorem krew_wt_singleton {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (xs : Fin k → C) (i : Fin k) :
    krewerasBlockWeight p xs {i} = ((p (xs i) : ℝ) : ℂ) := by
  rw [krewerasBlockWeight_const_eq p xs i (Finset.mem_singleton_self i)]
  simp

private theorem krew_wt_pair {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (xs : Fin k → C) (i j : Fin k) :
    krewerasBlockWeight p xs {i, j} = if xs j = xs i then ((p (xs i) : ℝ) : ℂ) else 0 := by
  rw [krewerasBlockWeight_const_eq p xs i (Finset.mem_insert_self i {j})]
  simp

private theorem krew_wt_triple {k : ℕ} {C : Type*} [DecidableEq C] (p : C → ℝ)
    (xs : Fin k → C) (i j l : Fin k) :
    krewerasBlockWeight p xs {i, j, l} =
      if xs j = xs i ∧ xs l = xs i then ((p (xs i) : ℝ) : ℂ) else 0 := by
  rw [krewerasBlockWeight_const_eq p xs i (Finset.mem_insert_self i {j, l})]
  simp

/-- **Exact Flat-`κ₂` Evaluation of `geodesicWordMeanFlat` at `k = 4` (`[u, w, t, v]`):**
equals `P1 + P2 + C4` (exact 3-term formula with `p u * p v` factored out!). -/
theorem geodesicWordMeanFlat_four_eq {D J₀ J : ℕ} (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (u w t v : Fin J₀ × Fin J) :
    let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v] =
      ((p u * p v : ℝ) : ℂ) * (
        (if t = u then (p w : ℂ) else 0) +
        (if w = v then (p t : ℂ) else 0) +
        (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := by
  intro p
  let xs : Fin 4 → Fin J₀ × Fin J := ![u, w, t, v]
  have hL4_nodup : ([cactus4_P1, cactus4_P2, cactus4_C4] : List (RootedCactus 4)).Nodup := by
    refine List.Nodup.of_map cactusBlocks ?_
    simp only [List.map_cons, List.map_nil, cactusBlocks_cactus4_P1, cactusBlocks_cactus4_P2, cactusBlocks_cactus4_C4]
    decide
  have hsum3 : geodesicWordMeanFlat (D := D) nCell m xs =
      (cumulantProdFlat J₀ m cactus4_P1 (fun i => (xs i).1) *
        ((krewerasBlocks cactus4_P1).map fun B => krewerasBlockWeight p xs B).prod) +
      (cumulantProdFlat J₀ m cactus4_P2 (fun i => (xs i).1) *
        ((krewerasBlocks cactus4_P2).map fun B => krewerasBlockWeight p xs B).prod) +
      (cumulantProdFlat J₀ m cactus4_C4 (fun i => (xs i).1) *
        ((krewerasBlocks cactus4_C4).map fun B => krewerasBlockWeight p xs B).prod) := by
    unfold geodesicWordMeanFlat
    have hsub : (∑ T : RootedCactus 4, cumulantProdFlat J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod) =
        ∑ T ∈ ({cactus4_P1, cactus4_P2, cactus4_C4} : Finset (RootedCactus 4)),
          cumulantProdFlat J₀ m T (fun i => (xs i).1) *
          ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      cases hns : cactusNoSingletons T
      · rw [(cumulantProd_eq_zero_of_singleton m hm1 T _ hns).2, zero_mul]
      · exfalso; rcases cactus4_noSingletons_cases T hns with rfl | rfl | rfl <;> simp at hnot
    have hne12 : cactus4_P1 ≠ cactus4_P2 := by
      intro h; have := congrArg cactusBlocks h
      rw [cactusBlocks_cactus4_P1, cactusBlocks_cactus4_P2] at this; exact absurd this (by decide)
    have hne14 : cactus4_P1 ≠ cactus4_C4 := by
      intro h; have := congrArg cactusBlocks h
      rw [cactusBlocks_cactus4_P1, cactusBlocks_cactus4_C4] at this; exact absurd this (by decide)
    have hne24 : cactus4_P2 ≠ cactus4_C4 := by
      intro h; have := congrArg cactusBlocks h
      rw [cactusBlocks_cactus4_P2, cactusBlocks_cactus4_C4] at this; exact absurd this (by decide)
    rw [hsub, Finset.sum_insert (by simp [hne12, hne14]), Finset.sum_insert (by simp [hne24]),
      Finset.sum_singleton]; ring
  rw [hsum3]
  simp_rw [cumulantProdFlat_eq_listProdFlat]
  rw [cactusBlocks_cactus4_P1, cactusBlocks_cactus4_P2, cactusBlocks_cactus4_C4,
    krewerasBlocks_cactus4_P1, krewerasBlocks_cactus4_P2, krewerasBlocks_cactus4_C4]
  simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.length_cons, List.length_nil, mul_one, ↓reduceIte,
    krew_wt_singleton, krew_wt_pair]
  have hc4_eq : (fun i : Fin 4 => (xs (([0, 1, 2, 3] : List (Fin 4)).get i)).1) = ![u.1, w.1, t.1, v.1] := by
    funext i; fin_cases i <;> rfl
  simp only [Nat.reduceEqDiff, ↓reduceIte, hc4_eq, xs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  by_cases ht : t = u <;> by_cases hw : w = v <;> simp [ht, hw] <;> push_cast <;> ring

/-- **Exact Flat-`κ₂` 15-Cactus Evaluation of `geodesicWordMeanFlat` at `k = 6` (`[u, w, t, v, t', w']`):**
sums ALL 15 singleton-free cacti explicitly! On `u ≠ v`, cactus `T6_04` vanishes identically! -/
theorem geodesicWordMeanFlat_six_eq {D J₀ J : ℕ} (nCell : Fin J₀ × Fin J → ℝ)
    (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (u w t v t' w' : Fin J₀ × Fin J) (huv : u ≠ v) :
    let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
    geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w'] =
      ((p u * p v : ℝ) : ℂ) * (
        -- 8 cacti matching `P1*/P2*/C4* × P1/P2/C4` (except `C4* × C4`):
        (if t = u ∧ t' = u then (p w : ℂ) * (p w' : ℂ) else 0) +
        (if t = u ∧ w' = v then (p w : ℂ) * (p t' : ℂ) else 0) +
        (if t = u then (p w : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![t.1, v.1, t'.1, w'.1] else 0) +
        (if w = v ∧ t' = u then (p t : ℂ) * (p w' : ℂ) else 0) +
        (if t' = u then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1] else 0) +
        (if w = v ∧ w' = v then (p t : ℂ) * (p t' : ℂ) else 0) +
        (if w' = v then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1] else 0) +
        (if w = v then (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, v.1, t'.1, w'.1] else 0) +
        -- 4 surviving native terms (`I`, `A2`, `A1`, `κ₆` part of `B`):
        (if t' = t ∧ w' = w then (p w : ℂ) * (p t : ℂ) else 0) +
        (if w' = w then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1] else 0) +
        (if t' = t then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t'.1, w'.1] else 0) +
        ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1]) +
        -- 2 odd `(3, 3)` terms (`OddA` and `OddB`):
        (if w' = t then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1] else 0) +
        (if t' = w then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
          normCumulantArray J₀ m 3 ![u.1, t'.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1] else 0)) := by
  intro p
  let xs : Fin 6 → Fin J₀ × Fin J := ![u, w, t, v, t', w']
  let term (T : RootedCactus 6) : ℂ :=
    cumulantProdFlat J₀ m T (fun i => (xs i).1) *
    ((krewerasBlocks T).map fun B => krewerasBlockWeight p xs B).prod
  have hsum15 : geodesicWordMeanFlat (D := D) nCell m xs = (cactus6List.map term).sum := by
    unfold geodesicWordMeanFlat
    have hsub : (∑ T : RootedCactus 6, term T) = ∑ T ∈ cactus6List.toFinset, term T := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot => ?_
      cases hns : cactusNoSingletons T
      · dsimp only [term]; rw [(cumulantProd_eq_zero_of_singleton m hm1 T _ hns).2, zero_mul]
      · exfalso; exact hnot (List.mem_toFinset.mpr (cactus6_noSingletons_mem T hns))
    rw [hsub, List.sum_toFinset _ cactus6List_nodup]
  rw [hsum15]
  dsimp only [cactus6List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  -- Evaluate each of the 15 terms using our precomputed `cactusBlocks_T6_*` and `krewerasBlocks_T6_*`!
  have hxs0 : xs 0 = u := rfl
  have hxs1 : xs 1 = w := rfl
  have hxs2 : xs 2 = t := rfl
  have hxs3 : xs 3 = v := rfl
  have hxs4 : xs 4 = t' := rfl
  have hxs5 : xs 5 = w' := rfl
  have h1 : term T6_01 = ((p u * p v : ℝ) : ℂ) * (if t = u ∧ t' = u then (p w : ℂ) * (p w' : ℂ) else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_01, krewerasBlocks_T6_01]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, krew_wt_singleton, krew_wt_triple,
      hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h2 : term T6_02 = ((p u * p v : ℝ) : ℂ) * (if t = u ∧ w' = v then (p w : ℂ) * (p t' : ℂ) else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_02, krewerasBlocks_T6_02]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, krew_wt_singleton, krew_wt_pair,
      hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    by_cases ht : t = u <;> by_cases hwp : w' = v <;> simp [ht, hwp] <;> push_cast <;> ring
  have h3 : term T6_03 = ((p u * p v : ℝ) : ℂ) *
      (if t = u then (p w : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![t.1, v.1, t'.1, w'.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_03, krewerasBlocks_T6_03]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hc : (fun i : Fin 4 => (xs (([2, 3, 4, 5] : List (Fin 6)).get i)).1) = ![t.1, v.1, t'.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h4 : term T6_04 = 0 := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, krewerasBlocks_T6_04]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, krew_wt_pair]
    have hne : xs 3 ≠ xs 0 := huv.symm
    simp [hne]
  have h5 : term T6_05 = ((p u * p v : ℝ) : ℂ) * (if w = v ∧ t' = u then (p t : ℂ) * (p w' : ℂ) else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_05, krewerasBlocks_T6_05]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, krew_wt_singleton, krew_wt_pair,
      hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    by_cases hw : w = v <;> by_cases htp : t' = u <;> simp [hw, htp] <;> push_cast <;> ring
  have h6 : term T6_06 = ((p u * p v : ℝ) : ℂ) *
      (if t' = u then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_06, krewerasBlocks_T6_06]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hc : (fun i : Fin 4 => (xs (([0, 1, 2, 3] : List (Fin 6)).get i)).1) = ![u.1, w.1, t.1, v.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h7 : term T6_07 = ((p u * p v : ℝ) : ℂ) * (if w = v ∧ w' = v then (p t : ℂ) * (p t' : ℂ) else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_07, krewerasBlocks_T6_07]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, krew_wt_singleton, krew_wt_triple,
      hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h8 : term T6_08 = ((p u * p v : ℝ) : ℂ) * (if t' = t ∧ w' = w then (p w : ℂ) * (p t : ℂ) else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_08, krewerasBlocks_T6_08]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, krew_wt_singleton, krew_wt_pair,
      hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    by_cases htp : t' = t <;> by_cases hwp : w' = w <;> simp [htp, hwp] <;> push_cast <;> ring
  have h9 : term T6_09 = ((p u * p v : ℝ) : ℂ) *
      (if w' = w then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_09, krewerasBlocks_T6_09]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hc : (fun i : Fin 4 => (xs (([1, 2, 3, 4] : List (Fin 6)).get i)).1) = ![w.1, t.1, v.1, t'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h10 : term T6_10 = ((p u * p v : ℝ) : ℂ) *
      (if w' = t then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
        normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_10, krewerasBlocks_T6_10]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hca : (fun i : Fin 3 => (xs (([0, 1, 5] : List (Fin 6)).get i)).1) = ![u.1, w.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    have hcb : (fun i : Fin 3 => (xs (([2, 3, 4] : List (Fin 6)).get i)).1) = ![t.1, v.1, t'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hca, hcb]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h11 : term T6_11 = ((p u * p v : ℝ) : ℂ) *
      (if w' = v then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_11, krewerasBlocks_T6_11]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hc : (fun i : Fin 4 => (xs (([0, 1, 2, 5] : List (Fin 6)).get i)).1) = ![u.1, w.1, t.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h12 : term T6_12 = ((p u * p v : ℝ) : ℂ) *
      (if t' = w then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
        normCumulantArray J₀ m 3 ![u.1, t'.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_12, krewerasBlocks_T6_12]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hca : (fun i : Fin 3 => (xs (([0, 4, 5] : List (Fin 6)).get i)).1) = ![u.1, t'.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    have hcb : (fun i : Fin 3 => (xs (([1, 2, 3] : List (Fin 6)).get i)).1) = ![w.1, t.1, v.1] := by
      funext i; fin_cases i <;> rfl
    rw [hca, hcb]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h13 : term T6_13 = ((p u * p v : ℝ) : ℂ) *
      (if t' = t then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t'.1, w'.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_13, krewerasBlocks_T6_13]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hc : (fun i : Fin 4 => (xs (([0, 1, 4, 5] : List (Fin 6)).get i)).1) = ![u.1, w.1, t'.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h14 : term T6_14 = ((p u * p v : ℝ) : ℂ) *
      (if w = v then (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, v.1, t'.1, w'.1] else 0) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_14, krewerasBlocks_T6_14]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton, krew_wt_pair]
    have hc : (fun i : Fin 4 => (xs (([0, 3, 4, 5] : List (Fin 6)).get i)).1) = ![u.1, v.1, t'.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    split_ifs <;> push_cast <;> ring
  have h15 : term T6_15 = ((p u * p v : ℝ) : ℂ) *
      ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1]) := by
    dsimp only [term]; rw [cumulantProdFlat_eq_listProdFlat, cactusBlocks_T6_15, krewerasBlocks_T6_15]
    simp only [cumulantListProdFlat, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      List.length_cons, List.length_nil, mul_one, ↓reduceIte, Nat.reduceEqDiff, krew_wt_singleton]
    have hc : (fun i : Fin 6 => (xs (([0, 1, 2, 3, 4, 5] : List (Fin 6)).get i)).1) = ![u.1, w.1, t.1, v.1, t'.1, w'.1] := by
      funext i; fin_cases i <;> rfl
    rw [hc]; simp only [hxs0, hxs1, hxs2, hxs3, hxs4, hxs5]
    push_cast; ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  ring

/-- The flat-`κ₂` bilinear derivative form on `nCell, m`. -/
def modelDerivFormFlat {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (χ ξ : HeadIdx4 h → ℂ) : ℝ :=
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
    if u ≠ v ∧ 0 < p u ∧ 0 < p v then
      (16 * ∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
          star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
          geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v, t', w']).re -
      (16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
        star (∑ w' : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J,
          cellDressedTensor hl hJ χ u w' t' v * geodesicWordMeanFlat (D := D) nCell m ![u, w', t', v]) *
        (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
          cellDressedTensor hl hJ ξ u w t v * geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v])).re
    else 0

/-- The six surviving terms (`I + A1 + A2 + B + OddA + OddB`) summed over ALL `(u, v)`
(with `p(z) = nCell z / D` — note no division by `p u * p v`!). -/
def modelDerivSixTermsC {lam : ℝ} (hl : 0 < lam) {D J₀ J : ℕ} (hJ : 0 < J)
    (nCell : Fin J₀ × Fin J → ℝ) (m : List (Fin J₀) → ℂ)
    {h : ℕ} (χ ξ : HeadIdx4 h → ℂ) (u v : Fin J₀ × Fin J) : ℂ :=
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  let κχ := cellDressedTensor hl hJ χ
  let κξ := cellDressedTensor hl hJ ξ
  16 * ((p u * p v : ℝ) : ℂ) * (
    -- I_term
    (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
      star (κχ u w t v) * κξ u w t v * (p w : ℂ) * (p t : ℂ)) +
    -- A2_term (`κ₄(w, t, v, t')`)
    (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J,
      star (κχ u w t' v) * κξ u w t v * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
        normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]) +
    -- A1_term (`κ₄(u, w, t, w')`)
    (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      star (κχ u w' t v) * κξ u w t v * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
        normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) +
    -- B_term (`κ₆(u, w, t, v, t', w') - star(κ₄(u, w', t', v)) * κ₄(u, w, t, v)`)
    (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      star (κχ u w' t' v) * κξ u w t v * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) *
        (normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] -
         star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) *
         normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) +
    -- OddA (`κ₃(u, w, t) * κ₃(t, v, t')`, with `w' = t`)
    (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ t' : Fin J₀ × Fin J,
      star (κχ u t t' v) * κξ u w t v * (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
        normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]) +
    -- OddB (`κ₃(u, w, w') * κ₃(w, t, v)`, with `t' = w`)
    (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J, ∑ w' : Fin J₀ × Fin J,
      star (κχ u w' w v) * κξ u w t v * (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
        normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]))

/-- **Exact 8-Term Cancellation Theorem (`modelDerivFormFlat` = sum of `modelDerivSixTermsC` over `u ≠ v`):**
holds identically for EVERY nonnegative `nCell`, EVERY `m` with `κ₁ = 0` and
`star (κ₄(α₀, α₁, α₂, α₃)) = κ₄(α₀, α₃, α₂, α₁)`, and EVERY `χ, ξ : HeadIdx4 h → ℂ`! -/
theorem modelDerivFormFlat_eq_six_terms_offdiag {lam : ℝ} (hl : 0 < lam) {D J₀ J h : ℕ}
    (hJ : 0 < J) (nCell : Fin J₀ × Fin J → ℝ) (hnn : ∀ z, 0 ≤ nCell z)
    (m : List (Fin J₀) → ℂ)
    (hm1 : ∀ α : Fin 1 → Fin J₀, normCumulantArray J₀ m 1 α = 0)
    (hm4_rev : ∀ α₀ α₁ α₂ α₃ : Fin J₀,
      normCumulantArray J₀ m 4 ![α₀, α₃, α₂, α₁] = star (normCumulantArray J₀ m 4 ![α₀, α₁, α₂, α₃]))
    (χ ξ : HeadIdx4 h → ℂ) :
    modelDerivFormFlat hl (D := D) hJ nCell m χ ξ =
      ∑ u : Fin J₀ × Fin J, ∑ v : Fin J₀ × Fin J,
        if u ≠ v then (modelDerivSixTermsC hl (D := D) hJ nCell m χ ξ u v).re else 0 := by
  let p (z : Fin J₀ × Fin J) : ℝ := nCell z / (D : ℝ)
  have hp_nn : ∀ z, 0 ≤ p z := fun z => div_nonneg (hnn z) (Nat.cast_nonneg D)
  unfold modelDerivFormFlat
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u ≠ v
  · by_cases hpos : 0 < p u ∧ 0 < p v
    · rw [if_pos ⟨huv, hpos⟩, if_pos huv, ← Complex.sub_re]
      congr 1
      have hpu_ne : ((p u * p v : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos hpos.1 hpos.2).ne'
      -- Expand `geodesicWordMeanFlat` at `k = 4` (for `A_χ` and `A_ξ`) and `k = 6` (for `Γ`)!
      have hA_eq : ∀ η : HeadIdx4 h → ℂ,
          (∑ w : Fin J₀ × Fin J, ∑ t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ η u w t v * geodesicWordMeanFlat (D := D) nCell m ![u, w, t, v]) =
          ((p u * p v : ℝ) : ℂ) * (
            (∑ w, cellDressedTensor hl hJ η u w u v * (p w : ℂ)) +
            (∑ t, cellDressedTensor hl hJ η u v t v * (p t : ℂ)) +
            (∑ w, ∑ t, cellDressedTensor hl hJ η u w t v * (p w : ℂ) * (p t : ℂ) *
              normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) := fun η => by
        simp_rw [geodesicWordMeanFlat_four_eq nCell m hm1]
        have h1 : ∀ w t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ η u w t v * (((p u * p v : ℝ) : ℂ) *
              ((if t = u then (p w : ℂ) else 0) + (if w = v then (p t : ℂ) else 0) +
               (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) =
            ((p u * p v : ℝ) : ℂ) * (
              (if t = u then cellDressedTensor hl hJ η u w t v * (p w : ℂ) else 0) +
              (if w = v then cellDressedTensor hl hJ η u w t v * (p t : ℂ) else 0) +
              cellDressedTensor hl hJ η u w t v * (p w : ℂ) * (p t : ℂ) *
                normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := fun w t => by
          split_ifs <;> ring
        have h1' : ∀ w t : Fin J₀ × Fin J,
            cellDressedTensor hl hJ η u w t v * (((nCell u / (D : ℝ) * (nCell v / (D : ℝ)) : ℝ) : ℂ) *
              ((if t = u then ((nCell w / (D : ℝ) : ℝ) : ℂ) else 0) +
               (if w = v then ((nCell t / (D : ℝ) : ℝ) : ℂ) else 0) +
               ((nCell w / (D : ℝ) : ℝ) : ℂ) * ((nCell t / (D : ℝ) : ℝ) : ℂ) *
                 normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) =
            ((p u * p v : ℝ) : ℂ) * (
              (if t = u then cellDressedTensor hl hJ η u w t v * (p w : ℂ) else 0) +
              (if w = v then cellDressedTensor hl hJ η u w t v * (p t : ℂ) else 0) +
              cellDressedTensor hl hJ η u w t v * (p w : ℂ) * (p t : ℂ) *
                normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := fun w t => h1 w t
        simp_rw [h1', ← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_add_distrib]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single u (fun t _ ht => if_neg ht) (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single v (fun w _ hw => if_neg hw) (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]
      rw [hA_eq χ, hA_eq ξ]
      have hstar_p : star ((p u * p v : ℝ) : ℂ) = ((p u * p v : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hAprod : 16 * (((p u * p v : ℝ) : ℂ))⁻¹ *
            star (((p u * p v : ℝ) : ℂ) *
              ((∑ w', cellDressedTensor hl hJ χ u w' u v * (p w' : ℂ)) +
               (∑ t', cellDressedTensor hl hJ χ u v t' v * (p t' : ℂ)) +
               (∑ w', ∑ t', cellDressedTensor hl hJ χ u w' t' v * (p w' : ℂ) * (p t' : ℂ) *
                 normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]))) *
            (((p u * p v : ℝ) : ℂ) *
              ((∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ)) +
               (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ)) +
               (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) *
                 normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))) =
          16 * ((p u * p v : ℝ) : ℂ) *
            ((∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) +
             (∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) +
             (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
               star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]))) *
            ((∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ)) +
             (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ)) +
             (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) *
               normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) := by
        rw [StarMul.star_mul, hstar_p]
        have hsp : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by rw [Complex.star_def, Complex.conj_ofReal]
        have hst : star ((∑ w', cellDressedTensor hl hJ χ u w' u v * (p w' : ℂ)) +
              (∑ t', cellDressedTensor hl hJ χ u v t' v * (p t' : ℂ)) +
              (∑ w', ∑ t', cellDressedTensor hl hJ χ u w' t' v * (p w' : ℂ) * (p t' : ℂ) *
                normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) =
            (∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) +
            (∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) +
            (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
              star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) := by
          simp only [star_add, star_sum, StarMul.star_mul, hsp]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun w' _ => mul_comm _ _
          · refine Finset.sum_congr rfl fun t' _ => mul_comm _ _
          · refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun t' _ => by ring
        rw [hst]; field_simp [hpu_ne]
      rw [hAprod]
      -- Now expand the `k = 6` sum using `geodesicWordMeanFlat_six_eq`!
      simp_rw [geodesicWordMeanFlat_six_eq nCell m hm1 _ _ _ _ _ _ huv]
      have hG_pull : (16 * ∑ w, ∑ t, ∑ t', ∑ w',
            star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
            (((p u * p v : ℝ) : ℂ) * (
              (if t = u ∧ t' = u then (p w : ℂ) * (p w' : ℂ) else 0) +
              (if t = u ∧ w' = v then (p w : ℂ) * (p t' : ℂ) else 0) +
              (if t = u then (p w : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![t.1, v.1, t'.1, w'.1] else 0) +
              (if w = v ∧ t' = u then (p t : ℂ) * (p w' : ℂ) else 0) +
              (if t' = u then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1] else 0) +
              (if w = v ∧ w' = v then (p t : ℂ) * (p t' : ℂ) else 0) +
              (if w' = v then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1] else 0) +
              (if w = v then (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, v.1, t'.1, w'.1] else 0) +
              (if t' = t ∧ w' = w then (p w : ℂ) * (p t : ℂ) else 0) +
              (if w' = w then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1] else 0) +
              (if t' = t then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t'.1, w'.1] else 0) +
              ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1]) +
              (if w' = t then (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
                normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1] else 0) +
              (if t' = w then (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
                normCumulantArray J₀ m 3 ![u.1, t'.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1] else 0)))) =
          16 * ((p u * p v : ℝ) : ℂ) * (
            ((∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) *
             (∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ))) +
            ((∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) *
             (∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ))) +
            ((∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
               star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) *
             (∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ))) +
            ((∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) *
             (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ))) +
            ((∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) *
             (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) *
               normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) +
            ((∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) *
             (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ))) +
            ((∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) *
             (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) *
               normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1])) +
            ((∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
               star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) *
             (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ))) +
            (∑ w, ∑ t, star (cellDressedTensor hl hJ χ u w t v) * cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ)) +
            (∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u w t' v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]) +
            (∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' t v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) +
            (∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1]) +
            (∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u t t' v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]) +
            (∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' w v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1])) := by
        -- Factor `((p u * p v : ℝ) : ℂ)` out of the 4-fold sum, split into the 14 terms, and collapse each Kronecker delta!
        have hp_out : ∀ (f : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ),
            (16 * ∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
              (((p u * p v : ℝ) : ℂ) * f w t t' w')) =
            16 * ((p u * p v : ℝ) : ℂ) * ∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * f w t t' w' := fun f => by
          have hr : ∀ w t t' w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                (((p u * p v : ℝ) : ℂ) * f w t t' w') =
              ((p u * p v : ℝ) : ℂ) * (star (cellDressedTensor hl hJ χ u w' t' v) *
                cellDressedTensor hl hJ ξ u w t v * f w t t' w') := fun _ _ _ _ => by ring
          simp_rw [hr, ← Finset.mul_sum]; ring
        rw [hp_out]; congr 1
        simp_rw [mul_add, Finset.sum_add_distrib]
        -- Helper to collapse a single delta in a 4-sum cleanly:
        have hd_t : ∀ (g : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (a : Fin J₀ × Fin J),
            (∑ w, ∑ t, ∑ t', ∑ w', if t = a then g w t t' w' else 0) = ∑ w, ∑ t', ∑ w', g w a t' w' := fun g a => by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_eq_single a (fun t _ ht => by simp [ht]) (fun h0 => (h0 (Finset.mem_univ _)).elim)]
          simp
        have hd_w : ∀ (g : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ) (a : Fin J₀ × Fin J),
            (∑ w, ∑ t, ∑ t', ∑ w', if w = a then g w t t' w' else 0) = ∑ t, ∑ t', ∑ w', g a t t' w' := fun g a => by
          rw [Finset.sum_eq_single a (fun w _ hw => by simp [hw]) (fun h0 => (h0 (Finset.mem_univ _)).elim)]
          simp
        have hd_tp : ∀ (g : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
            (a : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J),
            (∑ w, ∑ t, ∑ t', ∑ w', if t' = a w t then g w t t' w' else 0) = ∑ w, ∑ t, ∑ w', g w t (a w t) w' := fun g a => by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single (a w t) (fun t' _ ht' => by simp [ht']) (fun h0 => (h0 (Finset.mem_univ _)).elim)]
          simp
        have hd_wp : ∀ (g : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → ℂ)
            (a : Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J → Fin J₀ × Fin J),
            (∑ w, ∑ t, ∑ t', ∑ w', if w' = a w t t' then g w t t' w' else 0) = ∑ w, ∑ t, ∑ t', g w t t' (a w t t') := fun g a => by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.sum_eq_single (a w t t') (fun w' _ hw' => if_neg hw') (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]
        have h_ite : ∀ (P : Prop) [Decidable P] (a b : ℂ), a * (if P then b else 0) = if P then a * b else 0 :=
          fun P _ a b => by split_ifs <;> ring
        have h_and : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (a : ℂ),
            (if P ∧ Q then a else 0) = if P then (if Q then a else 0) else 0 := fun P Q _ _ a => by
          by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
        have hrev4 : ∀ a b : Fin J₀,
            normCumulantArray J₀ m 4 ![u.1, v.1, b, a] = star (normCumulantArray J₀ m 4 ![u.1, a, b, v.1]) :=
          fun a b => hm4_rev u.1 a b v.1
        simp_rw [h_ite]
        -- Match each of the 14 summands one by one!
        have s1 : (∑ w, ∑ t, ∑ t', ∑ w', if t = u ∧ t' = u then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * ((p w : ℂ) * (p w' : ℂ)) else 0) =
            (∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) * (∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ)) := by
          simp_rw [h_and]; rw [hd_t]
          have : ∀ w, (∑ t', ∑ w', if t' = u then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w u v * ((p w : ℂ) * (p w' : ℂ)) else 0) =
              ∑ w', star (cellDressedTensor hl hJ χ u w' u v) * cellDressedTensor hl hJ ξ u w u v * ((p w : ℂ) * (p w' : ℂ)) := fun w => by
            rw [Finset.sum_eq_single u (fun t' _ ht' => by simp [ht']) (fun h0 => (h0 (Finset.mem_univ _)).elim)]; simp
          simp_rw [this, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ => by ring
        have s2 : (∑ w, ∑ t, ∑ t', ∑ w', if t = u ∧ w' = v then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * ((p w : ℂ) * (p t' : ℂ)) else 0) =
            (∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) * (∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ)) := by
          simp_rw [h_and]; rw [hd_t]
          have : ∀ w t', (∑ w', if w' = v then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w u v * ((p w : ℂ) * (p t' : ℂ)) else 0) =
              star (cellDressedTensor hl hJ χ u v t' v) * cellDressedTensor hl hJ ξ u w u v * ((p w : ℂ) * (p t' : ℂ)) := fun w t' => by
            rw [Finset.sum_eq_single v (fun w' _ hw' => if_neg hw') (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]
          simp_rw [this, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w _ => by ring
        have s3 : (∑ w, ∑ t, ∑ t', ∑ w', if t = u then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![t.1, v.1, t'.1, w'.1]) else 0) =
            (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
              star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) * (∑ w, cellDressedTensor hl hJ ξ u w u v * (p w : ℂ)) := by
          rw [hd_t]
          simp_rw [hrev4, Finset.sum_mul, Finset.mul_sum]
          trans (∑ w, ∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w u v *
              ((p w : ℂ) * (p t' : ℂ) * (p w' : ℂ) * star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])))
          · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w _ => by ring
        have s4 : (∑ w, ∑ t, ∑ t', ∑ w', if w = v ∧ t' = u then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * ((p t : ℂ) * (p w' : ℂ)) else 0) =
            (∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) * (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ)) := by
          simp_rw [h_and]; rw [hd_w]
          have : ∀ t, (∑ t', ∑ w', if t' = u then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u v t v * ((p t : ℂ) * (p w' : ℂ)) else 0) =
              ∑ w', star (cellDressedTensor hl hJ χ u w' u v) * cellDressedTensor hl hJ ξ u v t v * ((p t : ℂ) * (p w' : ℂ)) := fun t => by
            rw [Finset.sum_eq_single u (fun t' _ ht' => by simp [ht']) (fun h0 => (h0 (Finset.mem_univ _)).elim)]; simp
          simp_rw [this, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun t _ => by ring
        have s5 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = u then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) else 0) =
            (∑ w', star (cellDressedTensor hl hJ χ u w' u v) * (p w' : ℂ)) *
            (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := by
          rw [hd_tp _ (fun _ _ => u)]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          trans (∑ w, ∑ w', ∑ t, star (cellDressedTensor hl hJ χ u w' u v) * cellDressedTensor hl hJ ξ u w t v *
              ((p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))
          · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun w _ =>
              Finset.sum_congr rfl fun t _ => by ring
        have s6 : (∑ w, ∑ t, ∑ t', ∑ w', if w = v ∧ w' = v then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * ((p t : ℂ) * (p t' : ℂ)) else 0) =
            (∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) * (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ)) := by
          simp_rw [h_and]; rw [hd_w]
          have : ∀ t t', (∑ w', if w' = v then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u v t v * ((p t : ℂ) * (p t' : ℂ)) else 0) =
              star (cellDressedTensor hl hJ χ u v t' v) * cellDressedTensor hl hJ ξ u v t v * ((p t : ℂ) * (p t' : ℂ)) := fun t t' => by
            rw [Finset.sum_eq_single v (fun w' _ hw' => if_neg hw') (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]
          simp_rw [this, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => by ring
        have s7 : (∑ w, ∑ t, ∑ t', ∑ w', if w' = v then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1]) else 0) =
            (∑ t', star (cellDressedTensor hl hJ χ u v t' v) * (p t' : ℂ)) *
            (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := by
          rw [hd_wp _ (fun _ _ _ => v)]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          trans (∑ w, ∑ t', ∑ t, star (cellDressedTensor hl hJ χ u v t' v) * cellDressedTensor hl hJ ξ u w t v *
              ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))
          · refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w _ =>
              Finset.sum_congr rfl fun t _ => by ring
        have s8 : (∑ w, ∑ t, ∑ t', ∑ w', if w = v then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, v.1, t'.1, w'.1]) else 0) =
            (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
              star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) * (∑ t, cellDressedTensor hl hJ ξ u v t v * (p t : ℂ)) := by
          rw [hd_w]
          simp_rw [hrev4, Finset.sum_mul, Finset.mul_sum]
          trans (∑ t, ∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u v t v *
              ((p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])))
          · refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun t _ => by ring
        have s9 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = t ∧ w' = w then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v * ((p w : ℂ) * (p t : ℂ)) else 0) =
            ∑ w, ∑ t, star (cellDressedTensor hl hJ χ u w t v) * cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) := by
          simp_rw [h_and]; rw [hd_tp _ (fun _ t => t)]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_eq_single w (fun w' _ hw' => if_neg hw') (fun h0 => (h0 (Finset.mem_univ _)).elim), if_pos rfl]; ring
        have s10 : (∑ w, ∑ t, ∑ t', ∑ w', if w' = w then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1]) else 0) =
            ∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u w t' v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * normCumulantArray J₀ m 4 ![w.1, t.1, v.1, t'.1] := by
          rw [hd_wp _ (fun w _ _ => w)]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
        have s11 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = t then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t'.1, w'.1]) else 0) =
            ∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' t v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, w'.1] := by
          rw [hd_tp _ (fun _ t => t)]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w' _ => by ring
        have s12 : (∑ w, ∑ t, ∑ t', ∑ w',
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1])) =
            ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) * normCumulantArray J₀ m 6 ![u.1, w.1, t.1, v.1, t'.1, w'.1] := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ =>
            Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => by ring
        have s13 : (∑ w, ∑ t, ∑ t', ∑ w', if w' = t then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
                  normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1]) else 0) =
            ∑ w, ∑ t, ∑ t', star (cellDressedTensor hl hJ χ u t t' v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) *
              normCumulantArray J₀ m 3 ![u.1, w.1, t.1] * normCumulantArray J₀ m 3 ![t.1, v.1, t'.1] := by
          rw [hd_wp _ (fun _ t _ => t)]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
        have s14 : (∑ w, ∑ t, ∑ t', ∑ w', if t' = w then
              star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
                ((p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
                  normCumulantArray J₀ m 3 ![u.1, t'.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1]) else 0) =
            ∑ w, ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' w v) * cellDressedTensor hl hJ ξ u w t v *
              (p w : ℂ) * (p t : ℂ) * (p w' : ℂ) *
              normCumulantArray J₀ m 3 ![u.1, w.1, w'.1] * normCumulantArray J₀ m 3 ![w.1, t.1, v.1] := by
          rw [hd_tp _ (fun w _ => w)]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun w' _ => by ring
        rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]
      rw [hG_pull]
      -- Expand `(P1* + P2* + C4*) * (P1 + P2 + C4)` — ALL 8 terms cancel identically, leaving ONLY `- C4* * C4`!
      have hC4C4 : (∑ w', ∑ t', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
              star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1])) *
            (∑ w, ∑ t, cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) *
              normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) =
          ∑ w, ∑ t, ∑ t', ∑ w', star (cellDressedTensor hl hJ χ u w' t' v) * cellDressedTensor hl hJ ξ u w t v *
            (p w : ℂ) * (p t : ℂ) * (p t' : ℂ) * (p w' : ℂ) *
            (star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) *
             normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        -- Swap `(w', t', w, t)` to `(w, t, t', w')`!
        rw [Finset.sum_comm]
        trans (∑ w, ∑ t', ∑ t, ∑ w', star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
            star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) *
            (cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))
        · rw [Finset.sum_comm]
          trans (∑ w', ∑ w, ∑ t', ∑ t, star (cellDressedTensor hl hJ χ u w' t' v) * (p w' : ℂ) * (p t' : ℂ) *
              star (normCumulantArray J₀ m 4 ![u.1, w'.1, t'.1, v.1]) *
              (cellDressedTensor hl hJ ξ u w t v * (p w : ℂ) * (p t : ℂ) * normCumulantArray J₀ m 4 ![u.1, w.1, t.1, v.1]))
          · refine Finset.sum_congr rfl fun w' _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t' _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w' _ => by ring
      unfold modelDerivSixTermsC
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← hC4C4]; ring
    · -- `¬(0 < p u ∧ 0 < p v)`: since `p ≥ 0`, either `p u = 0` or `p v = 0`, so `p u * p v = 0`!
      rw [if_neg (fun h => hpos h.2), if_pos huv]
      have h0 : p u * p v = 0 := by
        by_cases hu : p u = 0
        · rw [hu, zero_mul]
        · have hpu : 0 < p u := lt_of_le_of_ne (hp_nn u) (Ne.symm hu)
          have hv : p v = 0 := le_antisymm (le_of_not_gt fun hpv => hpos ⟨hpu, hpv⟩) (hp_nn v)
          rw [hv, mul_zero]
      unfold modelDerivSixTermsC; dsimp only; rw [h0]; simp
  · rw [if_neg (fun h => huv h.1), if_neg huv]

end FifteenCacti

/-! ### Section 4: Diagonal Restoration (`u = v`), Flat-`κ₂` Operator Error, and Coarsening Excess (eq. (14a)) -/

section DiagAndCoarsening

/-- Abstract Lipschitz helper for `∫ w, ∫ w', F x w w' y * K ![z, w, w', t]` so Lean's `whnf`
never unfolds `nativeQCumulant_chebRep` inside `model_coarsening_excess_nonneg_and_le`. -/
private theorem doubleIntegral_kernel_lipschitz {lam : ℝ} (hl : 0 < lam) {R₁ : ℝ} (hR₁ : 1 < R₁)
    {K : (Fin 4 → ℝ) → ℝ} (cS : ChebRep lam 4 R₁ K)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} {MF : ℝ} (hMF_nn : 0 ≤ MF)
    (hF_cont : ContinuousOn (fun p : Fin 4 → ℝ => F (p 0) (p 1) (p 2) (p 3))
      (Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)))
    (hFbd : ∀ a b c d,
      a ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      b ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      c ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      d ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) → |F a b c d| ≤ MF)
    {x y z₁ t₁ z₂ t₂ : ℝ}
    (hx : x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hy : y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hz₁ : z₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht₁ : t₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (hz₂ : z₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (ht₂ : t₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    |(∫ w, ∫ w', F x w w' y * K ![z₁, w, w', t₁] ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ)) -
     (∫ w, ∫ w', F x w w' y * K ![z₂, w, w', t₂] ∂(qLaw hl : Measure ℝ) ∂(qLaw hl : Measure ℝ))| ≤
      ((1 + 4 / (R₁ - 1) ^ 2) / bohrRawRadius lam) * cS.norm * MF * (|z₁ - z₂| + |t₁ - t₂|) := by
  let μ : Measure ℝ := qLaw hl
  haveI : IsProbabilityMeasure μ := inferInstance
  let I := Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have hcont : ∀ (z t : ℝ), z ∈ I → t ∈ I →
      ContinuousOn (fun p : ℝ × ℝ => F x p.1 p.2 y * K ![z, p.1, p.2, t]) (I ×ˢ I) := fun z t hz ht => by
    have hmF : Continuous (fun p : ℝ × ℝ => (![x, p.1, p.2, y] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    have hmK : Continuous (fun p : ℝ × ℝ => (![z, p.1, p.2, t] : Fin 4 → ℝ)) :=
      continuous_pi fun i => by fin_cases i <;> dsimp -zetaDelta <;> fun_prop
    exact (hF_cont.comp hmF.continuousOn fun p hp i _ => by
        fin_cases i; exact hx; exact hp.1; exact hp.2; exact hy).mul
      ((cS.continuousOn_Icc hl hR₁).comp hmK.continuousOn fun p hp i _ => by
        fin_cases i; exact hz; exact hp.1; exact hp.2; exact ht)
  have hint1 : ∀ w ∈ I, Integrable (fun w' => F x w w' y * K ![z₁, w, w', t₁]) μ := fun w hw =>
    qLaw_integrable_of_continuousOn hl ((hcont z₁ t₁ hz₁ ht₁).comp (continuous_const.prodMk continuous_id).continuousOn
      fun w' hw' => ⟨hw, hw'⟩)
  have hint2 : ∀ w ∈ I, Integrable (fun w' => F x w w' y * K ![z₂, w, w', t₂]) μ := fun w hw =>
    qLaw_integrable_of_continuousOn hl ((hcont z₂ t₂ hz₂ ht₂).comp (continuous_const.prodMk continuous_id).continuousOn
      fun w' hw' => ⟨hw, hw'⟩)
  have hint_out1 : Integrable (fun w => ∫ w', F x w w' y * K ![z₁, w, w', t₁] ∂μ) μ :=
    qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (hcont z₁ t₁ hz₁ ht₁))
  have hint_out2 : Integrable (fun w => ∫ w', F x w w' y * K ![z₂, w, w', t₂] ∂μ) μ :=
    qLaw_integrable_of_continuousOn hl (qLaw_integral_continuousOn hl isCompact_Icc (hcont z₂ t₂ hz₂ ht₂))
  rw [← integral_sub hint_out1 hint_out2]
  refine abs_integral_le_integral_abs.trans ?_
  have hle_out : (∫ w, |(∫ w', F x w w' y * K ![z₁, w, w', t₁] ∂μ) -
        (∫ w', F x w w' y * K ![z₂, w, w', t₂] ∂μ)| ∂μ) ≤
      ∫ _ : ℝ, (((1 + 4 / (R₁ - 1) ^ 2) / bohrRawRadius lam) * cS.norm * MF * (|z₁ - z₂| + |t₁ - t₂|)) ∂μ := by
    refine integral_mono_ae (hint_out1.sub hint_out2).abs (integrable_const _)
      ((qLaw_ae_mem_Icc hl).mono fun w hw => ?_)
    dsimp only
    rw [← integral_sub (hint1 w hw) (hint2 w hw)]
    refine abs_integral_le_integral_abs.trans ?_
    have hle_in : (∫ w', |F x w w' y * K ![z₁, w, w', t₁] - F x w w' y * K ![z₂, w, w', t₂]| ∂μ) ≤
        ∫ _ : ℝ, (((1 + 4 / (R₁ - 1) ^ 2) / bohrRawRadius lam) * cS.norm * MF * (|z₁ - z₂| + |t₁ - t₂|)) ∂μ := by
      refine integral_mono_ae ((hint1 w hw).sub (hint2 w hw)).abs (integrable_const _)
        ((qLaw_ae_mem_Icc hl).mono fun w' hw' => ?_)
      dsimp only
      rw [← mul_sub, abs_mul]
      have hlip := cS.lipschitz hl hR₁
        (xs := ![z₁, w, w', t₁]) (ys := ![z₂, w, w', t₂])
        (fun i => by fin_cases i; exact hz₁; exact hw; exact hw'; exact ht₁)
        (fun i => by fin_cases i; exact hz₂; exact hw; exact hw'; exact ht₂)
      have hsum4 : (∑ i : Fin 4, |(![z₁, w, w', t₁] : Fin 4 → ℝ) i - (![z₂, w, w', t₂] : Fin 4 → ℝ) i|) =
          |z₁ - z₂| + |t₁ - t₂| := by simp [Fin.sum_univ_four]
      rw [hsum4] at hlip
      calc |F x w w' y| * |K ![z₁, w, w', t₁] - K ![z₂, w, w', t₂]|
          ≤ MF * (((1 + 4 / (R₁ - 1) ^ 2) / bohrRawRadius lam) * cS.norm * (|z₁ - z₂| + |t₁ - t₂|)) :=
            mul_le_mul (hFbd x w w' y hx hw hw' hy) hlip (abs_nonneg _) hMF_nn
        _ = _ := by ring
    exact hle_in.trans_eq (by simp)
  exact hle_out.trans_eq (by simp)

/-- **Exact Coarsening Excess Identity (eq. (14a), Kill Criterion #5):**
for any `hl : 0 < lam`, `hJ₀ : 0 < J₀`, `θ ≥ 0`, `h : ℕ`, `ξ : HeadIdx4 h → ℂ`, and any fixed
new-spectrum endpoints `x, y ∈ [-a, a]`, the coarse old-cell average `E₀ a_{θ,ξ}(x, ·; y, ·)` on
`coarseCellSet hl hJ₀ × coarseCellSet hl hJ₀` satisfies:
`0 ≤ excess`, `∫ ‖a‖² = ∫ ‖E₀ a‖² + excess`, and `excess ≤ C_a · d₀² · ‖ξ‖_{H^s}²` (independent of `h, θ, J₀`). -/
theorem model_coarsening_excess_nonneg_and_le {lam : ℝ} (hl : 0 < lam) {s : ℕ} (hs : 2 ≤ s) :
    ∃ C_a : ℝ, 0 < C_a ∧ ∀ {J₀ : ℕ} (hJ₀ : 0 < J₀) {θ : ℝ}, 0 ≤ θ →
      ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ) (x y : ℝ),
        x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        let μ : Measure ℝ := qLaw hl
        let ν : Measure (ℝ × ℝ) := μ.prod μ
        let S (p : Fin J₀ × Fin J₀) : Set (ℝ × ℝ) := coarseCellSet hl hJ₀ p.1 ×ˢ coarseCellSet hl hJ₀ p.2
        let a (ω : ℝ × ℝ) : ℂ := nativeFullAComplex hl θ ξ (x, ω.1) (y, ω.2)
        let avg (p : Fin J₀ × Fin J₀) : ℂ :=
          if ν.real (S p) = 0 then 0 else (ν.real (S p) : ℂ)⁻¹ * ∫ ω in S p, a ω ∂ν
        let aCoarse (ω : ℝ × ℝ) : ℂ := ∑ p : Fin J₀ × Fin J₀, Set.indicator (S p) (fun _ => avg p) ω
        let excess : ℝ := ∫ ω, ‖a ω - aCoarse ω‖ ^ 2 ∂ν
        0 ≤ excess ∧
        (∫ ω, ‖a ω‖ ^ 2 ∂ν) = (∫ ω, ‖aCoarse ω‖ ^ 2 ∂ν) + excess ∧
        excess ≤ C_a * coarseMeshDiam hl hJ₀ ^ 2 * hsNorm s ξ ^ 2 := by
  have hL : ∃ L_a : ℝ, 0 < L_a ∧ ∀ {θ : ℝ}, 0 ≤ θ → ∀ (h : ℕ) (ξ : HeadIdx4 h → ℂ) (x y : ℝ),
      x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      y ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
      ∀ z₁ t₁ z₂ t₂ : ℝ,
        z₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        t₁ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        z₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        t₂ ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        ‖nativeFullAComplex hl θ ξ (x, z₁) (y, t₁) - nativeFullAComplex hl θ ξ (x, z₂) (y, t₂)‖ ≤
          L_a * hsNorm s ξ * (|z₁ - z₂| + |t₁ - t₂|) := by
    have hR : 1 < chebR lam := chebR_gt_one hl
    let R₁ : ℝ := (1 + chebR lam) / 2
    have hR₁ : 1 < R₁ := by dsimp only [R₁]; linarith
    have hR₁_lt : R₁ < chebR lam := by dsimp only [R₁]; linarith
    let cK4 := nativeQCumulant_chebRep hl 4
    let M_c := markovChebFactor lam 4 R₁ (chebR lam) * cK4.norm
    have hR0 : 0 < chebR lam := lt_trans zero_lt_one hR
    have hMc_nn : 0 ≤ M_c := mul_nonneg (markovChebFactor_nonneg hl 4 (by linarith) hR0) (cK4.norm_nonneg hR0.le)
    let C_lip_R₁ : ℝ := (1 + 4 / (R₁ - 1) ^ 2) / bohrRawRadius lam
    have ha_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1
    have hClip_nn : 0 ≤ C_lip_R₁ := by dsimp only [C_lip_R₁]; positivity
    obtain ⟨C_emb, hCemb, hemb⟩ := evalHead4Real_abs_le hl hs
    let cG4 := nativeG4_chebRep hl
    have hG4_nn : 0 ≤ cG4.norm := cG4.norm_nonneg hR0.le
    let C_D : ℝ := cG4.norm * C_emb + 1
    have hCD_pos : 0 < C_D := by positivity
    have hCD : ∀ (h : ℕ) (u : HeadIdx4 h → ℝ) (a b c d : ℝ),
        a ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        b ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        c ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        d ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) →
        |fullDressedHead4 lam u a b c d| ≤
          C_D * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) := fun h u a b c d ha hb hc hd => by
      unfold fullDressedHead4; rw [abs_mul]
      have h4 : ∀ i : Fin 4, (![a, b, c, d] : Fin 4 → ℝ) i ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
        fun i => by fin_cases i; exact ha; exact hb; exact hc; exact hd
      have hG := cG4.eval_abs_le hl hR.le h4
      have hE := hemb h u ![a, b, c, d] h4
      calc |nativeGKernel lam a b * nativeGKernel lam b c * nativeGKernel lam c d * nativeGKernel lam d a| *
            |evalHead4Real lam u ![a, b, c, d]|
          ≤ cG4.norm * (C_emb * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)) :=
            mul_le_mul hG hE (abs_nonneg _) hG4_nn
        _ ≤ C_D * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2) := by
            dsimp only [C_D]; nlinarith [Real.sqrt_nonneg (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)]
    let L_a : ℝ := 8 * C_lip_R₁ * M_c * C_D + 1
    refine ⟨L_a, by positivity, fun {θ} hθ h ξ x y hx hy z₁ t₁ z₂ t₂ hz₁ ht₁ hz₂ ht₂ => ?_⟩
    obtain ⟨cS, hcS_norm⟩ := markovKernelSubset_chebRep hl ({1, 2} : Finset (Fin 4)) hR₁.le hR₁_lt hθ cK4
    have hdiff_real : ∀ u : HeadIdx4 h → ℝ,
        |nativeFullA hl θ (fullDressedHead4 lam u) (x, z₁) (y, t₁) -
         nativeFullA hl θ (fullDressedHead4 lam u) (x, z₂) (y, t₂)| ≤
        4 * C_lip_R₁ * M_c * (C_D * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)) *
          (|z₁ - z₂| + |t₁ - t₂|) := fun u => by
      let MF : ℝ := C_D * Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u m) ^ 2)
      have hMF_nn : 0 ≤ MF := mul_nonneg hCD_pos.le (Real.sqrt_nonneg _)
      unfold nativeFullA; dsimp only
      have hcancel : ∀ a b c₁ c₂ : ℝ, 4 * (a + b + c₁) - 4 * (a + b + c₂) = 4 * (c₁ - c₂) := fun _ _ _ _ => by ring
      rw [hcancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hdl := doubleIntegral_kernel_lipschitz hl hR₁ cS hMF_nn
        (fullDressedHead4_continuousOn hl u) (fun a b c d ha hb hc hd => hCD h u a b c d ha hb hc hd)
        hx hy hz₁ ht₁ hz₂ ht₂
      have h1 : C_lip_R₁ * cS.norm * MF * (|z₁ - z₂| + |t₁ - t₂|) ≤
          C_lip_R₁ * M_c * MF * (|z₁ - z₂| + |t₁ - t₂|) := by
        have hnn : 0 ≤ MF * (|z₁ - z₂| + |t₁ - t₂|) := mul_nonneg hMF_nn (by positivity)
        calc C_lip_R₁ * cS.norm * MF * (|z₁ - z₂| + |t₁ - t₂|)
            = (C_lip_R₁ * cS.norm) * (MF * (|z₁ - z₂| + |t₁ - t₂|)) := by ring
          _ ≤ (C_lip_R₁ * M_c) * (MF * (|z₁ - z₂| + |t₁ - t₂|)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcS_norm hClip_nn) hnn
          _ = C_lip_R₁ * M_c * MF * (|z₁ - z₂| + |t₁ - t₂|) := by ring
      exact (mul_le_mul_of_nonneg_left (hdl.trans h1) (by norm_num)).trans_eq (by ring)
    -- Combine real and imaginary parts of `nativeFullAComplex`!
    let u_re : HeadIdx4 h → ℝ := fun m => (ξ m).re
    let u_im : HeadIdx4 h → ℝ := fun m => (ξ m).im
    have hre_le : Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u_re m) ^ 2) ≤ hsNorm s ξ := by
      unfold hsNorm hsNormSq; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : ((ξ m).re) ^ 2 ≤ ‖ξ m‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact this
    have him_le : Real.sqrt (∑ m : HeadIdx4 h, (stdWeight s m.val) ^ 2 * (u_im m) ^ 2) ≤ hsNorm s ξ := by
      unfold hsNorm hsNormSq; refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : ((ξ m).im) ^ 2 ≤ ‖ξ m‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact this
    have htri := Complex.norm_le_abs_re_add_abs_im
      (nativeFullAComplex hl θ ξ (x, z₁) (y, t₁) - nativeFullAComplex hl θ ξ (x, z₂) (y, t₂))
    simp only [Complex.sub_re, Complex.sub_im, nativeFullAComplex] at htri
    have h1 := (hdiff_real u_re).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre_le hCD_pos.le) (by positivity)) (by positivity))
    have h2 := (hdiff_real u_im).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left him_le hCD_pos.le) (by positivity)) (by positivity))
    have h3 : ‖nativeFullAComplex hl θ ξ (x, z₁) (y, t₁) - nativeFullAComplex hl θ ξ (x, z₂) (y, t₂)‖ ≤
        8 * C_lip_R₁ * M_c * C_D * hsNorm s ξ * (|z₁ - z₂| + |t₁ - t₂|) := by
      dsimp only [u_re, u_im] at h1 h2
      have hsum : |nativeFullA hl θ (fullDressedHead4 lam fun m => (ξ m).re) (x, z₁) (y, t₁) -
            nativeFullA hl θ (fullDressedHead4 lam fun m => (ξ m).re) (x, z₂) (y, t₂)| +
          |nativeFullA hl θ (fullDressedHead4 lam fun m => (ξ m).im) (x, z₁) (y, t₁) -
            nativeFullA hl θ (fullDressedHead4 lam fun m => (ξ m).im) (x, z₂) (y, t₂)| ≤
          8 * C_lip_R₁ * M_c * C_D * hsNorm s ξ * (|z₁ - z₂| + |t₁ - t₂|) :=
        (add_le_add h1 h2).trans_eq (by ring)
      exact htri.trans hsum
    refine h3.trans ?_
    dsimp only [L_a]
    nlinarith [hsNorm_nonneg s ξ, abs_nonneg (z₁ - z₂), abs_nonneg (t₁ - t₂)]
  obtain ⟨A_s, B_s, hAs, hBs, hAB⟩ := nativeFullAB_head_uniform_bounds hl hs
  obtain ⟨L_a, hLa_pos, hLa⟩ := hL
  refine ⟨4 * L_a ^ 2, by positivity, fun {J₀} hJ₀ {θ} hθ h ξ x y hx hy => ?_⟩
  intro μ ν S a avg aCoarse excess
  haveI : IsProbabilityMeasure μ := inferInstance
  haveI : IsProbabilityMeasure ν := inferInstance
  have hSm : ∀ p : Fin J₀ × Fin J₀, MeasurableSet (S p) := fun p =>
    (show MeasurableSet (coarseCellSet hl hJ₀ p.1) from measurableSet_Ioc).prod
      (show MeasurableSet (coarseCellSet hl hJ₀ p.2) from measurableSet_Ioc)
  have hdisj : Pairwise fun p₁ p₂ : Fin J₀ × Fin J₀ => Disjoint (S p₁) (S p₂) := fun p₁ p₂ hne => by
    dsimp only
    rw [Set.disjoint_left]
    intro ω h1 h2
    by_cases hfst : p₁.1 = p₂.1
    · have hsnd : p₁.2 ≠ p₂.2 := fun hs => hne (Prod.ext hfst hs)
      exact Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hsnd) h1.2 h2.2
    · exact Set.disjoint_left.mp (coarseCellSet_disjoint hl hJ₀ hfst) h1.1 h2.1
  have hcov1 : ∀ᵐ x : ℝ ∂μ, x ∈ ⋃ α : Fin J₀, coarseCellSet hl hJ₀ α :=
    (qLaw_ae_mem_Ioc hl).mono fun x hx => Set.mem_iUnion.mpr (exists_mem_coarseCellSet_of_mem_Ioc hl hJ₀ hx)
  have hcover : ∀ᵐ ω ∂ν, ω ∈ ⋃ p : Fin J₀ × Fin J₀, S p := by
    have h1 : ∀ᵐ ω : ℝ × ℝ ∂ν, ω.1 ∈ ⋃ α : Fin J₀, coarseCellSet hl hJ₀ α :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hcov1
    have h2 : ∀ᵐ ω : ℝ × ℝ ∂ν, ω.2 ∈ ⋃ β : Fin J₀, coarseCellSet hl hJ₀ β :=
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hcov1
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [Set.mem_iUnion] at hω1 hω2 ⊢
    obtain ⟨α, hα⟩ := hω1; obtain ⟨β, hβ⟩ := hω2
    exact ⟨(α, β), ⟨hα, hβ⟩⟩
  have hI_ae : ∀ᵐ ω : ℝ × ℝ ∂ν, ω ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae (qLaw_ae_mem_Icc hl)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae (qLaw_ae_mem_Icc hl)
    filter_upwards [h1, h2] with ω hω1 hω2; exact ⟨hω1, hω2⟩
  have ha_cont : ContinuousOn a (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
    rw [Metric.continuousOn_iff]
    intro ω hω ε hε
    let K : ℝ := L_a * hsNorm s ξ * 2 + 1
    have hK : 0 < K := by have := hsNorm_nonneg s ξ; positivity
    refine ⟨ε / K, div_pos hε hK, fun ω' hω' hd => ?_⟩
    rw [dist_eq_norm]
    have hlip := hLa hθ h ξ x y hx hy ω'.1 ω'.2 ω.1 ω.2 hω'.1 hω'.2 hω.1 hω.2
    have h1 : |ω'.1 - ω.1| ≤ dist ω' ω := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have h2 : |ω'.2 - ω.2| ≤ dist ω' ω := by rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    calc ‖a ω' - a ω‖ ≤ L_a * hsNorm s ξ * (|ω'.1 - ω.1| + |ω'.2 - ω.2|) := hlip
      _ ≤ L_a * hsNorm s ξ * (dist ω' ω + dist ω' ω) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_nonneg hLa_pos.le (hsNorm_nonneg s ξ))
      _ ≤ K * dist ω' ω := by dsimp only [K]; nlinarith [dist_nonneg (x := ω') (y := ω)]
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hd hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hres : ν.restrict (Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
      Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam)) = ν := Measure.restrict_eq_self_of_ae_mem hI_ae
  have ha_meas : AEStronglyMeasurable a ν := by
    rw [← hres]; exact ha_cont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
  have ha_int : Integrable a ν :=
    Integrable.of_bound ha_meas (A_s * hsNorm s ξ) (hI_ae.mono fun ω hω => (hAB h θ hθ ξ x ω.1 y ω.2 hx hω.1 hy hω.2).1)
  have ha2_int : Integrable (fun ω => ‖a ω‖ ^ 2) ν :=
    Integrable.of_bound (ha_meas.norm.pow 2) ((A_s * hsNorm s ξ) ^ 2) (hI_ae.mono fun ω hω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAB h θ hθ ξ x ω.1 y ω.2 hx hω.1 hy hω.2).1 2)
  let S' : Fin (J₀ * J₀) → Set (ℝ × ℝ) := fun j => S (finProdFinEquiv.symm j)
  have hSm' : ∀ j, MeasurableSet (S' j) := fun j => hSm (finProdFinEquiv.symm j)
  have hdisj' : Pairwise fun i j => Disjoint (S' i) (S' j) := fun i j hij =>
    hdisj fun heq => hij (finProdFinEquiv.symm.injective heq)
  have hcover' : ∀ᵐ ω ∂ν, ω ∈ ⋃ j : Fin (J₀ * J₀), S' j :=
    hcover.mono fun ω hω => by
      rw [Set.mem_iUnion] at hω ⊢
      obtain ⟨p, hp⟩ := hω
      exact ⟨finProdFinEquiv p, by dsimp only [S']; rwa [Equiv.symm_apply_apply]⟩
  obtain ⟨h0, hpyth, hbd⟩ := coarsening_pythagorean_excess ν S' hSm' hdisj' hcover' ha_int ha2_int
  have haCoarse_eq : aCoarse = fun ω => ∑ j : Fin (J₀ * J₀),
      Set.indicator (S' j) (fun _ => if ν.real (S' j) = 0 then 0 else (ν.real (S' j) : ℂ)⁻¹ * ∫ ω in S' j, a ω ∂ν) ω := by
    funext ω; dsimp only [aCoarse, S', avg]
    exact (Equiv.sum_comp finProdFinEquiv.symm fun p : Fin J₀ × Fin J₀ =>
      Set.indicator (S p) (fun _ => if ν.real (S p) = 0 then 0 else (ν.real (S p) : ℂ)⁻¹ * ∫ ω in S p, a ω ∂ν) ω).symm
  have hexcess_eq : excess = ∫ ω, ‖a ω - (∑ j : Fin (J₀ * J₀),
      Set.indicator (S' j) (fun _ => if ν.real (S' j) = 0 then 0 else (ν.real (S' j) : ℂ)⁻¹ * ∫ ω in S' j, a ω ∂ν) ω)‖ ^ 2 ∂ν := by
    dsimp only [excess]; rw [haCoarse_eq]
  rw [hexcess_eq, haCoarse_eq]
  refine ⟨h0, hpyth, ?_⟩
  have hosc : ∀ j : Fin (J₀ * J₀), ∀ ω ∈ S' j, ∀ ω' ∈ S' j,
      ‖a ω - a ω'‖ ≤ (2 * L_a * hsNorm s ξ) * coarseMeshDiam hl hJ₀ := fun j ω hω ω' hω' => by
    let p := finProdFinEquiv.symm j
    have h1 := coarseCellSet_subset_Icc hl hJ₀ p.1 hω.1
    have h2 := coarseCellSet_subset_Icc hl hJ₀ p.2 hω.2
    have h1' := coarseCellSet_subset_Icc hl hJ₀ p.1 hω'.1
    have h2' := coarseCellSet_subset_Icc hl hJ₀ p.2 hω'.2
    have hdist_cell : ∀ (α : Fin J₀) {u v : ℝ}, u ∈ coarseCellSet hl hJ₀ α → v ∈ coarseCellSet hl hJ₀ α →
        |u - v| ≤ coarseMeshDiam hl hJ₀ := fun α {u v} hu hv => by
      have hw : coarseEndpoint hl hJ₀ (α.val + 1) α.isLt - coarseEndpoint hl hJ₀ α.val α.isLt.le ≤
          coarseMeshDiam hl hJ₀ := by
        rw [← width_eq_coarseEndpoint_sub hl hJ₀ α]; exact width_le_coarseMeshDiam hl hJ₀ α
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, hw]
    have hd1 : |ω.1 - ω'.1| ≤ coarseMeshDiam hl hJ₀ := hdist_cell p.1 hω.1 hω'.1
    have hd2 : |ω.2 - ω'.2| ≤ coarseMeshDiam hl hJ₀ := hdist_cell p.2 hω.2 hω'.2
    calc ‖a ω - a ω'‖ ≤ L_a * hsNorm s ξ * (|ω.1 - ω'.1| + |ω.2 - ω'.2|) :=
          hLa hθ h ξ x y hx hy ω.1 ω.2 ω'.1 ω'.2 h1 h2 h1' h2'
      _ ≤ L_a * hsNorm s ξ * (coarseMeshDiam hl hJ₀ + coarseMeshDiam hl hJ₀) :=
          mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (mul_nonneg hLa_pos.le (hsNorm_nonneg s ξ))
      _ = (2 * L_a * hsNorm s ξ) * coarseMeshDiam hl hJ₀ := by ring
  have hfin := hbd (2 * L_a * hsNorm s ξ) (coarseMeshDiam hl hJ₀)
    (mul_nonneg (mul_nonneg (by norm_num) hLa_pos.le) (hsNorm_nonneg s ξ)) (coarseMeshDiam_nonneg hl hJ₀) hosc
  have huniv : ν.real Set.univ = 1 := probReal_univ
  rw [huniv, mul_one] at hfin
  exact hfin.trans_eq (by ring)

end DiagAndCoarsening

end SixBirdsBH.Replica.Gravitational.WallChart

