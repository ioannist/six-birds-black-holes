import SixBirdsBH.Replica.Gravitational.BohrRateMoments

/-!
# Retained-Radiation Tagged Clock Limits, Smooth Weight Extension, and Born Posterior

Applies the existing Bohr tagged instrument and ensemble clock-limit theorems directly
(no new tick theory):
1. Pointwise positivity, zero-row implication, and `bohr_tagged_yes_return` identification
   for `[0, 1]`-valued probability tags.
2. Exact fixed-`D` averaged tick limits `P₁(δ)/δ → A_D` and `P₁₂(δ)/δ² → Q_D` as `δ ↓ 0`
   for arbitrary measurable real weights `χ₁, χ₂` bounded on the attained compact gap range,
   including weights supported up to and including zero frequency, by decomposing each weight
   into a scaled difference of two globally measurable `[0, 1]`-valued probability tags and
   using linearity/bilinearity of `bohrTagMap`.
3. Genuine Born posterior probability-measure and conditional-row-average identities via
   `bohrBornPosterior` strictly on the `[0, 1]` probability-tag branch, kept separate from
   the weighted ratio `(Q δ / A δ) / δ → Q_D / A_D` for signed test weights.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Matrix Filter MeasureTheory Set Real SixBirdsQGGR SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Recovery SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexOrder Matrix.Norms.L2Operator

set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

private local instance instMeasurableSpaceMatrixComplex_emitterTick {I : Type*} :
    MeasurableSpace (Matrix I I ℂ) := borel _
private local instance instBorelSpaceMatrixComplex_emitterTick {I : Type*} :
    BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

section DefinitionsAndAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Single-tick tagged yes-branch map (linear in `tag` and `X`). -/
def tickOneOp (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (tag : ℝ → ℝ)
    (X : Matrix I I ℂ) : Matrix I I ℂ :=
  bohrTagMap (fun k => finiteEmissionOperations E O g Ω δ (some k)) (fun k => tag k.val) X

/-- Infinitesimal tagged emission map (linear in `tag` and `X`). -/
def instOneOp (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (tag : ℝ → ℝ)
    (X : Matrix I I ℂ) : Matrix I I ℂ :=
  bohrTagMap (bohrEmissionOperator E O g Ω) (fun k => tag k.val) X

/-- Real-part trace weight of a single tagged tick at tick length `δ`. -/
def tickOneWeight (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (tag₁ : ℝ → ℝ)
    (X : Matrix I I ℂ) : ℝ :=
  (tickOneOp E O g Ω δ tag₁ X).trace.re

/-- Real-part trace weight of two successive tagged ticks at tick length `δ`. -/
def tickTwoWeight (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (tag₁ tag₂ : ℝ → ℝ)
    (X : Matrix I I ℂ) : ℝ :=
  (tickOneOp E O g Ω δ tag₂ (tickOneOp E O g Ω δ tag₁ X)).trace.re

/-- Real-part trace of the infinitesimal one-tag emission map. -/
def instOneRate (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (tag₁ : ℝ → ℝ)
    (X : Matrix I I ℂ) : ℝ :=
  (instOneOp E O g Ω tag₁ X).trace.re

/-- Real-part trace of the infinitesimal two-tag emission map. -/
def instTwoRate (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (tag₁ tag₂ : ℝ → ℝ)
    (X : Matrix I I ℂ) : ℝ :=
  (instOneOp E O g Ω tag₂ (instOneOp E O g Ω tag₁ X)).trace.re

theorem tickOneOp_eq_yes_branch (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (tag : ℝ → ℝ) (htag : ∀ k : EmissionFrequency E, tag k.val ∈ Icc (0 : ℝ) 1) (X : Matrix I I ℂ) :
    krausMap (fun k => (bohrTaggedInstrument E O g Ω hδ (fun k => tag k.val) htag).op (true, k)) X =
      tickOneOp E O g Ω δ tag X :=
  bohr_tagged_yes_return E O g Ω hδ (fun k => tag k.val) htag X

private theorem bohrTagMap_posSemidef {F : Type*} [Fintype F] (A : F → Matrix I I ℂ)
    {tag : F → ℝ} (htag : ∀ k, 0 ≤ tag k) {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    (bohrTagMap A tag X).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun k _ => ?_
  have h1 := hX.mul_mul_conjTranspose_same (A k)
  simpa [Complex.real_smul] using h1.smul (htag k)

private theorem posSemidef_eq_zero_of_trace_re_eq_zero {Y : Matrix I I ℂ}
    (hY : Y.PosSemidef) (htr : Y.trace.re = 0) : Y = 0 := by
  have heig_nn : ∀ i : I, 0 ≤ hY.isHermitian.eigenvalues i := hY.eigenvalues_nonneg
  have hsum : ∑ i : I, hY.isHermitian.eigenvalues i = 0 := by
    have ht := hY.isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re ht
    rw [Complex.re_sum] at hre
    exact hre.symm.trans htr
  have heig0 : ∀ i : I, hY.isHermitian.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => heig_nn j).mp hsum i (Finset.mem_univ i)
  have hspec := hY.isHermitian.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hY.isHermitian.eigenvalues : I → ℂ) = 0 := by
    ext i j; simp only [Matrix.diagonal_apply, Matrix.zero_apply, Function.comp_apply, heig0, map_zero, ite_self]
  rw [hspec, hdiag]
  simp

private theorem bohrTagMap_trace_re_nonneg {F : Type*} [Fintype F] (A : F → Matrix I I ℂ)
    {tag : F → ℝ} (htag : ∀ k, 0 ≤ tag k) {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ (bohrTagMap A tag X).trace.re := by
  have hP := bohrTagMap_posSemidef A htag hX
  have ht := hP.isHermitian.trace_eq_sum_eigenvalues
  have hre := congrArg Complex.re ht
  rw [Complex.re_sum] at hre
  rw [hre]; exact Finset.sum_nonneg fun i _ => hP.eigenvalues_nonneg i

private theorem bohrTagMap_input_zero {F : Type*} [Fintype F] (A : F → Matrix I I ℂ)
    (tag : F → ℝ) : bohrTagMap A tag 0 = 0 := by
  unfold bohrTagMap
  simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, Finset.sum_const_zero]

private theorem tick_weight_nonneg_and_null {F : Type*} [Fintype F]
    (A₁ A₂ : F → Matrix I I ℂ) {tag₁ tag₂ : F → ℝ}
    (h₁ : ∀ k, 0 ≤ tag₁ k) (h₂ : ∀ k, 0 ≤ tag₂ k)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ (bohrTagMap A₁ tag₁ X).trace.re ∧
    0 ≤ (bohrTagMap A₂ tag₂ (bohrTagMap A₁ tag₁ X)).trace.re ∧
    ((bohrTagMap A₁ tag₁ X).trace.re = 0 → (bohrTagMap A₂ tag₂ (bohrTagMap A₁ tag₁ X)).trace.re = 0) := by
  have hY : (bohrTagMap A₁ tag₁ X).PosSemidef := bohrTagMap_posSemidef A₁ h₁ hX
  refine ⟨bohrTagMap_trace_re_nonneg A₁ h₁ hX, bohrTagMap_trace_re_nonneg A₂ h₂ hY, fun h0 => ?_⟩
  rw [posSemidef_eq_zero_of_trace_re_eq_zero hY h0, bohrTagMap_input_zero, Matrix.trace_zero, Complex.zero_re]

theorem tickOneWeight_nonneg_and_null (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ)
    {tag₁ tag₂ : ℝ → ℝ} (h₁ : ∀ t, 0 ≤ tag₁ t) (h₂ : ∀ t, 0 ≤ tag₂ t)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ tickOneWeight E O g Ω δ tag₁ X ∧
    0 ≤ tickTwoWeight E O g Ω δ tag₁ tag₂ X ∧
    (tickOneWeight E O g Ω δ tag₁ X = 0 → tickTwoWeight E O g Ω δ tag₁ tag₂ X = 0) := by
  let A : EmissionFrequency E → Matrix I I ℂ := fun k => finiteEmissionOperations E O g Ω δ (some k)
  exact tick_weight_nonneg_and_null A A (tag₁ := fun k => tag₁ k.val) (tag₂ := fun k => tag₂ k.val)
    (fun k => h₁ k.val) (fun k => h₂ k.val) hX

theorem instOneRate_nonneg_and_null (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ)
    {tag₁ tag₂ : ℝ → ℝ} (h₁ : ∀ t, 0 ≤ tag₁ t) (h₂ : ∀ t, 0 ≤ tag₂ t)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) :
    0 ≤ instOneRate E O g Ω tag₁ X ∧
    0 ≤ instTwoRate E O g Ω tag₁ tag₂ X ∧
    (instOneRate E O g Ω tag₁ X = 0 → instTwoRate E O g Ω tag₁ tag₂ X = 0) := by
  let A : EmissionFrequency E → Matrix I I ℂ := bohrEmissionOperator E O g Ω
  exact tick_weight_nonneg_and_null A A (tag₁ := fun k => tag₁ k.val) (tag₂ := fun k => tag₂ k.val)
    (fun k => h₁ k.val) (fun k => h₂ k.val) hX

private theorem bohrTagMap_tag_sub_smul {F : Type*} [Fintype F] (A : F → Matrix I I ℂ)
    (c : ℝ) (f g : F → ℝ) (X : Matrix I I ℂ) :
    bohrTagMap A (fun k => c * f k - c * g k) X =
      (c : ℂ) • bohrTagMap A f X - (c : ℂ) • bohrTagMap A g X := by
  unfold bohrTagMap
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul,
    Complex.ofReal_sub, Complex.ofReal_mul]

private theorem bohrTagMap_input_sub {F : Type*} [Fintype F] (A : F → Matrix I I ℂ)
    (tag : F → ℝ) (X Y : Matrix I I ℂ) :
    bohrTagMap A tag (X - Y) = bohrTagMap A tag X - bohrTagMap A tag Y := by
  unfold bohrTagMap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]

private theorem bohrTagMap_congr_tag {F : Type*} [Fintype F] (A : F → Matrix I I ℂ)
    {f g : F → ℝ} (h : ∀ k, f k = g k) (X : Matrix I I ℂ) :
    bohrTagMap A f X = bohrTagMap A g X :=
  Finset.sum_congr rfl fun k _ => by rw [h k]

/-- Positive normalized part of a real weight `χ` at scale `M > 0`, globally in `[0, 1]`. -/
def posUnitTag (M : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ := min 1 (max 0 (χ t / M))

/-- Negative normalized part of a real weight `χ` at scale `M > 0`, globally in `[0, 1]`. -/
def negUnitTag (M : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ := min 1 (max 0 (-χ t / M))

theorem posUnitTag_mem (M : ℝ) (χ : ℝ → ℝ) (t : ℝ) : posUnitTag M χ t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem negUnitTag_mem (M : ℝ) (χ : ℝ → ℝ) (t : ℝ) : negUnitTag M χ t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem posUnitTag_measurable (M : ℝ) {χ : ℝ → ℝ} (hχ : Measurable χ) :
    Measurable (posUnitTag M χ) :=
  measurable_const.min (measurable_const.max (hχ.div_const M))

theorem negUnitTag_measurable (M : ℝ) {χ : ℝ → ℝ} (hχ : Measurable χ) :
    Measurable (negUnitTag M χ) :=
  measurable_const.min (measurable_const.max (hχ.neg.div_const M))

theorem unitTag_decomp {M : ℝ} (hM : 0 < M) {χ : ℝ → ℝ} {t : ℝ} (ht : |χ t| ≤ M) :
    M * posUnitTag M χ t - M * negUnitTag M χ t = χ t := by
  have hb := abs_le.mp ht
  unfold posUnitTag negUnitTag
  rcases le_total 0 (χ t) with h | h
  · have h1 : 0 ≤ χ t / M := div_nonneg h hM.le
    have h2 : χ t / M ≤ 1 := (div_le_one hM).mpr hb.2
    have h3 : -χ t / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le
    rw [max_eq_right h1, min_eq_right h2, max_eq_left h3, min_eq_right zero_le_one]
    field_simp [hM.ne']; ring
  · have h1 : χ t / M ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hM.le
    have h2 : 0 ≤ -χ t / M := div_nonneg (by linarith) hM.le
    have h3 : -χ t / M ≤ 1 := (div_le_one hM).mpr (by linarith)
    rw [max_eq_left h1, min_eq_right zero_le_one, max_eq_right h2, min_eq_right h3]
    field_simp [hM.ne']; ring

end DefinitionsAndAlgebra

section EnsembleLimits

variable {I W : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace W]

private theorem trace_re_measurable : Measurable (fun A : Matrix I I ℂ => A.trace.re) :=
  let hc : Continuous (fun A : Matrix I I ℂ => A.trace.re) :=
    Complex.continuous_re.comp (continuous_finset_sum _ fun i _ =>
      (continuous_id : Continuous (id : Matrix I I ℂ → Matrix I I ℂ)).matrix_elem i i)
  hc.measurable

private theorem trace_re_sub_smul (c : ℝ) (A B : Matrix I I ℂ) :
    ((c : ℂ) • A - (c : ℂ) • B).trace.re = c * A.trace.re - c * B.trace.re := by
  simp [Matrix.trace_sub, Matrix.trace_smul]

/-- Fixed-dimension ensemble tick limits and integrability for `[0, 1]`-valued probability tags,
together with genuine Born posterior identities via `bohrBornPosterior`. -/
theorem emitter_prob_tag_tick_limits (μ : Measure W) [IsFiniteMeasure μ]
    (E : W → I → ℝ) (O : W → Matrix I I ℂ) (ρ : W → Density I) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω)
    (hE : Measurable E) (hO : Measurable O) (hρ : Measurable fun s => (ρ s).matrix)
    (hO₄ : MemLp O 4 μ)
    (tag₁ tag₂ : ℝ → ℝ) (hm₁ : Measurable tag₁) (hm₂ : Measurable tag₂)
    (ht₁ : ∀ t, tag₁ t ∈ Icc (0 : ℝ) 1) (ht₂ : ∀ t, tag₂ t ∈ Icc (0 : ℝ) 1) :
    (∀ δ > 0, Integrable (fun s => tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix) μ) ∧
    (∀ δ > 0, Integrable (fun s => tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix) μ) ∧
    Integrable (fun s => instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix) μ ∧
    Integrable (fun s => instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix) μ ∧
    Tendsto (fun δ => (∫ s, tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix ∂μ) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix ∂μ)) ∧
    Tendsto (fun δ => (∫ s, tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix ∂μ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix ∂μ)) ∧
    (∀ fallback : ℝ, 0 < (∫ s, instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix ∂μ) →
      IsProbabilityMeasure (bohrBornPosterior μ (fun s => instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix)) ∧
      (∫ s, (if instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix = 0 then fallback
        else instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix /
          instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix)
        ∂bohrBornPosterior μ (fun s => instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix)) =
        (∫ s, instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix ∂μ) /
          (∫ s, instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix ∂μ) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 < (∫ s, tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix ∂μ) ∧
        IsProbabilityMeasure (bohrBornPosterior μ (fun s => tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix)) ∧
        (∫ s, (if tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix = 0 then fallback
          else tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix /
            tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix)
          ∂bohrBornPosterior μ (fun s => tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix)) =
          (∫ s, tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix ∂μ) /
            (∫ s, tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix ∂μ)) ∧
      Tendsto (fun δ =>
        ((∫ s, tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix ∂μ) /
          (∫ s, tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix ∂μ)) / δ)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ s, instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix ∂μ) /
          (∫ s, instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix ∂μ)))) := by
  obtain ⟨hMom1, hMom2⟩ := bohr_tagged_rate_moments μ E O ρ g hΩ hE hO hO₄
  have hM1 (δ : ℝ) : Measurable (fun s => tickOneOp (E s) (O s) g Ω δ tag₁ (ρ s).matrix) :=
    bohr_finite_tag_map_measurable E O (fun s => (ρ s).matrix) g Ω δ hE hO hρ hm₁
  have hM2 (δ : ℝ) : Measurable (fun s => tickOneOp (E s) (O s) g Ω δ tag₂
      (tickOneOp (E s) (O s) g Ω δ tag₁ (ρ s).matrix)) :=
    bohr_finite_tag_map_measurable E O _ g Ω δ hE hO (hM1 δ) hm₂
  have hL1 : Measurable (fun s => instOneOp (E s) (O s) g Ω tag₁ (ρ s).matrix) :=
    bohr_tag_map_measurable E O (fun s => (ρ s).matrix) g Ω hE hO hρ hm₁
  have hL2 : Measurable (fun s => instOneOp (E s) (O s) g Ω tag₂
      (instOneOp (E s) (O s) g Ω tag₁ (ρ s).matrix)) :=
    bohr_tag_map_measurable E O _ g Ω hE hO hL1 hm₂
  have htw1_m (δ : ℝ) : Measurable (fun s => tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix) :=
    trace_re_measurable.comp (hM1 δ)
  have htw2_m (δ : ℝ) : Measurable (fun s => tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix) :=
    trace_re_measurable.comp (hM2 δ)
  have hir1_m : Measurable (fun s => instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix) :=
    trace_re_measurable.comp hL1
  have hir2_m : Measurable (fun s => instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix) :=
    trace_re_measurable.comp hL2
  have habs_tr : ∀ X : Matrix I I ℂ, |X.trace.re| ≤ traceNorm X := fun X => by
    have hI : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
    have h₁ := (trace_pair_le_traceNorm (1 : Matrix I I ℂ) X).trans (mul_le_of_le_one_left (traceNorm_nonneg_all X) hI)
    have h₂ := (trace_pair_le_traceNorm (-1 : Matrix I I ℂ) X).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all X) (by rwa [norm_neg]))
    simp only [one_mul, neg_mul, Matrix.trace_neg, Complex.neg_re] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  have hbd1 : ∀ (δ : ℝ), 0 < δ → ∀ s, |tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix / δ| ≤
      ‖bohrEmissionRate (E s) (O s) g Ω‖ * traceNorm (ρ s).matrix := fun δ hδ s => by
    have hs : tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix / δ =
        (bohrTagMap (bohrScaledTaggedOperation (E s) (O s) g Ω δ) (fun k => tag₁ k.val) (ρ s).matrix).trace.re := by
      unfold tickOneWeight tickOneOp
      rw [bohr_actual_tag_map_scale (E s) (O s) g Ω hδ, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; field_simp [hδ.ne']
    rw [hs]
    exact (habs_tr _).trans (bohr_scaled_tag_map_rate_bound (E s) (O s) g Ω hδ _ (fun k => ht₁ k.val) _)
  have hbd2 : ∀ (δ : ℝ), 0 < δ → ∀ s, |tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix / δ ^ 2| ≤
      ‖bohrEmissionRate (E s) (O s) g Ω‖ ^ 2 * traceNorm (ρ s).matrix := fun δ hδ s => by
    have hs : tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix / δ ^ 2 =
        (bohrTagMap (bohrScaledTaggedOperation (E s) (O s) g Ω δ) (fun k => tag₂ k.val)
          (bohrTagMap (bohrScaledTaggedOperation (E s) (O s) g Ω δ) (fun k => tag₁ k.val) (ρ s).matrix)).trace.re := by
      unfold tickTwoWeight tickOneOp
      rw [bohr_actual_tag_map_scale (E s) (O s) g Ω hδ, bohr_actual_tag_map_scale (E s) (O s) g Ω hδ,
        bohr_tag_map_input_smul, smul_smul, ← Complex.ofReal_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq]; field_simp [hδ.ne']
    rw [hs]
    calc _ ≤ _ := habs_tr _
      _ ≤ ‖bohrEmissionRate (E s) (O s) g Ω‖ * traceNorm _ :=
          bohr_scaled_tag_map_rate_bound (E s) (O s) g Ω hδ _ (fun k => ht₂ k.val) _
      _ ≤ ‖bohrEmissionRate (E s) (O s) g Ω‖ * (‖bohrEmissionRate (E s) (O s) g Ω‖ * traceNorm (ρ s).matrix) :=
          mul_le_mul_of_nonneg_left (bohr_scaled_tag_map_rate_bound (E s) (O s) g Ω hδ _ (fun k => ht₁ k.val) _) (norm_nonneg _)
      _ = _ := by ring
  have hi_t1 : ∀ δ > 0, Integrable (fun s => tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix) μ := fun δ hδ =>
    (hMom1.const_mul δ).mono' (htw1_m δ).aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]; have := hbd1 δ hδ s; rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ] at this; linarith)
  have hi_t2 : ∀ δ > 0, Integrable (fun s => tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix) μ := fun δ hδ =>
    (hMom2.const_mul (δ ^ 2)).mono' (htw2_m δ).aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]; have := hbd2 δ hδ s
      rw [abs_div, abs_of_pos (sq_pos_of_pos hδ), div_le_iff₀ (sq_pos_of_pos hδ)] at this; linarith)
  have hi_l1 : Integrable (fun s => instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix) μ :=
    hMom1.mono' hir1_m.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]
      have hlim := (bohr_finite_tagged_rate_limits (E s) (O s) g Ω (fun k => tag₁ k.val) (fun k => tag₂ k.val) (ρ s).matrix).1
      exact le_of_tendsto hlim.abs (eventually_nhdsWithin_of_forall fun δ hδ => hbd1 δ hδ s))
  have hi_l2 : Integrable (fun s => instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix) μ :=
    hMom2.mono' hir2_m.aestronglyMeasurable (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs]
      have hlim := (bohr_finite_tagged_rate_limits (E s) (O s) g Ω (fun k => tag₁ k.val) (fun k => tag₂ k.val) (ρ s).matrix).2
      exact le_of_tendsto hlim.abs (eventually_nhdsWithin_of_forall fun δ hδ => hbd2 δ hδ s))
  obtain ⟨hlim1, hlim2⟩ := bohr_tagged_ensemble_rate_limits μ E O g Ω tag₁ tag₂ (fun s => (ρ s).matrix)
    ht₁ ht₂ (fun δ _ => (htw1_m δ).aestronglyMeasurable) (fun δ _ => (htw2_m δ).aestronglyMeasurable) hMom1 hMom2
  refine ⟨hi_t1, hi_t2, hi_l1, hi_l2, hlim1, hlim2, fun fallback hA0 => ?_⟩
  have hlnn : ∀ s, 0 ≤ instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix := fun s =>
    (instOneRate_nonneg_and_null _ _ _ _ (fun t => (ht₁ t).1) (fun t => (ht₂ t).1) (ρ s).positive).1
  have hlnull : ∀ s, instOneRate (E s) (O s) g Ω tag₁ (ρ s).matrix = 0 →
      instTwoRate (E s) (O s) g Ω tag₁ tag₂ (ρ s).matrix = 0 := fun s =>
    (instOneRate_nonneg_and_null _ _ _ _ (fun t => (ht₁ t).1) (fun t => (ht₂ t).1) (ρ s).positive).2.2
  have hcond := bohr_measurable_ensemble_conditional_limit μ E O (fun s => (ρ s).matrix) g Ω
    tag₁ tag₂ hE hO hρ hm₁ hm₂ ht₁ ht₂ hMom1 hMom2 hA0
  refine ⟨bohr_born_posterior_probability μ _ hi_l1 (ae_of_all _ hlnn) hA0,
    bohr_born_posterior_conditional μ _ _ hir1_m.aemeasurable (ae_of_all _ hlnn) (ae_of_all _ hlnull) hA0 fallback,
    ?_, hcond.2⟩
  filter_upwards [eventually_mem_nhdsWithin, hcond.1] with δ hδ hAδ
  have htnn : ∀ s, 0 ≤ tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix := fun s =>
    (tickOneWeight_nonneg_and_null _ _ _ _ _ (fun t => (ht₁ t).1) (fun t => (ht₂ t).1) (ρ s).positive).1
  have htnull : ∀ s, tickOneWeight (E s) (O s) g Ω δ tag₁ (ρ s).matrix = 0 →
      tickTwoWeight (E s) (O s) g Ω δ tag₁ tag₂ (ρ s).matrix = 0 := fun s =>
    (tickOneWeight_nonneg_and_null _ _ _ _ _ (fun t => (ht₁ t).1) (fun t => (ht₂ t).1) (ρ s).positive).2.2
  exact ⟨hAδ, bohr_born_posterior_probability μ _ (hi_t1 δ hδ) (ae_of_all _ htnn) hAδ,
    bohr_born_posterior_conditional μ _ _ (htw1_m δ).aemeasurable (ae_of_all _ htnn) (ae_of_all _ htnull) hAδ fallback⟩

/-- Fixed-dimension ensemble tick limits for arbitrary measurable real weights `χ₁, χ₂`
(including weights reaching zero frequency) bounded on the attained transition-gap range,
derived directly by bilinear decomposition into `[0, 1]`-valued probability tags. -/
theorem emitter_general_tag_tick_limits (μ : Measure W) [IsFiniteMeasure μ]
    (E : W → I → ℝ) (O : W → Matrix I I ℂ) (ρ : W → Density I) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω)
    (hE : Measurable E) (hO : Measurable O) (hρ : Measurable fun s => (ρ s).matrix)
    (hO₄ : MemLp O 4 μ)
    (χ₁ χ₂ : ℝ → ℝ) (hm₁ : Measurable χ₁) (hm₂ : Measurable χ₂)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hb₁ : ∀ᵐ s ∂μ, ∀ i j : I, 0 < E s i - E s j → |χ₁ (E s i - E s j)| ≤ M₁)
    (hb₂ : ∀ᵐ s ∂μ, ∀ i j : I, 0 < E s i - E s j → |χ₂ (E s i - E s j)| ≤ M₂) :
    Integrable (fun s => instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix) μ ∧
    Integrable (fun s => instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix) μ ∧
    Tendsto (fun δ => (∫ s, tickOneWeight (E s) (O s) g Ω δ χ₁ (ρ s).matrix ∂μ) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix ∂μ)) ∧
    Tendsto (fun δ => (∫ s, tickTwoWeight (E s) (O s) g Ω δ χ₁ χ₂ (ρ s).matrix ∂μ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix ∂μ)) ∧
    (0 < (∫ s, instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix ∂μ) →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (∫ s, tickOneWeight (E s) (O s) g Ω δ χ₁ (ρ s).matrix ∂μ)) ∧
      Tendsto (fun δ =>
        ((∫ s, tickTwoWeight (E s) (O s) g Ω δ χ₁ χ₂ (ρ s).matrix ∂μ) /
          (∫ s, tickOneWeight (E s) (O s) g Ω δ χ₁ (ρ s).matrix ∂μ)) / δ)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((∫ s, instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix ∂μ) /
          (∫ s, instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix ∂μ)))) := by
  let t1p := posUnitTag M₁ χ₁; let t1n := negUnitTag M₁ χ₁
  let t2p := posUnitTag M₂ χ₂; let t2n := negUnitTag M₂ χ₂
  have hpp := emitter_prob_tag_tick_limits μ E O ρ g hΩ hE hO hρ hO₄ t1p t2p
    (posUnitTag_measurable M₁ hm₁) (posUnitTag_measurable M₂ hm₂) (posUnitTag_mem M₁ χ₁) (posUnitTag_mem M₂ χ₂)
  have hpn := emitter_prob_tag_tick_limits μ E O ρ g hΩ hE hO hρ hO₄ t1p t2n
    (posUnitTag_measurable M₁ hm₁) (negUnitTag_measurable M₂ hm₂) (posUnitTag_mem M₁ χ₁) (negUnitTag_mem M₂ χ₂)
  have hnp := emitter_prob_tag_tick_limits μ E O ρ g hΩ hE hO hρ hO₄ t1n t2p
    (negUnitTag_measurable M₁ hm₁) (posUnitTag_measurable M₂ hm₂) (negUnitTag_mem M₁ χ₁) (posUnitTag_mem M₂ χ₂)
  have hnn := emitter_prob_tag_tick_limits μ E O ρ g hΩ hE hO hρ hO₄ t1n t2n
    (negUnitTag_measurable M₁ hm₁) (negUnitTag_measurable M₂ hm₂) (negUnitTag_mem M₁ χ₁) (negUnitTag_mem M₂ χ₂)
  have hlin1 : ∀ (s : W) (A : EmissionFrequency (E s) → Matrix I I ℂ) (X : Matrix I I ℂ),
      (∀ i j, 0 < E s i - E s j → |χ₁ (E s i - E s j)| ≤ M₁) →
      bohrTagMap A (fun k => χ₁ k.val) X =
        (M₁ : ℂ) • bohrTagMap A (fun k => t1p k.val) X - (M₁ : ℂ) • bohrTagMap A (fun k => t1n k.val) X := by
    intro s A X hs
    rw [← bohrTagMap_tag_sub_smul]
    refine bohrTagMap_congr_tag A (fun k => ?_) X
    obtain ⟨hk, i, j, hij⟩ := mem_emission_frequencies.mp k.prop
    rw [← hij] at hk ⊢; exact (unitTag_decomp hM₁ (hs i j hk)).symm
  have hlin2 : ∀ (s : W) (A : EmissionFrequency (E s) → Matrix I I ℂ) (X : Matrix I I ℂ),
      (∀ i j, 0 < E s i - E s j → |χ₂ (E s i - E s j)| ≤ M₂) →
      bohrTagMap A (fun k => χ₂ k.val) X =
        (M₂ : ℂ) • bohrTagMap A (fun k => t2p k.val) X - (M₂ : ℂ) • bohrTagMap A (fun k => t2n k.val) X := by
    intro s A X hs
    rw [← bohrTagMap_tag_sub_smul]
    refine bohrTagMap_congr_tag A (fun k => ?_) X
    obtain ⟨hk, i, j, hij⟩ := mem_emission_frequencies.mp k.prop
    rw [← hij] at hk ⊢; exact (unitTag_decomp hM₂ (hs i j hk)).symm
  have hbilin : ∀ (s : W) (A : EmissionFrequency (E s) → Matrix I I ℂ) (X : Matrix I I ℂ),
      (∀ i j, 0 < E s i - E s j → |χ₁ (E s i - E s j)| ≤ M₁) →
      (∀ i j, 0 < E s i - E s j → |χ₂ (E s i - E s j)| ≤ M₂) →
      (bohrTagMap A (fun k => χ₂ k.val) (bohrTagMap A (fun k => χ₁ k.val) X)).trace.re =
        M₁ * M₂ * (((bohrTagMap A (fun k => t2p k.val) (bohrTagMap A (fun k => t1p k.val) X)).trace.re -
          (bohrTagMap A (fun k => t2n k.val) (bohrTagMap A (fun k => t1p k.val) X)).trace.re) -
         ((bohrTagMap A (fun k => t2p k.val) (bohrTagMap A (fun k => t1n k.val) X)).trace.re -
          (bohrTagMap A (fun k => t2n k.val) (bohrTagMap A (fun k => t1n k.val) X)).trace.re)) := by
    intro s A X hs1 hs2
    rw [hlin1 s A X hs1, bohrTagMap_input_sub, bohr_tag_map_input_smul, bohr_tag_map_input_smul,
      trace_re_sub_smul, hlin2 s A _ hs2, hlin2 s A _ hs2, trace_re_sub_smul, trace_re_sub_smul]
    ring
  have hae_l1 : (fun s => instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix) =ᵐ[μ]
      fun s => M₁ * instOneRate (E s) (O s) g Ω t1p (ρ s).matrix -
        M₁ * instOneRate (E s) (O s) g Ω t1n (ρ s).matrix :=
    hb₁.mono fun s hs1 => by dsimp only; unfold instOneRate instOneOp; rw [hlin1 s _ _ hs1, trace_re_sub_smul]
  have hae_l2 : (fun s => instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix) =ᵐ[μ]
      fun s => M₁ * M₂ * (((instTwoRate (E s) (O s) g Ω t1p t2p (ρ s).matrix -
        instTwoRate (E s) (O s) g Ω t1p t2n (ρ s).matrix)) -
       (instTwoRate (E s) (O s) g Ω t1n t2p (ρ s).matrix -
        instTwoRate (E s) (O s) g Ω t1n t2n (ρ s).matrix)) :=
    (hb₁.and hb₂).mono fun s ⟨hs1, hs2⟩ => hbilin s _ _ hs1 hs2
  have hi_l1 : Integrable (fun s => instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix) μ :=
    ((hpp.2.2.1.const_mul M₁).sub (hnp.2.2.1.const_mul M₁)).congr hae_l1.symm
  have hi_l2 : Integrable (fun s => instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix) μ :=
    (((hpp.2.2.2.1.sub hpn.2.2.2.1).sub (hnp.2.2.2.1.sub hnn.2.2.2.1)).const_mul (M₁ * M₂)).congr hae_l2.symm
  have hint_l1 : (∫ s, instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix ∂μ) =
      M₁ * (∫ s, instOneRate (E s) (O s) g Ω t1p (ρ s).matrix ∂μ) -
        M₁ * (∫ s, instOneRate (E s) (O s) g Ω t1n (ρ s).matrix ∂μ) := by
    rw [integral_congr_ae hae_l1, integral_sub (hpp.2.2.1.const_mul M₁) (hnp.2.2.1.const_mul M₁),
      integral_const_mul, integral_const_mul]
  have hint_4 : ∀ (f1 f2 f3 f4 : W → ℝ), Integrable f1 μ → Integrable f2 μ → Integrable f3 μ → Integrable f4 μ →
      (∫ s, M₁ * M₂ * ((f1 s - f2 s) - (f3 s - f4 s)) ∂μ) =
        M₁ * M₂ * (((∫ s, f1 s ∂μ) - (∫ s, f2 s ∂μ)) - ((∫ s, f3 s ∂μ) - (∫ s, f4 s ∂μ))) := by
    intro f1 f2 f3 f4 h1 h2 h3 h4
    rw [integral_const_mul]
    congr 1
    exact (integral_sub (h1.sub h2) (h3.sub h4)).trans
      (by simp only [Pi.sub_apply]; rw [integral_sub h1 h2, integral_sub h3 h4])
  have hint_l2 : (∫ s, instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix ∂μ) =
      M₁ * M₂ * (((∫ s, instTwoRate (E s) (O s) g Ω t1p t2p (ρ s).matrix ∂μ) -
        (∫ s, instTwoRate (E s) (O s) g Ω t1p t2n (ρ s).matrix ∂μ)) -
       ((∫ s, instTwoRate (E s) (O s) g Ω t1n t2p (ρ s).matrix ∂μ) -
        (∫ s, instTwoRate (E s) (O s) g Ω t1n t2n (ρ s).matrix ∂μ))) := by
    rw [integral_congr_ae hae_l2]
    exact hint_4 _ _ _ _ hpp.2.2.2.1 hpn.2.2.2.1 hnp.2.2.2.1 hnn.2.2.2.1
  have hlim1 : Tendsto (fun δ => (∫ s, tickOneWeight (E s) (O s) g Ω δ χ₁ (ρ s).matrix ∂μ) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, instOneRate (E s) (O s) g Ω χ₁ (ρ s).matrix ∂μ)) := by
    rw [hint_l1]
    refine ((hpp.2.2.2.2.1.const_mul M₁).sub (hnp.2.2.2.2.1.const_mul M₁)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    have hae : (fun s => tickOneWeight (E s) (O s) g Ω δ χ₁ (ρ s).matrix) =ᵐ[μ]
        fun s => M₁ * tickOneWeight (E s) (O s) g Ω δ t1p (ρ s).matrix -
          M₁ * tickOneWeight (E s) (O s) g Ω δ t1n (ρ s).matrix :=
      hb₁.mono fun s hs1 => by dsimp only; unfold tickOneWeight tickOneOp; rw [hlin1 s _ _ hs1, trace_re_sub_smul]
    rw [integral_congr_ae hae, integral_sub ((hpp.1 δ hδ').const_mul M₁) ((hnp.1 δ hδ').const_mul M₁),
      integral_const_mul, integral_const_mul]; ring
  have hlim2 : Tendsto (fun δ => (∫ s, tickTwoWeight (E s) (O s) g Ω δ χ₁ χ₂ (ρ s).matrix ∂μ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, instTwoRate (E s) (O s) g Ω χ₁ χ₂ (ρ s).matrix ∂μ)) := by
    rw [hint_l2]
    refine ((((hpp.2.2.2.2.2.1.sub hpn.2.2.2.2.2.1).sub
      (hnp.2.2.2.2.2.1.sub hnn.2.2.2.2.2.1)).const_mul (M₁ * M₂))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    have hae : (fun s => tickTwoWeight (E s) (O s) g Ω δ χ₁ χ₂ (ρ s).matrix) =ᵐ[μ]
        fun s => M₁ * M₂ * ((tickTwoWeight (E s) (O s) g Ω δ t1p t2p (ρ s).matrix -
          tickTwoWeight (E s) (O s) g Ω δ t1p t2n (ρ s).matrix) -
         (tickTwoWeight (E s) (O s) g Ω δ t1n t2p (ρ s).matrix -
          tickTwoWeight (E s) (O s) g Ω δ t1n t2n (ρ s).matrix)) :=
      (hb₁.and hb₂).mono fun s ⟨hs1, hs2⟩ => hbilin s _ _ hs1 hs2
    rw [integral_congr_ae hae, hint_4 _ _ _ _ (hpp.2.1 δ hδ') (hpn.2.1 δ hδ') (hnp.2.1 δ hδ') (hnn.2.1 δ hδ')]; ring
  refine ⟨hi_l1, hi_l2, hlim1, hlim2, fun hA0 => ?_⟩
  have hpos_div : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (∫ s, tickOneWeight (E s) (O s) g Ω δ χ₁ (ρ s).matrix ∂μ) / δ :=
    hlim1.eventually (Ioi_mem_nhds hA0)
  refine ⟨by filter_upwards [eventually_mem_nhdsWithin, hpos_div] with δ hδ hd; exact (div_pos_iff_of_pos_right hδ).mp hd, ?_⟩
  refine (hlim2.div hlim1 hA0.ne').congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  dsimp only [Pi.div_apply]
  field_simp [hδ'.ne']

end EnsembleLimits

end SixBirdsBH.Replica.Gravitational.WallChart
