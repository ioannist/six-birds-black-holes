import SixBirdsBH.Replica.Scrambling.NativeDensity
import SixBirdsBH.Replica.Scrambling.HaarSmallBall
import SixBirdsBH.Evaporation.EntropyBounds
import SixBirdsBH.Limits.NativeNearestGrid
import SixBirdsBH.Prediction.EntropyConditional.Rows
import SixBirdsBH.Prediction.ScheduleSaturation
import SixBirdsBH.Foundation.ClockLaw

/-! The near-identity branch of the selected Marolf–Maxfield native law. -/
noncomputable section
open scoped BigOperators ENNReal Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory Measure

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.NativeNearestGrid
open SixBirdsBH.Information SixBirdsBH.Prediction.EntropyConditional
open SixBirdsBH.Singularity.Crowding (TV)

variable {W : Type*} [Fintype W] [DecidableEq W]

local instance selectedMeasurable (K : Type*) : MeasurableSpace (CMatrix K K) := borel _
local instance selectedBorel (K : Type*) : BorelSpace (CMatrix K K) := ⟨rfl⟩

def nearIdentityBall : Set (Matrix.unitaryGroup (Basis W) ℂ) :=
  {U | ‖U.val - (1 : CMatrix (Basis W) (Basis W))‖ < 1 / 256}

/-- The explicit lower probability used for the selected source at dimension `N`. -/
def selectedFirstMassBound (N : ℕ) : ℝ :=
  (1 + 1024 * Real.sqrt (N : ℝ))⁻¹ ^ (2 * N ^ 2)

/-- Positive mass in the actual pushforward of the relative Haar law. The
radius is the first-emission radius of the selected source. -/
theorem selected_native_near_identity {k : ℕ} (L : Fin k → ℕ)
    (word : (i : Fin k) → NativeWord W (L i))
    (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select)
    (hN : 32 ≤ Fintype.card (Basis W))
    (close : ∀ U, phaseClose (1 / (16 * Fintype.card (Basis W) : ℝ))
      (nativeWordMatrix (word (select U))) U.val) :
    0 < frameHaar (nearIdentityBall (W := W)) ∧ frameHaar (nearIdentityBall (W := W)) ≤
      (frameHaar.map select) {i | phaseClose (3 / 512) (nativeWordMatrix (word i)) 1} := by
  have hA : IsOpen (nearIdentityBall (W := W)) :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hne : (nearIdentityBall (W := W)).Nonempty :=
    ⟨1, by change ‖(1 : CMatrix (Basis W) (Basis W)) - 1‖ < _; norm_num⟩
  haveI : IsHaarMeasure (frameHaar (I := Basis W)) := by unfold frameHaar; infer_instance
  refine ⟨hA.measure_pos (frameHaar (I := Basis W)) hne, ?_⟩
  rw [Measure.map_apply hm MeasurableSet.of_discrete]
  apply measure_mono
  intro U hU
  obtain ⟨z, hz, hzclose⟩ := close U
  refine ⟨z, hz, ?_⟩
  have hN' : (32 : ℝ) ≤ Fintype.card (Basis W) := by exact_mod_cast hN
  have hη : 1 / (16 * Fintype.card (Basis W) : ℝ) ≤ 1 / 512 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hnorm : ‖z • (U.val - 1)‖ < 1 / 256 := by
    change ‖U.val - (1 : CMatrix (Basis W) (Basis W))‖ < 1 / 256 at hU
    simpa [norm_smul, hz] using hU
  calc
    ‖nativeWordMatrix (word (select U)) - z • (1 : CMatrix (Basis W) (Basis W))‖ =
        ‖(nativeWordMatrix (word (select U)) - z • U.val) + z • (U.val - 1)‖ := by
      rw [smul_sub]; abel_nf
    _ ≤ _ := norm_add_le _ _
    _ < 3 / 512 := by linarith

variable {J : Type*} [Fintype J] [DecidableEq J]

private def excitedWire : CMatrix (Qubit × J) (Qubit × J) :=
  Matrix.diagonal fun p => if p.1 = 1 then 1 else 0

private theorem excitedWire_norm : ‖excitedWire (J := J)‖ ≤ 1 := by
  rw [excitedWire, Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun p => by split <;> simp

omit [Fintype J] in
private theorem excitedWire_adjoint : (excitedWire (J := J))ᴴ = excitedWire := by
  rw [excitedWire, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  split <;> simp_all

private theorem excitedWire_sq : excitedWire (J := J) * excitedWire = excitedWire := by
  rw [excitedWire, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split <;> simp_all

private theorem excitedWire_probability (ρ : Density (Qubit × J)) :
    (Matrix.trace (excitedWire * ρ.matrix)).re = (ρ.marginalRight.matrix 1 1).re := by
  simp only [excitedWire, Density.marginalRight, partialTraceRight, Matrix.trace, Matrix.diag,
    Matrix.diagonal_mul, Fintype.sum_prod_type, Fin.sum_univ_two,
    zero_ne_one, if_false, if_true, zero_mul, one_mul, Finset.sum_const_zero, zero_add]

private theorem zero_population_lower_purity (ρ : Density Qubit) :
    ((ρ.matrix 0 0).re)^2 ≤ purity ρ := by
  simp only [purity, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have h00 : star (ρ.matrix 0 0) = ρ.matrix 0 0 := ρ.positive.1.apply 0 0
  have h11 : star (ρ.matrix 1 1) = ρ.matrix 1 1 := ρ.positive.1.apply 1 1
  have h01 : star (ρ.matrix 0 1) = ρ.matrix 1 0 := ρ.positive.1.apply 1 0
  have hi00 : (ρ.matrix 0 0).im = 0 := by
    have h := congrArg Complex.im h00
    simp at h
    linarith
  have hi11 : (ρ.matrix 1 1).im = 0 := by
    have h := congrArg Complex.im h11
    simp at h
    linarith
  rw [← h01]
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    hi00, hi11, mul_zero, sub_zero]
  nlinarith [sq_nonneg (ρ.matrix 1 1).re, sq_nonneg (ρ.matrix 0 1).re, sq_nonneg (ρ.matrix 0 1).im]

set_option maxHeartbeats 600000 in
private theorem blank_emission_excitation_bound (ρ : Density (Qubit × J))
    (hblank : ∀ j b, ρ.matrix (1, j) b = 0)
    (U : Matrix.unitaryGroup (Qubit × J) ℂ) (hU : phaseClose (3 / 512) U.val 1) :
    ((ρ.encode U.val U.property.1).marginalRight.matrix 1 1).re ≤ (3 / 512 : ℝ)^2 := by
  obtain ⟨z, _, hclose⟩ := hU
  let D := excitedWire * (U.val - z • (1 : CMatrix (Qubit × J) (Qubit × J)))
  let out := ρ.encode U.val U.property.1
  have hD : ‖D‖ ≤ 3 / 512 := by
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) excitedWire_norm)).trans hclose.le
  have hzero : excitedWire * ρ.matrix = 0 := by
    rw [excitedWire]
    apply Matrix.ext
    intro p q
    rw [Matrix.diagonal_mul]
    change (if p.1 = 1 then 1 else 0) * ρ.matrix p q = 0
    by_cases h : p.1 = 1
    · have hp : p = (1, p.2) := Prod.ext h rfl
      rw [if_pos h, one_mul, hp, hblank]
    · rw [if_neg h, zero_mul]
  have hmul : D * ρ.matrix = excitedWire * (U.val * ρ.matrix) := by
    dsimp only [D]
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_smul, hzero, smul_zero, sub_zero]
  have hright : ρ.matrix * Dᴴ = ρ.matrix * U.valᴴ * excitedWire := by
    simpa [Matrix.conjTranspose_mul, ρ.positive.1.eq, excitedWire_adjoint, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hmul
  have houtput : (Matrix.trace (D * ρ.matrix * Dᴴ)).re = (out.marginalRight.matrix 1 1).re := by
    have hcompress : D * ρ.matrix * Dᴴ = (excitedWire * out.matrix) * excitedWire := calc
      _ = D * (ρ.matrix * Dᴴ) := Matrix.mul_assoc _ _ _
      _ = D * (ρ.matrix * U.valᴴ * excitedWire) := by rw [hright]
      _ = ((D * ρ.matrix) * U.valᴴ) * excitedWire := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmul]; simp only [out, Density.encode, Matrix.mul_assoc]
    rw [hcompress, Matrix.trace_mul_comm, ← Matrix.mul_assoc, excitedWire_sq, excitedWire_probability]
  have hnormρ : traceNorm ρ.matrix = 1 := by
    rw [traceNorm, CFC.abs_of_nonneg ρ.matrix (Matrix.nonneg_iff_posSemidef.mpr ρ.positive), ρ.trace_one]
    simp
  have ht := trace_pair_le_traceNorm (Dᴴ * D) ρ.matrix
  rw [hnormρ, mul_one, ← Matrix.trace_mul_cycle D ρ.matrix Dᴴ] at ht
  change (out.marginalRight.matrix 1 1).re ≤ _
  rw [← houtput]
  calc
    _ ≤ ‖Dᴴ * D‖ := ht
    _ ≤ ‖D‖ ^ 2 := by rw [pow_two]; simpa [Matrix.l2_opNorm_conjTranspose] using norm_mul_le Dᴴ D
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hD _

private theorem low_excitation_bin (ρ : Density Qubit) (h : (ρ.matrix 1 1).re ≤ (3 / 512 : ℝ)^2) :
    509 / 512 ≤ (ρ.matrix 0 0).re ∧
      3 / 4 < purity ρ ∧ nearestGridIndex 1 (renyiTwoBits ρ) = 0 := by
  have htrace : (ρ.matrix 0 0).re + (ρ.matrix 1 1).re = 1 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using congrArg Complex.re ρ.trace_one
  have hP0 : (509 / 512 : ℝ) ≤ (ρ.matrix 0 0).re := by linarith
  have hp : (3 / 4 : ℝ) < purity ρ := by
    have hsq : (509 / 512 : ℝ)^2 ≤ ((ρ.matrix 0 0).re)^2 :=
      pow_le_pow_left₀ (by norm_num) hP0 _
    linarith [zero_population_lower_purity ρ]
  have hrenyi : renyiTwoBits ρ < 1 / 2 := by
    rw [renyiTwoBits_eq_purity, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    change -Real.log (purity ρ) < _
    have hpos := purity_pos ρ
    have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 1)
      (show 1 < 2 * purity ρ ^ 2 by nlinarith [sq_nonneg (purity ρ - 3 / 4)])
    rw [Real.log_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
    norm_num at hl ⊢
    linarith
  refine ⟨hP0, hp, (nearestGridIndex_eq_iff 1 _ (renyiTwoBits_nonneg _) 0).mpr ⟨?_, ?_⟩⟩
  · simp; linarith [renyiTwoBits_nonneg ρ]
  · simpa using hrenyi

/-- At the first cut a blank input has excitation probability at most the
squared operator error. The complement includes all reference factors. -/
theorem first_blank_emission_near_identity (ρ : Density (Qubit × J))
    (hblank : ∀ j b, ρ.matrix (1, j) b = 0)
    (U : Matrix.unitaryGroup (Qubit × J) ℂ) (hU : phaseClose (3 / 512) U.val 1) :
    let radiation := (ρ.encode U.val U.property.1).marginalRight
    509 / 512 ≤ (radiation.matrix 0 0).re ∧
      3 / 4 < purity radiation ∧ nearestGridIndex 1 (renyiTwoBits radiation) = 0 :=
  low_excitation_bin _ (blank_emission_excitation_bound ρ hblank U hU)

private theorem relocate_l2_opNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (e : I ≃ J) (A : CMatrix I I) : ‖relocate e A‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) (relocate e A) x =
      T (Matrix.toEuclideanCLM (𝕜 := ℂ) A (T.symm x)) := by
    ext j
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (relocate e A) x) j =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A (T.symm x)) (e.symm j)
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, relocate, Matrix.submatrix_apply]
    simp only [T, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
    change (∑ k, A (e.symm j) (e.symm k) * x k) = ∑ i, A (e.symm j) i * x (e i)
    simpa only [e.apply_symm_apply] using (e.symm.sum_comp (fun i => A (e.symm j) i * x (e i)))
  rw [h, T.norm_map, ← T.symm.norm_map x]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm _

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Put the original word on the physical register, leave the reference
untouched, and express its output at the first designated qubit cut. -/
def nativeAtFirstCut (e : (Basis W × R) ≃ Qubit × J) {L : ℕ} (word : NativeWord W L) :
    Matrix.unitaryGroup (Qubit × J) ℂ := by
  let U := nativeWordMatrix word
  have hU : U ∈ Matrix.unitaryGroup (Basis W) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (native_word_isometry word)
  refine ⟨relocate e (U ⊗ₖ (1 : CMatrix R R)), Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  exact relocate_isometry e _ (Matrix.kronecker_mem_unitary hU (1 : Matrix.unitaryGroup R ℂ).property).1

private theorem nativeAtFirstCut_near_identity (e : (Basis W × R) ≃ Qubit × J)
    {L : ℕ} (word : NativeWord W L) (h : phaseClose (3 / 512) (nativeWordMatrix word) 1) :
    phaseClose (3 / 512) (nativeAtFirstCut e word).val 1 := by
  obtain ⟨z, hz, h⟩ := h
  refine ⟨z, hz, ?_⟩
  have he : (nativeAtFirstCut e word).val - z • (1 : CMatrix (Qubit × J) (Qubit × J)) =
      relocate e ((nativeWordMatrix word - z • 1) ⊗ₖ (1 : CMatrix R R)) := by
    rw [← relocate_one e, ← relocate_smul]
    change relocate e (nativeWordMatrix word ⊗ₖ (1 : CMatrix R R)) - relocate e (z • 1) = _
    apply (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.map_sub _ _ |>.symm.trans
    let K : CMatrix (Basis W) (Basis W) →ₗ[ℂ] CMatrix (Basis W × R) (Basis W × R) :=
      (Matrix.kroneckerBilinear (R := ℂ)).flip (1 : CMatrix R R)
    have hK : K (z • (1 : CMatrix (Basis W) (Basis W))) = z • 1 :=
      (Matrix.smul_kronecker z (1 : CMatrix (Basis W) (Basis W)) (1 : CMatrix R R)).trans
        (congrArg (fun M : CMatrix (Basis W × R) (Basis W × R) => z • M) Matrix.one_kronecker_one)
    exact congrArg (relocate e) (hK ▸ (K.map_sub (nativeWordMatrix word) (z • 1)).symm)
  rw [he]
  let A : CMatrix (Basis W) (Basis W) := nativeWordMatrix word - z • 1
  calc
    _ ≤ ‖A ⊗ₖ (1 : CMatrix R R)‖ := relocate_l2_opNorm_le _ _
    _ ≤ ‖A‖ * ‖(1 : CMatrix R R)‖ := matrix_kronecker_opNorm_le A _
    _ ≤ ‖A‖ := mul_le_of_le_one_right (norm_nonneg A)
      (matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup R ℂ))
    _ < _ := h

/-- The literal integer-grid readout at the designated first emitted qubit. -/
def firstNativeBin (e : (Basis W × R) ≃ Qubit × J) {L : ℕ}
    (word : NativeWord W L) (ρ : Density (Qubit × J)) : Qubit := by
  let U := nativeAtFirstCut e word
  let radiation := (ρ.encode U.val U.property.1).marginalRight
  refine ⟨nearestGridIndex 1 (renyiTwoBits radiation), Nat.lt_succ_iff.mpr ?_⟩
  have h := renyiTwoBits_le_log_card radiation
  change renyiTwoBits radiation ≤ Real.log 2 / Real.log 2 at h
  rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h
  exact (nearestGridIndex_mono 1 h).trans (by simpa using (nearestGridIndex_nat 1 1).le)

private def finiteRowOfProbability {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) [IsProbabilityMeasure μ] : FiniteLaw Z where
  mass z := (μ {z}).toReal
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top μ {z}), sum_measure_singleton]
    simp

/-- First-cut readout of the actual selected word at a fixed preparation. -/
def selectedFirstBinLaw {k : ℕ}
    (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select)
    (e : (Basis W × R) ≃ Qubit × J) (ρ : Density (Qubit × J)) : FiniteLaw Qubit := by
  haveI : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar
  haveI : IsProbabilityMeasure (frameHaar.map select) := Measure.isProbabilityMeasure_map hm.aemeasurable
  exact (finiteRowOfProbability (frameHaar.map select)).push (fun i => firstNativeBin e (word i) ρ)

/-- The first successor row on the selected source. At clock zero every
catalogue label has the same current reading, so the prior is unchanged. -/
def selectedFirstRow {Label : Type*} [Fintype Label] {k : ℕ}
    (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select)
    (e : (Basis W × R) ≃ Qubit × J) (preparation : Label → Density (Qubit × J))
    (prior : FiniteLaw Label) : FiniteLaw Qubit :=
  prior.mixture fun label => selectedFirstBinLaw L word select hm e (preparation label)

/-- An independent clock and catalogue preparation on the same host. -/
def clockCataloguePrior {C Label : Type*} [Fintype C] [Fintype Label]
    (clock : FiniteLaw C) (catalogue : FiniteLaw Label) : FiniteLaw (C × Label) where
  mass x := clock.mass x.1 * catalogue.mass x.2
  nonneg x := mul_nonneg (clock.nonneg x.1) (catalogue.nonneg x.2)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, catalogue.total, clock.total]

/-- Conditioning on the first clock keeps the original catalogue prior.
The other clock rows may be those of any continuation of the same experiment. -/
theorem selected_first_row_conditioning {C Label : Type*} [Fintype C] [DecidableEq C]
    [Fintype Label] {k : ℕ} (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select)
    (e : (Basis W × R) ≃ Qubit × J) (preparation : Label → Density (Qubit × J))
    (clock : FiniteLaw C) (prior : FiniteLaw Label) (initial : C) (hc : 0 < clock.mass initial)
    (next : C × Label → FiniteLaw Qubit) (hnext : ∀ label,
      next (initial, label) = selectedFirstBinLaw L word select hm e (preparation label)) :
    (clockCataloguePrior clock prior).conditional Prod.fst next initial =
      selectedFirstRow L word select hm e preparation prior := by
  have hclock : ((clockCataloguePrior clock prior).push Prod.fst).mass initial = clock.mass initial := by
    change (∑ x : C × Label, if x.1 = initial then clock.mass x.1 * prior.mass x.2 else 0) = _
    rw [Fintype.sum_prod_type, Finset.sum_eq_single initial]
    · simp [← Finset.mul_sum, prior.total]
    · intro c _ h
      simp [h]
    · simp
  apply FiniteLaw.ext
  intro y
  have h := (clockCataloguePrior clock prior).weighted_conditional Prod.fst next initial y
  rw [hclock, Fintype.sum_prod_type, Finset.sum_eq_single initial] at h
  · apply (mul_left_cancel₀ hc.ne')
    rw [h, selectedFirstRow, FiniteLaw.mixture, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro label _
    simp only [clockCataloguePrior, if_true, hnext, mul_assoc]
  · intro c _ h
    simp [h]
  · simp

private theorem measure_subset_le_push_bin {k : ℕ} (μ : Measure (Fin k)) [IsProbabilityMeasure μ]
    (f : Fin k → Qubit) (A : Set (Fin k)) (h : ∀ i ∈ A, f i = 0) :
    (μ A).toReal ≤ ((finiteRowOfProbability μ).push f).mass 0 := by
  classical
  have he : ((finiteRowOfProbability μ).push f).mass 0 = (μ (f ⁻¹' {0})).toReal := by
    change (∑ i, if f i = 0 then (μ {i}).toReal else 0) = _
    rw [← Finset.sum_filter, ← ENNReal.toReal_sum (fun i _ => measure_ne_top μ {i}), sum_measure_singleton]
    congr 2
    ext i
    simp
  rw [he]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono h)

/-- Any finite catalogue prior on blank-first preparations has the same
positive lower bound on the forbidden successor. The lower bound is the
mass of the same selected near-identity words for every label. -/
theorem selected_first_row_discrepancy {Label : Type*} [Fintype Label] {k : ℕ}
    (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select)
    (hN : 32 ≤ Fintype.card (Basis W))
    (close : ∀ U, phaseClose (1 / (16 * Fintype.card (Basis W) : ℝ))
      (nativeWordMatrix (word (select U))) U.val)
    (e : (Basis W × R) ≃ Qubit × J) (preparation : Label → Density (Qubit × J))
    (hblank : ∀ label j b, (preparation label).matrix (1, j) b = 0) (prior : FiniteLaw Label) :
    let row := selectedFirstRow L word select hm e preparation prior
    let q := (frameHaar (nearIdentityBall (W := W))).toReal
    0 < q ∧ q ≤ row.mass 0 ∧ q ≤ TV row (FiniteLaw.point 1) ∧ kl row (FiniteLaw.point 1) = ∞ := by
  let μ := frameHaar.map select
  let A : Set (Fin k) := {i | phaseClose (3 / 512) (nativeWordMatrix (word i)) 1}
  haveI : IsProbabilityMeasure (frameHaar (I := Basis W)) := isProbabilityMeasure_frameHaar
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  obtain ⟨hball, hA⟩ := selected_native_near_identity L word select hm hN close
  have hpos : 0 < (frameHaar (nearIdentityBall (W := W))).toReal :=
    ENNReal.toReal_pos hball.ne' (measure_ne_top _ _)
  let row := selectedFirstRow L word select hm e preparation prior
  have hmass : (μ A).toReal ≤ row.mass 0 := by
    change (μ A).toReal ≤ ∑ label, prior.mass label *
      ((finiteRowOfProbability μ).push (fun i => firstNativeBin e (word i) (preparation label))).mass 0
    conv_lhs => rw [← one_mul (μ A).toReal, ← prior.total, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro label _
    apply mul_le_mul_of_nonneg_left _ (prior.nonneg label)
    apply measure_subset_le_push_bin μ _ A
    intro i hi
    apply Fin.ext
    exact (first_blank_emission_near_identity (preparation label) (hblank label)
      (nativeAtFirstCut e (word i)) (nativeAtFirstCut_near_identity e (word i) hi)).2.2
  have hmass := (ENNReal.toReal_mono (measure_ne_top μ A) hA).trans hmass
  refine ⟨hpos, hmass, ?_, (kl_eq_top_iff _ _).mpr ⟨0, hpos.trans_le hmass, by simp [FiniteLaw.point]⟩⟩
  rw [TV_point]
  have htotal := row.total
  rw [Fin.sum_univ_two] at htotal
  linarith

/-- The first qualifying word of an actual native net yields the forbidden
first successor on the selected source, with arbitrary blank-first labels. -/
theorem selected_native_first_unconditional {Label : Type*} [Fintype Label]
    (q : W) (hN : 32 ≤ Fintype.card (Basis W))
    (e : (Basis W × R) ≃ Qubit × J) (preparation : Label → Density (Qubit × J))
    (hblank : ∀ label j b, (preparation label).matrix (1, j) b = 0) (prior : FiniteLaw Label) :
    ∃ (k : ℕ) (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
      (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select),
      (∀ U, phaseClose (1 / (16 * Fintype.card (Basis W) : ℝ))
        (nativeWordMatrix (word (select U))) U.val) ∧
      let row := selectedFirstRow L word select hm e preparation prior
      let bound := selectedFirstMassBound (Fintype.card (Basis W))
      0 < bound ∧ bound ≤ row.mass 0 ∧ bound ≤ TV row (FiniteLaw.point 1) ∧
        kl row (FiniteLaw.point 1) = ∞ := by
  have hcard : (0 : ℝ) < Fintype.card (Basis W) := by exact_mod_cast (by omega : 0 < Fintype.card (Basis W))
  obtain ⟨k, L, word, select, hm, hclose⟩ :=
    native_projective_selector q (η := 1 / (16 * Fintype.card (Basis W) : ℝ)) (by positivity)
  have hbound : selectedFirstMassBound (Fintype.card (Basis W)) ≤
      (frameHaar (nearIdentityBall (W := W))).toReal :=
    haar_identity_ball_source_bound (by omega)
  obtain ⟨_, hzero, htv, hkl⟩ :=
    selected_first_row_discrepancy L word select hm hN hclose e preparation hblank prior
  refine ⟨k, L, word, select, hm, hclose, ?_, hbound.trans hzero, hbound.trans htv, hkl⟩
  unfold selectedFirstMassBound
  positivity

section FormationCatalogue

open SixBirdsBH.Prediction (classicalScheduleInitial quantumScheduleInitial)

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

private abbrev PhysicalWires := ClassicalWires D F Z

/-- Put the original emitted wire first, keeping the whole reference in its complement. -/
def selectedFirstCut (wire : W) (R : Type*) :
    (Basis W × R) ≃ Qubit × (Basis {w : W // w ≠ wire} × R) :=
  (Equiv.prodCongr (Equiv.funSplitAt wire Qubit) (Equiv.refl R)).trans (Equiv.prodAssoc _ _ _)

omit [Fintype W] [Fintype R] [DecidableEq R] in
private theorem selectedFirstCut_excited (wire : W) (x : Basis {w : W // w ≠ wire} × R) :
    ((selectedFirstCut wire R).symm (1, x)).1 wire = 1 := by
  simp [selectedFirstCut, Equiv.funSplitAt, Equiv.piSplitAt]

private theorem classical_first_blank (z : Z) (d : D → Bool) (f : F → Bool) :
    let e := selectedFirstCut (Sum.inr (Sum.inr z) : PhysicalWires) (Basis (Fin 0))
    ∀ j b, ((classicalScheduleInitial (Z := Z) d f).reindex e).matrix (1, j) b = 0 := by
  intro e j b
  let a := e.symm (1, j)
  let c := e.symm b
  have ha : a.1 (Sum.inr (Sum.inr z)) = 1 := selectedFirstCut_excited _ _
  have hb : a.1 ≠ flagWord (classicalFlags (Z := Z) d f) := by
    intro h
    change (a.1 (Sum.inr (Sum.inr z)) : Qubit) = 1 at ha
    rw [h] at ha
    simp [flagWord, classicalFlags] at ha
  change (basisState (flagWord (classicalFlags (Z := Z) d f))).matrix a.1 c.1 *
    (basisState (zeroWord (Fin 0))).matrix a.2 c.2 = 0
  simp [basisState, Density.pure, Matrix.vecMulVec, hb]

private theorem quantum_first_blank (z : Z) (f : F → Bool) :
    let e := selectedFirstCut (Sum.inr (Sum.inr z) : PhysicalWires (D := D) (F := F)) (Basis D)
    ∀ j b, ((quantumScheduleInitial (Z := Z) f).reindex e).matrix (1, j) b = 0 := by
  intro e j b
  let a := e.symm (1, j)
  let c := e.symm b
  have ha : a.1 (Sum.inr (Sum.inr z)) = 1 := selectedFirstCut_excited _ _
  let av : Basis (F ⊕ Z) := fun w => a.1 (Sum.inr w)
  let cv : Basis (F ⊕ Z) := fun w => c.1 (Sum.inr w)
  have hb : av ≠ flagWord (formationFlags (Z := Z) f) := by
    intro h
    change av (.inr z) = 1 at ha
    rw [h] at ha
    simp [flagWord, formationFlags] at ha
  change (bellWireDensity D).matrix _ _ *
    (basisState (flagWord (formationFlags (Z := Z) f))).matrix av cv = 0
  simp [basisState, Density.pure, Matrix.vecMulVec, hb]

/-- The same selected word law gives the quantitative forbidden-row bound for
the actual classical catalogue and the actual retained Bell-reference input. -/
theorem selected_original_formation_first_rows (z : Z) (f : F → Bool)
    (hN : 32 ≤ Fintype.card (Basis (PhysicalWires (D := D) (F := F) (Z := Z)))) :
    let W := PhysicalWires (D := D) (F := F) (Z := Z)
    let wire : W := Sum.inr (Sum.inr z)
    ∃ (k : ℕ) (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
      (select : Matrix.unitaryGroup (Basis W) ℂ → Fin k) (hm : Measurable select),
      (∀ U, phaseClose (1 / (16 * Fintype.card (Basis W) : ℝ))
        (nativeWordMatrix (word (select U))) U.val) ∧
      let eCl := selectedFirstCut wire (Basis (Fin 0))
      let eQ := selectedFirstCut wire (Basis D)
      let cl := selectedFirstRow L word select hm eCl
        (fun d => (classicalScheduleInitial (Z := Z) d f).reindex eCl) (FiniteLaw.uniform (D → Bool))
      let qt := selectedFirstRow L word select hm eQ
        (fun _ : Unit => (quantumScheduleInitial (Z := Z) f).reindex eQ) (FiniteLaw.point ())
      let bound := selectedFirstMassBound (Fintype.card (Basis W))
      0 < bound ∧ ∀ row ∈ ({cl, qt} : Set (FiniteLaw Qubit)),
        bound ≤ row.mass 0 ∧ bound ≤ TV row (FiniteLaw.point 1) ∧ kl row (FiniteLaw.point 1) = ∞ := by
  intro W wire
  have hsize : 32 ≤ Fintype.card (Basis W) := hN
  have hcard : (0 : ℝ) < Fintype.card (Basis W) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 32) hsize
  obtain ⟨k, L, word, select, hm, hclose⟩ :=
    native_projective_selector wire (η := 1 / (16 * Fintype.card (Basis W) : ℝ)) (by positivity)
  have hbound : selectedFirstMassBound (Fintype.card (Basis W)) ≤
      (frameHaar (nearIdentityBall (W := W))).toReal :=
    haar_identity_ball_source_bound (Nat.le_trans (by decide : 1 ≤ 32) hsize)
  refine ⟨k, L, word, select, hm, hclose, ?_, ?_⟩
  · unfold selectedFirstMassBound
    positivity
  · intro row hrow
    rcases Set.mem_insert_iff.mp hrow with rfl | hq
    · obtain ⟨_, hzero, htv, hkl⟩ := selected_first_row_discrepancy L word select hm hN hclose
        (selectedFirstCut wire (Basis (Fin 0))) _ (fun d => classical_first_blank z d f) (FiniteLaw.uniform _)
      exact ⟨hbound.trans hzero, hbound.trans htv, hkl⟩
    · rw [Set.mem_singleton_iff.mp hq]
      obtain ⟨_, hzero, htv, hkl⟩ := selected_first_row_discrepancy L word select hm hN hclose
        (selectedFirstCut wire (Basis D)) _ (fun _ : Unit => quantum_first_blank (D := D) z f) (FiniteLaw.point ())
      exact ⟨hbound.trans hzero, hbound.trans htv, hkl⟩

end FormationCatalogue

#print axioms selected_native_near_identity
#print axioms first_blank_emission_near_identity
#print axioms selected_first_row_conditioning
#print axioms selected_first_row_discrepancy
#print axioms selected_native_first_unconditional
#print axioms selected_original_formation_first_rows

end SixBirdsBH.Replica.Scrambling
