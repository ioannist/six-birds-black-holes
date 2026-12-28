import SixBirdsBH.Replica.Gravitational.TopologyCutoff
import SixBirdsBH.Replica.Gravitational.Preparation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Distributions.Uniform

/-! Nested observables in one conditioned Marolf–Maxfield Gram draw. -/
noncomputable section
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Set SixBirdsQGGR

namespace SixBirdsBH.Replica.Gravitational

variable {I A B L : Type*} [Fintype I] [Fintype A] [Fintype B] [Finite L]
  [DecidableEq A] [DecidableEq B]

private instance : NoAtoms standardEowEntry := by
  haveI : NoAtoms (gaussianReal 0 (1 / 2)) := noAtoms_gaussianReal (by norm_num)
  constructor
  intro z
  rw [standardEowEntry, Measure.map_apply (by fun_prop) (measurableSet_singleton z)]
  have he : (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ⁻¹' {z} =
      {(z.re, z.im)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff]
    constructor
    · intro h
      constructor
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
    · rintro ⟨hr, hi⟩
      apply Complex.ext <;> simp [hr, hi]
  rw [he]
  rw [show ({(z.re, z.im)} : Set (ℝ × ℝ)) = {z.re} ×ˢ {z.im} by ext p; simp [Prod.ext_iff],
    Measure.prod_prod, measure_singleton, zero_mul]

/-- Restriction to one preparation block in the common full draw. -/
def eowBlockCoefficients {d : ℕ} (blocks : L × (A × B) ↪ I)
    (X : Fin d × I → ℂ) (label : L) : ((A × B) × Fin d) → ℂ :=
  fun p => X (p.2, blocks (label, p.1))

omit [DecidableEq A] [DecidableEq B] in
/-- For a fixed positive sector and nonempty blocks, all of the actual block
normalizers are positive on a single full-probability event. -/
theorem eow_blocks_ae_normalizable [Nonempty A] [Nonempty B] {d : ℕ} (hd : 0 < d)
    (blocks : L × (A × B) ↪ I) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin d × I => standardEowEntry),
      ∀ label, 0 < coefficientNorm (eowBlockCoefficients blocks X label) := by
  classical
  let a : A × B := Classical.choice inferInstance
  let j : Fin d := ⟨0, hd⟩
  rw [ae_all_iff]
  intro label
  have hnull : (Measure.pi fun _ : Fin d × I => standardEowEntry)
      (Function.eval (j, blocks (label, a)) ⁻¹' {0}) = 0 :=
    Measure.pi_eval_preimage_null _ (measure_singleton (0 : ℂ))
  have hae : ∀ᵐ X ∂(Measure.pi fun _ : Fin d × I => standardEowEntry),
      X (j, blocks (label, a)) ≠ 0 := ae_iff.mpr (by simpa using hnull)
  filter_upwards [hae] with X hX
  have hsingle : 0 < Complex.normSq (eowBlockCoefficients blocks X label (a, j)) :=
    Complex.normSq_pos.mpr hX
  exact hsingle.trans_le (Finset.single_le_sum (f := fun p =>
    Complex.normSq (eowBlockCoefficients blocks X label p)) (fun p _ => Complex.normSq_nonneg _)
    (Finset.mem_univ (a, j)))

def eowGramBlock (blocks : L × (A × B) ↪ I) (M : Matrix I I ℂ) (label : L) :
    Matrix (A × B) (A × B) ℂ :=
  M.submatrix (fun a => blocks (label, a)) (fun a => blocks (label, a))

def eowNormalizedGramBlock (blocks : L × (A × B) ↪ I) (M : Matrix I I ℂ) (label : L) :
    Matrix (A × B) (A × B) ℂ :=
  (((eowGramBlock blocks M label).trace.re : ℝ) : ℂ)⁻¹ • eowGramBlock blocks M label

omit [Fintype I] [Finite L] [DecidableEq A] [DecidableEq B] in
private theorem eow_gram_block_trace {d : ℕ} (blocks : L × (A × B) ↪ I)
    (X : Fin d × I → ℂ) (label : L) :
    (eowGramBlock blocks (eowFullGram d X) label).trace.re =
      coefficientNorm (eowBlockCoefficients blocks X label) := by
  simp [eowGramBlock, eowFullGram, Matrix.trace, Matrix.diag, eowBlockCoefficients,
    coefficientNorm, Complex.re_sum, Complex.mul_conj, Fintype.sum_prod_type]

omit [Fintype I] [Finite L] in
/-- The two nested matrices from the actual normalized preparation are both
read from one retained Gram draw. The same chosen label appears on both sides. -/
theorem eow_nested_from_one_gram {d : ℕ} (blocks : L × (A × B) ↪ I)
    (X : Fin d × I → ℂ) (label : L)
    (hnorm : 0 < coefficientNorm (eowBlockCoefficients blocks X label)) :
    let M := eowFullGram d X
    let C := eowBlockCoefficients blocks X label
    (eowAB C hnorm).matrix = eowNormalizedGramBlock blocks M label ∧
    (eowA C hnorm).matrix = partialTraceRight (eowNormalizedGramBlock blocks M label) := by
  dsimp only
  have hAB : (eowAB (eowBlockCoefficients blocks X label) hnorm).matrix =
      eowNormalizedGramBlock blocks (eowFullGram d X) label := by
    ext i j
    rw [eowAB_entry, eowNormalizedGramBlock, eow_gram_block_trace, Matrix.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
    rfl
  exact ⟨hAB, congrArg partialTraceRight hAB⟩

omit [Fintype I] [Finite L] in
/-- The row of arbitrary positive-order spectral observables uses one
normalization per block and one Gram-conditioned state at both observations. -/
theorem eow_nested_spectral_return {d : ℕ} (blocks : L × (A × B) ↪ I)
    (X : Fin d × I → ℂ) (label : L) (n₁ n₂ : ℝ)
    (hnorm : 0 < coefficientNorm (eowBlockCoefficients blocks X label)) :
    let C := eowBlockCoefficients blocks X label
    let block := eowNormalizedGramBlock blocks (eowFullGram d X) label
    (powerMoment n₁ (eowA C hnorm).matrix, powerMoment n₂ (eowAB C hnorm).matrix) =
      (powerMoment n₁ (partialTraceRight block), powerMoment n₂ block) := by
  obtain ⟨hAB, hA⟩ := eow_nested_from_one_gram blocks X label hnorm
  exact Prod.ext (congrArg (powerMoment n₁) hA) (congrArg (powerMoment n₂) hAB)

local instance matrixMeasurable {J : Type*} : MeasurableSpace (Matrix J J ℂ) :=
  inferInstanceAs (MeasurableSpace (J → J → ℂ))

omit [Fintype I] [Finite L] [DecidableEq A] [DecidableEq B] in
private theorem eow_normalized_block_measurable (blocks : L × (A × B) ↪ I) (label : L) :
    Measurable fun M : Matrix I I ℂ => eowNormalizedGramBlock blocks M label := by
  have hentry (i j : A × B) : Measurable fun M : Matrix I I ℂ =>
      M (blocks (label, i)) (blocks (label, j)) :=
    (measurable_pi_apply _).comp (measurable_pi_apply _)
  have htrace : Measurable fun M : Matrix I I ℂ => (eowGramBlock blocks M label).trace.re := by
    change Measurable fun M : Matrix I I ℂ =>
      (∑ i : A × B, M (blocks (label, i)) (blocks (label, i))).re
    exact Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun i _ => hentry i i)
  apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  exact (Complex.continuous_ofReal.measurable.comp htrace).inv.mul (hentry i j)

/-- Common nested state readout with one selected preparation at the two
cuts. The full Gram matrix, including off-block entries, is kept as input. -/
def eowNestedMatrices (blocks : L × (A × B) ↪ I)
    (x : Matrix I I ℂ × L) : Matrix A A ℂ × Matrix (A × B) (A × B) ℂ :=
  let block := eowNormalizedGramBlock blocks x.1 x.2
  (partialTraceRight block, block)

omit [Fintype I] [DecidableEq A] [DecidableEq B] in
private theorem eow_nested_matrices_measurable [MeasurableSpace L] [MeasurableSingletonClass L]
    (blocks : L × (A × B) ↪ I) : Measurable (eowNestedMatrices blocks) := by
  have hf (label : L) : Measurable fun M : Matrix I I ℂ =>
      eowNestedMatrices blocks (M, label) := by
    have hblock := eow_normalized_block_measurable blocks label
    apply Measurable.prodMk _ hblock
    apply measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    exact Finset.measurable_sum _ fun b _ => by
      change Measurable fun M : Matrix I I ℂ =>
        eowNormalizedGramBlock blocks M label (i, b) (j, b)
      exact (measurable_pi_apply (j, b)).comp ((measurable_pi_apply (i, b)).comp hblock)
  exact measurable_from_prod_countable_left hf

omit [DecidableEq A] [DecidableEq B] in
/-- At fixed sector, push the same full draw and independent uniform
preparation through both cuts. The resulting joint law is independent of the
componentwise genus cutoff and is the law of the actual Gaussian sampler. -/
theorem mm_nested_matrix_law [Nonempty I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (G d : ℕ) (S₀ : ℝ) (blocks : L × (A × B) ↪ I) :
    let rate := mmCutoffRate (Fintype.card I) S₀ G
    let labels : Measure L := (PMF.uniformOfFintype L).toMeasure
    let law := (ProbabilityTheory.cond (mmTopologyLaw (I := I) rate)
      ({d} ×ˢ Set.univ)).map Prod.snd
    (law.prod labels).map (eowNestedMatrices blocks) =
      ((Measure.pi fun _ : Fin d × I => standardEowEntry).prod labels).map
        (fun x => eowNestedMatrices blocks (eowFullGram d x.1, x.2)) := by
  dsimp only
  rw [mm_conditioned_wishart (mmCutoffRate_pos (Fintype.card I) S₀ G)]
  have hprod := Measure.map_prod_map
    (Measure.pi fun _ : Fin d × I => standardEowEntry) (PMF.uniformOfFintype L).toMeasure
    (eowFullGram_measurable d) (measurable_id (α := L))
  rw [Measure.map_id] at hprod
  rw [eowWishart, hprod, Measure.map_map (eow_nested_matrices_measurable blocks)
    ((eowFullGram_measurable d).prodMap measurable_id)]
  rfl

private theorem eow_cfc_measurable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {f : ℝ → ℝ} (hf : Continuous f) : Measurable (fun M : Matrix J J ℂ => cfc f M) := by
  haveI : BorelSpace (Matrix J J ℂ) := inferInstanceAs (BorelSpace (J → J → ℂ))
  let hermitian : Set (Matrix J J ℂ) := {M | IsSelfAdjoint M}
  have hh : IsClosed hermitian := isClosed_eq continuous_star continuous_id
  let ball (j : ℕ) : Set (Matrix J J ℂ) := hermitian ∩ {M | ‖M‖ ≤ (j : ℝ)}
  have hb (j : ℕ) : IsClosed (ball j) := hh.inter (isClosed_le continuous_norm continuous_const)
  let g : Matrix J J ℂ → Matrix J J ℂ := fun M => cfc f M
  have hc (j : ℕ) : ContinuousOn g (ball j) := by
    letI : CStarAlgebra (Matrix J J ℂ) := {}
    letI : IsometricContinuousFunctionalCalculus ℝ (Matrix J J ℂ) IsSelfAdjoint :=
      IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
    apply (continuousOn_cfc (Matrix J J ℂ) (p := IsSelfAdjoint)
      (s := Icc (-(j : ℝ)) (j : ℝ)) isCompact_Icc f
      hf.continuousOn).mono
    intro M hM
    refine ⟨hM.1, fun t ht => abs_le.mp ?_⟩
    exact (spectrum.norm_le_norm_of_mem ht).trans hM.2
  intro s hs
  have hbpre (j : ℕ) : MeasurableSet (g ⁻¹' s ∩ ball j) := by
    let e : ball j → Matrix J J ℂ := Subtype.val
    have hp : MeasurableSet ((g ∘ e) ⁻¹' s) :=
      (continuousOn_iff_continuous_restrict.mp (hc j)).measurable hs
    have hi := (MeasurableEmbedding.subtype_coe (hb j).measurableSet).measurableSet_image' hp
    convert hi using 1
    ext M
    simp [e, and_comm]
  have hcover : g ⁻¹' s ∩ hermitian = ⋃ j, (g ⁻¹' s ∩ ball j) := by
    ext M
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hg, hM⟩
      obtain ⟨j, hj⟩ := exists_nat_ge ‖M‖
      exact ⟨j, hg, hM, hj⟩
    · rintro ⟨j, hg, hM, _⟩
      exact ⟨hg, hM⟩
  have hHerm : MeasurableSet (g ⁻¹' s ∩ hermitian) :=
    hcover ▸ MeasurableSet.iUnion hbpre
  by_cases h0 : (0 : Matrix J J ℂ) ∈ s
  · have he : g ⁻¹' s = (g ⁻¹' s ∩ hermitian) ∪ hermitianᶜ := by
      ext M
      by_cases hM : IsSelfAdjoint M
      · simp [hermitian, hM]
      · simp [hermitian, hM, g, cfc_apply_of_not_predicate M hM, h0]
    exact he ▸ hHerm.union hh.measurableSet.compl
  · have he : g ⁻¹' s = g ⁻¹' s ∩ hermitian := by
      ext M
      by_cases hM : IsSelfAdjoint M
      · simp [hermitian, hM]
      · simp [hermitian, hM, g, cfc_apply_of_not_predicate M hM, h0]
    exact he ▸ hHerm

private theorem eow_trace_measurable {J : Type*} [Fintype J] :
    Measurable (fun M : Matrix J J ℂ => M.trace.re) :=
  Complex.continuous_re.measurable.comp
    (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp (measurable_pi_apply i))

private theorem eow_renyi_measurable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {n : ℝ} (hn : 0 < n) :
    Measurable (renyiEntropy n : Matrix J J ℂ → ℝ) := by
  by_cases h : n = 1
  · subst n
    rw [show (renyiEntropy 1 : Matrix J J ℂ → ℝ) = vonNeumannEntropy from
      funext renyiEntropy_one]
    exact (eow_trace_measurable.comp (eow_cfc_measurable Real.continuous_mul_log)).neg
  · rw [show (renyiEntropy n : Matrix J J ℂ → ℝ) =
        (fun M => Real.log (powerMoment n M) / (1 - n)) from
      funext fun M => by simp [renyiEntropy, h]]
    exact (Real.measurable_log.comp
      (eow_trace_measurable.comp (eow_cfc_measurable (Real.continuous_rpow_const hn.le)))).div_const _

/-- The two Rényi readouts, including the continuous spectral extension to
order one, have a joint law with the same draw and preparation at both cuts. -/
theorem mm_nested_renyi_law [Nonempty I] [Nonempty A] [Nonempty B] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (G d : ℕ) (S₀ : ℝ) (blocks : L × (A × B) ↪ I) {n₁ n₂ : ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    let rate := mmCutoffRate (Fintype.card I) S₀ G
    let labels : Measure L := (PMF.uniformOfFintype L).toMeasure
    let law := (ProbabilityTheory.cond (mmTopologyLaw (I := I) rate)
      ({d} ×ˢ Set.univ)).map Prod.snd
    let readout := fun x => Prod.map (renyiEntropy n₁) (renyiEntropy n₂) (eowNestedMatrices blocks x)
    (law.prod labels).map readout =
      ((Measure.pi fun _ : Fin d × I => standardEowEntry).prod labels).map
        (fun x => readout (eowFullGram d x.1, x.2)) := by
  dsimp only
  let readout := Prod.map (renyiEntropy (ι := A) n₁) (renyiEntropy (ι := A × B) n₂)
  have hr : Measurable readout := (eow_renyi_measurable hn₁).prodMap (eow_renyi_measurable hn₂)
  have hs : Measurable fun x : (Fin d × I → ℂ) × L =>
      eowNestedMatrices blocks (eowFullGram d x.1, x.2) :=
    (eow_nested_matrices_measurable blocks).comp ((eowFullGram_measurable d).prodMap measurable_id)
  have h := congrArg (Measure.map readout) (mm_nested_matrix_law G d S₀ blocks)
  rw [Measure.map_map hr (eow_nested_matrices_measurable blocks), Measure.map_map hr hs] at h
  exact h

/-- Every label in a common full-probability event has both replica derivatives
at order one, evaluated on the same normalized Gram block at the two cuts. -/
theorem eow_nested_continuation_ae [Nonempty A] [Nonempty B] {d : ℕ} (hd : 0 < d)
    (blocks : L × (A × B) ↪ I) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin d × I => standardEowEntry), ∀ label,
      let states := eowNestedMatrices blocks (eowFullGram d X, label)
      HasDerivAt (fun n => powerMoment n states.1) (-vonNeumannEntropy states.1) 1 ∧
      HasDerivAt (fun n => powerMoment n states.2) (-vonNeumannEntropy states.2) 1 := by
  filter_upwards [eow_blocks_ae_normalizable hd blocks] with X hX label
  obtain ⟨hAB, hA⟩ := eow_nested_from_one_gram blocks X label (hX label)
  change HasDerivAt (fun n => powerMoment n (partialTraceRight _))
      (-vonNeumannEntropy (partialTraceRight _)) 1 ∧
    HasDerivAt (fun n => powerMoment n (eowNormalizedGramBlock blocks (eowFullGram d X) label))
      (-vonNeumannEntropy (eowNormalizedGramBlock blocks (eowFullGram d X) label)) 1
  rw [← hA, ← hAB]
  exact ⟨density_powerMoment_derivative_one _, density_powerMoment_derivative_one _⟩

#print axioms eow_blocks_ae_normalizable
#print axioms eow_nested_from_one_gram
#print axioms eow_nested_spectral_return
#print axioms mm_nested_matrix_law
#print axioms mm_nested_renyi_law
#print axioms eow_nested_continuation_ae

end SixBirdsBH.Replica.Gravitational
