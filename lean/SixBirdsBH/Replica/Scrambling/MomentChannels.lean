import SixBirdsBH.Replica.Scrambling.MomentNorm
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Full matrix moment channels with arbitrary finite reference systems.
The trace-norm estimate holds on arbitrary matrices, as required for the
diamond norm. -/
noncomputable section
open scoped Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open MeasureTheory

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

local instance momentMatrixMeasurable (K : Type*) : MeasurableSpace (CMatrix K K) := borel _
local instance momentMatrixBorel (K : Type*) : BorelSpace (CMatrix K K) := ⟨rfl⟩

private abbrev MomentMatrix (I J : Type*) (ν : ℕ) :=
  CMatrix (MomentIndex I ν × J) (MomentIndex I ν × J)

private def referenceUnitary (J : Type*) [Fintype J] [DecidableEq J]
    (ν : ℕ) (U : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup (MomentIndex I ν × J) ℂ :=
  ⟨(momentUnitary U ν).val ⊗ₖ 1, Matrix.kronecker_mem_unitary
    (momentUnitary U ν).property (1 : Matrix.unitaryGroup J ℂ).property⟩

/-- Full order-`ν` conjugation with identity action on the external reference. -/
def momentConjugation (ν : ℕ) (U : Matrix.unitaryGroup I ℂ) (X : MomentMatrix I J ν) :
    MomentMatrix I J ν :=
  let A := (referenceUnitary J ν U).val
  A * X * Aᴴ

private theorem phase_mul_star (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private def phaseUnitary (z : ℂ) (hz : ‖z‖ = 1) (U : Matrix.unitaryGroup I ℂ) :
    Matrix.unitaryGroup I ℂ := ⟨z • U.val, by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (z • U.val)ᴴ * (z • U.val) = 1
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm (star z) z, phase_mul_star z hz, one_smul]
  exact U.property.1⟩

private theorem momentUnitary_phase (z : ℂ) (hz : ‖z‖ = 1) (U : Matrix.unitaryGroup I ℂ) (ν : ℕ) :
    (momentUnitary (phaseUnitary z hz U) ν).val = z ^ ν • (momentUnitary U ν).val := by
  induction ν with
  | zero => simp [momentUnitary]
  | succ ν ih =>
    change (z • U.val) ⊗ₖ (momentUnitary (phaseUnitary z hz U) ν).val =
      z ^ (ν + 1) • (U.val ⊗ₖ (momentUnitary U ν).val)
    rw [ih, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_succ']

private theorem momentConjugation_phase (z : ℂ) (hz : ‖z‖ = 1) (U : Matrix.unitaryGroup I ℂ)
    (ν : ℕ) (X : MomentMatrix I J ν) :
    momentConjugation ν (phaseUnitary z hz U) X = momentConjugation ν U X := by
  unfold momentConjugation
  change (((momentUnitary (phaseUnitary z hz U) ν).val ⊗ₖ (1 : CMatrix J J)) * X) *
      ((momentUnitary (phaseUnitary z hz U) ν).val ⊗ₖ (1 : CMatrix J J))ᴴ = _
  rw [momentUnitary_phase, Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    phase_mul_star (z ^ ν) (by simp [norm_pow, hz]), one_smul]
  rfl

private theorem traceNorm_conjugate_le (U : Matrix.unitaryGroup I ℂ) (X : CMatrix I I) :
    traceNorm (U.val * X * U.valᴴ) ≤ traceNorm X := by
  refine (traceNorm_mul_right _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (traceNorm_nonneg_all _) (matrix_unitary_norm_le_one U)).trans
    ((traceNorm_mul_left _ _).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all _) (matrix_unitary_norm_le_one U)))

private theorem traceNorm_conjugate_difference (A B : Matrix.unitaryGroup I ℂ) (X : CMatrix I I) :
    traceNorm (A.val * X * A.valᴴ - B.val * X * B.valᴴ) ≤
      min 2 (2 * ‖A.val - B.val‖) * traceNorm X := by
  have hm : min 2 (2 * ‖A.val - B.val‖) * traceNorm X =
      min (2 * traceNorm X) ((2 * ‖A.val - B.val‖) * traceNorm X) := by
    rcases le_total (2 : ℝ) (2 * ‖A.val - B.val‖) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h (traceNorm_nonneg_all X))]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h (traceNorm_nonneg_all X))]
  rw [hm]
  apply le_min
  · rw [two_mul, sub_eq_add_neg]
    refine (traceNorm_add_le _ _).trans (add_le_add (traceNorm_conjugate_le A X) ?_)
    simpa only [traceNorm, CFC.abs_neg] using traceNorm_conjugate_le B X
  · have hs : A.val * X * A.valᴴ - B.val * X * B.valᴴ =
        (A.val - B.val) * X * A.valᴴ + B.val * X * (A.valᴴ - B.valᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hs, two_mul, add_mul]
    refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (traceNorm_mul_right _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      exact (mul_le_of_le_one_right (traceNorm_nonneg_all _) (matrix_unitary_norm_le_one A)).trans
        (traceNorm_mul_left _ _)
    · refine (traceNorm_mul_right _ _).trans ?_
      rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose, mul_comm]
      exact mul_le_mul_of_nonneg_left ((traceNorm_mul_left _ _).trans
        (mul_le_of_le_one_left (traceNorm_nonneg_all _) (matrix_unitary_norm_le_one B))) (norm_nonneg _)

/-- A phase-aligned operator-norm estimate controls ordinary conjugation
in trace norm, on every matrix of that carrier. -/
theorem phase_aligned_conjugation_difference (U V : Matrix.unitaryGroup I ℂ)
    (X : CMatrix I I) {η : ℝ} (close : phaseClose η V.val U.val) :
    traceNorm (V.val*X*V.valᴴ-U.val*X*U.valᴴ) ≤ 2*η*traceNorm X := by
  obtain ⟨z,hz,hclose⟩ := close
  let A := phaseUnitary z hz U
  have he : A.val*X*A.valᴴ = U.val*X*U.valᴴ := by
    change (z • U.val)*X*(z • U.val)ᴴ = _
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      phase_mul_star z hz,one_smul]
  rw [← he]
  exact (traceNorm_conjugate_difference V A X).trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hclose.le zero_le_two)) (traceNorm_nonneg_all X))

/-- The pointwise moment-channel estimate includes every external reference
size and every matrix input. Global phase has no effect on the return. -/
theorem momentConjugation_difference_bound (ν : ℕ) (U V : Matrix.unitaryGroup I ℂ)
    (X : MomentMatrix I J ν) {η : ℝ} (z : ℂ) (hz : ‖z‖ = 1)
    (hη : ‖V.val - z • U.val‖ ≤ η) :
    traceNorm (momentConjugation ν V X - momentConjugation ν U X) ≤
      min 2 (2 * ν * η) * traceNorm X := by
  rw [← momentConjugation_phase z hz U ν X]
  let A := referenceUnitary J ν V
  let B := referenceUnitary J ν (phaseUnitary z hz U)
  refine (traceNorm_conjugate_difference A B X).trans ?_
  have h := (momentUnitary_reference_difference_bound (J := J) V (phaseUnitary z hz U) ν).trans
    (mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg ν))
  apply mul_le_mul_of_nonneg_right _ (traceNorm_nonneg_all X)
  apply min_le_min le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h zero_le_two

/-- The two-copy error on the literal product carrier used by the cut
purity trace. Phase alignment still acts only by a global scalar. -/
theorem twoCopyConjugation_difference_bound (U V : Matrix.unitaryGroup I ℂ)
    (X : CMatrix (I × I) (I × I)) {η : ℝ} (z : ℂ) (hz : ‖z‖ = 1)
    (hη : ‖V.val - z • U.val‖ ≤ η) :
    traceNorm (((V.val ⊗ₖ V.val) * X * (V.val ⊗ₖ V.val)ᴴ) -
      ((U.val ⊗ₖ U.val) * X * (U.val ⊗ₖ U.val)ᴴ)) ≤ 4*η*traceNorm X := by
  let T (P : Matrix.unitaryGroup I ℂ) : Matrix.unitaryGroup (I × I) ℂ :=
    ⟨P.val ⊗ₖ P.val, Matrix.kronecker_mem_unitary P.property P.property⟩
  let P := phaseUnitary z hz U
  have hP : (T P).val = z^2 • (T U).val := by
    change (z • U.val) ⊗ₖ (z • U.val) = _
    rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,pow_two]
  have hc : (T P).val * X * (T P).valᴴ = (T U).val * X * (T U).valᴴ := by
    rw [hP,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      phase_mul_star (z^2) (by simp [norm_pow,hz]),one_smul]
  have hU (A B : Matrix.unitaryGroup I ℂ) : ‖(T A).val - (T B).val‖ ≤ 2*‖A.val - B.val‖ := by
    have he : (T A).val - (T B).val =
        (A.val - B.val) ⊗ₖ A.val + B.val ⊗ₖ (A.val - B.val) := by
      change (A.val ⊗ₖ A.val) - (B.val ⊗ₖ B.val) = _
      ext i j
      simp only [Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply]
      ring
    rw [he,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((matrix_kronecker_opNorm_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (matrix_unitary_norm_le_one A)))
      ((matrix_kronecker_opNorm_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one B))))
  change traceNorm ((T V).val * X * (T V).valᴴ - (T U).val * X * (T U).valᴴ) ≤ _
  rw [← hc]
  apply (traceNorm_conjugate_difference (T V) (T P) X).trans
  apply mul_le_mul_of_nonneg_right _ (traceNorm_nonneg_all X)
  have hbound := (hU V P).trans (mul_le_mul_of_nonneg_left hη (by norm_num : (0 : ℝ) ≤ 2))
  exact (min_le_right _ _).trans (by linarith)

private theorem continuous_momentUnitary (ν : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => (momentUnitary U ν).val) := by
  induction ν with
  | zero => exact continuous_const
  | succ ν ih =>
    apply continuous_matrix
    intro p q
    exact (continuous_subtype_val.matrix_elem p.1 q.1).mul (ih.matrix_elem p.2 q.2)

private theorem continuous_momentConjugation (ν : ℕ) (X : MomentMatrix I J ν) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => momentConjugation ν U X) := by
  have h : Continuous (fun U : Matrix.unitaryGroup I ℂ => (referenceUnitary J ν U).val) := by
    apply continuous_matrix
    intro p q
    exact ((continuous_momentUnitary ν).matrix_elem p.1 q.1).mul continuous_const
  exact (h.mul continuous_const).mul h.matrix_conjTranspose

private theorem norm_momentConjugation_le (ν : ℕ) (U : Matrix.unitaryGroup I ℂ) (X : MomentMatrix I J ν) :
    ‖momentConjugation ν U X‖ ≤ ‖X‖ := by
  let A := referenceUnitary J ν U
  change ‖A.val * X * A.valᴴ‖ ≤ ‖X‖
  have hA := matrix_unitary_norm_le_one A
  calc
    ‖A.val * X * A.valᴴ‖ ≤ ‖A.val * X‖ * ‖A.valᴴ‖ := norm_mul_le _ _
    _ ≤ ‖A.val * X‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_of_le_one_right (norm_nonneg _) hA
    _ ≤ ‖A.val‖ * ‖X‖ := norm_mul_le _ _
    _ ≤ ‖X‖ := mul_le_of_le_one_left (norm_nonneg _) hA

/-- Average the full moment conjugation, on an arbitrary finite reference. -/
def momentChannelAverage {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : ℕ) (f : Ω → Matrix.unitaryGroup I ℂ) (X : MomentMatrix I J ν) : MomentMatrix I J ν :=
  ∫ ω, momentConjugation ν (f ω) X ∂μ

private theorem integrable_momentConjugation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ν : ℕ) {f : Ω → Matrix.unitaryGroup I ℂ} (hf : Measurable f)
    (X : MomentMatrix I J ν) : Integrable (fun ω => momentConjugation ν (f ω) X) μ :=
  Integrable.of_bound ((continuous_momentConjugation ν X).measurable.comp hf).aestronglyMeasurable
    ‖X‖ (ae_of_all _ fun ω => norm_momentConjugation_le ν (f ω) X)

private def tracePairReadout (T : CMatrix I I) : CMatrix I I →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap I ℝ ℂ).comp (LinearMap.mulLeft ℝ T)).toContinuousLinearMap

set_option maxHeartbeats 800000 in
/-- The same error bound holds after averaging the phase-aligned unitaries.
It controls the induced trace norm uniformly on every finite reference. -/
theorem momentChannelAverage_difference_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : ℕ) (U V : Ω → Matrix.unitaryGroup I ℂ)
    (hU : Measurable U) (hV : Measurable V) {η : ℝ}
    (hη : ∀ ω, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(V ω).val - z • (U ω).val‖ ≤ η)
    (X : MomentMatrix I J ν) :
    traceNorm (momentChannelAverage μ ν V X - momentChannelAverage μ ν U X) ≤
      min 2 (2 * ν * η) * traceNorm X := by
  let diff (ω : Ω) : MomentMatrix I J ν := momentConjugation ν (V ω) X - momentConjugation ν (U ω) X
  let bound := min 2 (2 * ν * η) * traceNorm X
  have hv := integrable_momentConjugation (μ := μ) ν hV X
  have hu := integrable_momentConjugation (μ := μ) ν hU X
  have hi : Integrable diff μ := hv.sub hu
  have hmean : (∫ ω, diff ω ∂μ) = momentChannelAverage μ ν V X - momentChannelAverage μ ν U X :=
    integral_sub hv hu
  rw [← hmean]
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (∫ ω, diff ω ∂μ)
  rw [← ht]
  change tracePairReadout T (∫ ω, diff ω ∂μ) ≤ bound
  rw [← (tracePairReadout T).integral_comp_comm hi]
  have hpoint (ω : Ω) : tracePairReadout T (diff ω) ≤ bound := by
    obtain ⟨z, hz, hzη⟩ := hη ω
    exact ((trace_pair_le_traceNorm T (diff ω)).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all _) hT)).trans
      (momentConjugation_difference_bound ν (U ω) (V ω) X z hz hzη)
  calc
    _ ≤ ∫ _ : Ω, bound ∂μ :=
      integral_mono (ContinuousLinearMap.integrable_comp _ hi) (integrable_const _) hpoint
    _ = bound := by simp

/-- Diamond distance, as the supremum of trace norms over arbitrary finite
reference dimensions and all inputs in the Schatten-one unit ball. -/
def momentChannelDiamondDistance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : ℕ) (U V : Ω → Matrix.unitaryGroup I ℂ) : ℝ :=
  sSup {d | ∃ (r : ℕ) (X : MomentMatrix I (Fin r) ν), traceNorm X ≤ 1 ∧
    d = traceNorm (momentChannelAverage μ ν V X - momentChannelAverage μ ν U X)}

theorem momentChannelAverage_diamond_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : ℕ) (U V : Ω → Matrix.unitaryGroup I ℂ)
    (hU : Measurable U) (hV : Measurable V) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : ∀ ω, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(V ω).val - z • (U ω).val‖ ≤ η) :
    momentChannelDiamondDistance μ ν U V ≤ min 2 (2 * ν * η) := by
  apply csSup_le
  · refine ⟨_, 0, (0 : MomentMatrix I (Fin 0) ν), ?_, rfl⟩
    simp [traceNorm]
  · rintro d ⟨r, X, hX, rfl⟩
    exact (momentChannelAverage_difference_bound μ ν U V hU hV hη X).trans
      (mul_le_of_le_one_right (le_min zero_le_two (by positivity)) hX)

#print axioms phase_aligned_conjugation_difference
#print axioms momentConjugation_difference_bound
#print axioms twoCopyConjugation_difference_bound
#print axioms momentChannelAverage_difference_bound
#print axioms momentChannelAverage_diamond_bound

end SixBirdsBH.Replica.Scrambling
