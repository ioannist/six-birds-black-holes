import SixBirdsBH.Access.OperationalQuotient

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

theorem local_xz_y_trace (a : Option MeasurementAxis) (h : LocalOutcome a) :
    Matrix.trace ((localMeasurement a).op h () * yMatrix * ((localMeasurement a).op h ())ᴴ)=0 := by
  cases a with
  | none => norm_num [localMeasurement,Matrix.one_mul,Matrix.mul_one,yMatrix,Matrix.trace,Fin.sum_univ_succ]
  | some a =>
    cases a <;> change Matrix.trace (_*yMatrix*_)=0
    all_goals fin_cases h <;>
      norm_num [localMeasurement,MeasurementAxis.instrument,luders,MeasurementAxis.povm,
        SixBirdsBH.Examples.xPOVM_entry,zPOVM,basisState,Density.pure,Matrix.vecMulVec,
        yMatrix,Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Qubit]

variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]

/-- Every simultaneous local X/Z/idle round has zero response to the
all-Y tensor direction, on arbitrary nonempty finite wire sets. -/
theorem xz_layer_y_trace (a : W → Option MeasurementAxis) (h : LayerOutcome a) :
    Matrix.trace ((pauliLayerUnit a).branch h (FiniteTensor.matrix (fun _ : W => yMatrix)))=0 := by
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,pauliLayerUnit,pauliLayer,Instrument.product,
    ← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul,FiniteTensor.trace_matrix]
  simp_rw [local_xz_y_trace]
  simp

theorem xz_layer_probability_equal (a : W → Option MeasurementAxis) (h : LayerOutcome a)
    (ρ σ : Density (Basis W)) (c : ℂ)
    (he : ρ.matrix-σ.matrix=c • FiniteTensor.matrix (fun _ : W => yMatrix)) :
    (pauliLayerUnit a).probability h ρ=(pauliLayerUnit a).probability h σ := by
  have hz : Matrix.trace ((pauliLayerUnit a).branch h ρ.matrix)-
      Matrix.trace ((pauliLayerUnit a).branch h σ.matrix)=0 := by
    rw [← Matrix.trace_sub]
    change Matrix.trace (krausMap ((pauliLayerUnit a).op h) ρ.matrix-
      krausMap ((pauliLayerUnit a).op h) σ.matrix)=0
    have hs : krausMap ((pauliLayerUnit a).op h) ρ.matrix-
        krausMap ((pauliLayerUnit a).op h) σ.matrix=
          krausMap ((pauliLayerUnit a).op h) (ρ.matrix-σ.matrix) := by
      simp [krausMap,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
    rw [hs,he,krausMap_smul,Matrix.trace_smul]
    change c*Matrix.trace ((pauliLayerUnit a).branch h (FiniteTensor.matrix (fun _ : W => yMatrix)))=0
    rw [xz_layer_y_trace,mul_zero]
  exact congrArg Complex.re (sub_eq_zero.mp hz)

/-- The obstruction covers every depth-one word, not just selected tests.
Gate-only words have a unique history; X/Z rounds miss the all-Y direction. -/
theorem depth_one_y_blind (ρ σ : Density (Basis W)) (c : ℂ)
    (he : ρ.matrix-σ.matrix=c • FiniteTensor.matrix (fun _ : W => yMatrix)) :
    ProgramLawEq 1 ρ σ := by
  intro w hw h
  cases w with
  | nil =>
    simp [multiProgram,program,programWord,Instrument.probability,Instrument.branch,krausMap,
      ρ.trace_one,σ.trace_one]
  | cons a w =>
    cases w with
    | cons b w => simp only [multiDepth,List.length_cons] at hw; omega
    | nil =>
      cases a with
      | gates g =>
        change PUnit × PUnit at h
        have hp (τ : Density (Basis W)) :
            (multiProgram [MultiInstruction.gates g]).probability h τ=1 := by
          have hh := (multiProgram [MultiInstruction.gates g]).probability_sum τ
          change (∑ k : PUnit × PUnit,(multiProgram [MultiInstruction.gates g]).probability k τ)=1 at hh
          simpa only [Fintype.sum_prod_type,Fintype.sum_unique,Subsingleton.elim h (PUnit.unit,PUnit.unit)] using hh
        rw [hp,hp]
      | measure a =>
        have hh := xz_layer_probability_equal a.val h.1 ρ σ c he
        simpa only [multiProgram,program,programWord,MultiInstruction.instrument,Matrix.one_mul] using hh

end SixBirdsBH.Access
