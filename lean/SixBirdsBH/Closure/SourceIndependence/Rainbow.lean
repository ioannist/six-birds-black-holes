import SixBirdsBH.Evaporation.OriginalCircuitReturn.Entropy
import SixBirdsBH.Access.NativeEncodedPartner
import SixBirdsBH.Prediction.IslandRows
import SixBirdsBH.Recovery.CoherentPersistence
import SixBirdsBH.Decoding.ControlledPauli.Local
import SixBirdsBH.Prediction.QuantumPrefixSplit.Original
import SixBirdsBH.Decoding.OneWireRecovery
import SixBirdsBH.Recovery.ResponseObstruction
import SixBirdsBH.Decoding.MeasurementPrograms

/-! An original three-physical-wire source: diary0, blank B1, blank A2.
The source prepares Bell(B,A) and rotates D by H before any emission.
Emission is B,D,A. All entropy statements use the ORIGINAL production
constructors and their proved packed-rank return, not supplied arrays. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.SourceIndependence.Rainbow
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn

set_option maxHeartbeats 2400000
attribute [local instance] Classical.propDecidable

def D : Fin 3 := 0
def B : Fin 3 := 1
def A : Fin 3 := 2

def order : Fin 3 ≃ Fin 3 := Equiv.swap 0 1

def word : List (CliffordGate (Fin 3)) :=
  [.single .h B, .cx B A (by decide), .single .h D]

def schedule : LegalSchedule order := firstSchedule order word

def classicalInput (d : Fin 2) : Density (Basis (Fin 3) × Basis (Fin 0)) :=
  OriginalCircuitReturn.classicalInput 3 1 0 (by decide) d.val 0

def quantumInput : Density (Basis (Fin 3) × Basis (Fin 1)) :=
  OriginalCircuitReturn.quantumInput 3 1 0 (by decide) 0

theorem classical_production_valid (d : Fin 2) :
    ProductionValid 3 1 0 d.val 0 false false := by
  have hd := d.isLt
  norm_num [ProductionValid]

theorem quantum_production_valid :
    ProductionValid 3 1 0 0 0 true false := by norm_num [ProductionValid]

theorem actual_wire_order : order B=0 ∧ order D=1 ∧ order A=2 := by
  decide

private theorem classical_rank (d : Fin 2) (t : Fin 4) :
    packedReadout (radiationMask order t.val)
      (numericClassical 3 1 0 (by decide)
        (fun q => d.val.testBit q.val) (fun q => (0:ℕ).testBit q.val) ++
        legalPrefix schedule t.val (le_refl 3)) = ![0,1,1,0] t := by
  fin_cases d <;> fin_cases t <;> decide

private theorem quantum_rank (t : Fin 4) :
    packedReadout (radiationMask order t.val)
      (numericQuantum 3 1 0 (by decide) (fun q => (0:ℕ).testBit q.val) ++
        legalPrefix schedule t.val (by decide : 3≤4)) = ![0,1,2,1] t := by
  fin_cases t <;> decide

/-- Literal original classical entropy path, valid for BOTH original words. -/
theorem classical_entropy (d : Fin 2) (t : Fin 4) :
    schedule.entropy (classicalInput d) t.val = (![0,1,1,0] t : ℕ) := by
  unfold classicalInput
  rw [original_classical_entropy (classical_production_valid d)]
  exact_mod_cast classical_rank d t

/-- The original Bell(D,Ref) constructor has the distinct path0,1,2,1. -/
theorem quantum_entropy (t : Fin 4) :
    schedule.entropy quantumInput t.val = (![0,1,2,1] t : ℕ) := by
  unfold quantumInput
  rw [original_quantum_entropy quantum_production_valid]
  exact_mod_cast quantum_rank t

theorem classical_tropical (d : Fin 2) (t : Fin 4) :
    schedule.entropy (classicalInput d) t.val = (min t.val (3-t.val) : ℕ) := by
  rw [classical_entropy]
  fin_cases t <;> norm_num

theorem quantum_tropical (t : Fin 4) :
    schedule.entropy quantumInput t.val = (min t.val (3-t.val+1) : ℕ) := by
  rw [quantum_entropy]
  fin_cases t <;> norm_num

theorem quantum_Page_two :
    schedule.entropy quantumInput 2=2 ∧
    ∀ t : Fin 4, t≠2 → schedule.entropy quantumInput t.val<2 := by
  constructor
  · simpa using quantum_entropy (2 : Fin 4)
  · intro t ht
    rw [quantum_entropy]
    fin_cases t <;> first | exact (ht rfl).elim | norm_num

/-- This is the exact original physical/Ref register numbering. -/
theorem original_coordinates :
    (physicalChart 3 1 0 (by decide) (.inl (0 : Fin 1))).val=0 ∧
    (physicalChart 3 1 0 (by decide) (.inr (.inr (0 : Fin 2)))).val=1 ∧
    (physicalChart 3 1 0 (by decide) (.inr (.inr (1 : Fin 2)))).val=2 ∧
    (quantumChart 3 1 0 (by decide) (.inl (.inr (0 : Fin 1)))).val=3 := by
  decide

private def typedWord : List (CliffordGate (Unit ⊕ Bool)) :=
  bellWord.map (CliffordGate.map Function.Embedding.inr) ++
    [.single .h (.inl ())]

private theorem word_typed : word =
    typedWord.map (CliffordGate.map bellPartnerSplit.symm.toEmbedding) := rfl

def localChart : Basis (Fin 3) ≃ (Qubit × (Qubit × Qubit)) := jointBasis

private def tensorChart : Basis (Unit ⊕ Bool) ≃ (Qubit × (Qubit × Qubit)) :=
  (sumBasisEquiv Unit Bool).trans (Equiv.prodCongr unitBasisEquiv twoBasisEquiv)

private theorem chart_diagram :
    (wireBasisEquiv bellPartnerSplit.symm).trans localChart = tensorChart := by
  apply Equiv.ext
  intro b
  rfl

private theorem typed_matrix : cliffordCircuitMatrix typedWord =
    tensorOnSum (singleWireMatrix .h hadamardCoefficient)
      (cliffordCircuitMatrix bellWord) := by
  have hs : ([.single .h (.inl ())] : List (CliffordGate (Unit ⊕ Bool))) =
      ([.single .h ()] : List (CliffordGate Unit)).map
        (CliffordGate.map Function.Embedding.inl) := rfl
  have hu : cliffordCircuitMatrix ([.single .h ()] : List (CliffordGate Unit)) =
      singleWireMatrix .h hadamardCoefficient := by
    ext a b
    simp only [cliffordCircuitMatrix, Matrix.one_mul]
    rw [singleGate_matrix_apply]
    have he : (fun w : {w : Unit // w≠()} => a w.val) =
        (fun w => b w.val) := by
      funext w
      exact (w.property (Subsingleton.elim _ _)).elim
    rw [if_pos he, mul_one]
    rfl
  rw [typedWord, cliffordCircuit_append, hs,
    cliffordWord_map_inl, cliffordWord_map_inr, hu]
  rw [← tensorOnSum_mul]
  rw [Matrix.mul_one, Matrix.one_mul]

/-- Full operator diagram: Bell preparation on the actual blanks, H on
the ORIGINAL diary. It holds independently of any source symmetry. -/
theorem source_matrix : relocate localChart (cliffordCircuitMatrix word) =
    SingleClifford.h.matrix hadamardCoefficient ⊗ₖ
      relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) := by
  rw [word_typed, cliffordWord_map_equiv, relocate_trans, chart_diagram,
    typed_matrix]
  ext ⟨d,ab⟩ ⟨e,cd⟩
  change relocate tensorChart (tensorOnSum
    (singleWireMatrix .h hadamardCoefficient) (cliffordCircuitMatrix bellWord))
      (d,ab) (e,cd) = _
  rfl

private def diaryInput (d : Fin 2) : Density (Basis Unit) :=
  basisState (fun _ => d)

private theorem classical_initial :
    (originalClassical 3 1 0 (by decide) d.val 0).reindex
      (wireBasisEquiv bellPartnerSplit) =
      wireTensor (diaryInput d) (basisState (zeroWord Bool)) := by
  unfold originalClassical classicalConditioned diaryInput
  rw [basisState_reindex, basisState_reindex, wireTensor_basis]
  congr 1
  funext q
  rcases q with u | b
  · cases u
    fin_cases d <;> rfl
  · cases b <;> fin_cases d <;> rfl

private theorem classical_input_marginal (d : Fin 2) :
    (classicalInput d).marginalRight=originalClassical 3 1 0 (by decide) d.val 0 := by
  apply density_ext
  ext i j
  simp only [classicalInput, OriginalCircuitReturn.classicalInput,
    productSource, Density.marginalRight, partialTraceRight,
    Density.reindex, Matrix.submatrix_apply, Fintype.sum_unique]
  congr 1 <;> funext q <;> fin_cases q <;> rfl

private theorem classical_initial_local (d : Fin 2) :
    (originalClassical 3 1 0 (by decide) d.val 0).reindex localChart =
      ((diaryInput d).reindex unitBasisEquiv).tensor (basisState ((0,0) : Qubit × Qubit)) := by
  have hc : (wireBasisEquiv bellPartnerSplit).trans tensorChart=localChart := by
    apply Equiv.ext
    intro b
    rfl
  rw [← hc, ← density_reindex_trans, classical_initial]
  rw [wireTensor, density_reindex_trans]
  have he : (sumBasisEquiv Unit Bool).symm.trans tensorChart =
      Equiv.prodCongr unitBasisEquiv twoBasisEquiv := by
    apply Equiv.ext
    intro p
    rfl
  rw [he, tensor_reindex_pair, basisState_reindex]
  rfl

/-- Physical AB selector retains B1/A2 and traces the actual diary0. -/
def abChart : Basis (Fin 3) ≃ ((Qubit × Qubit) × Qubit) :=
  localChart.trans (Equiv.prodComm _ _)

def classicalAB (d : Fin 2) : Density (Qubit × Qubit) :=
  (((schedule.state (classicalInput d) 1).marginalRight).reindex abChart).marginalRight

theorem classical_AB_bell (d : Fin 2) : classicalAB d=bellDensity Qubit := by
  have hm : schedule.cumulative 1=cliffordCircuitMatrix word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive order word (by decide) 1 (by decide))
  unfold classicalAB abChart
  rw [← density_reindex_trans, LegalSchedule.state_physical_marginal,
    classical_input_marginal, density_reindex_encode]
  rw [classical_initial_local]
  have hp : relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) *
      (basisState ((0,0) : Qubit × Qubit)).matrix *
      (relocate twoBasisEquiv (cliffordCircuitMatrix bellWord))ᴴ =
        (bellDensity Qubit).matrix := by
    have hh := bell_pair_circuit_return
    unfold circuitZeroDensity at hh
    rw [density_reindex_encode, basisState_reindex] at hh
    exact congrArg Density.matrix hh
  apply density_ext
  ext i j
  simp only [Density.marginalRight, partialTraceRight, Density.reindex,
    Density.encode, Matrix.submatrix_apply]
  rw [hm, source_matrix]
  simp only [Density.tensor, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hp]
  change (∑ x : Qubit,
    (SingleClifford.h.matrix hadamardCoefficient *
      ((diaryInput d).reindex unitBasisEquiv).matrix *
      (SingleClifford.h.matrix hadamardCoefficient)ᴴ) x x *
        (bellDensity Qubit).matrix i j) = _
  rw [← Finset.sum_mul]
  have ht := (((diaryInput d).reindex unitBasisEquiv).encode
    (SingleClifford.h.matrix hadamardCoefficient)
    (SingleClifford.isometry .h _ hadamardCoefficient_norm)).trace_one
  change Matrix.trace (SingleClifford.h.matrix hadamardCoefficient *
    ((diaryInput d).reindex unitBasisEquiv).matrix *
    (SingleClifford.h.matrix hadamardCoefficient)ᴴ)=1 at ht
  change (Matrix.trace _)*_= _
  rw [ht, one_mul]

theorem named_AB_overlap (d : Fin 2) : bellOverlap (classicalAB d)=1 := by
  rw [classical_AB_bell]
  norm_num [bellOverlap, Matrix.trace, Matrix.mul_apply, bell_density_entry,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Qubit]

/-- Actual cut1 radiation B, after tracing original D and inside A. -/
def classicalFirstRadiation (d : Fin 2) : Density Qubit := (classicalAB d).marginalRight

theorem classical_first_radiation (d : Fin 2) :
    classicalFirstRadiation d=maximallyMixed Qubit := by
  rw [classicalFirstRadiation, classical_AB_bell, bellDensity_marginal]

theorem classical_cut_split : classicalFirstRadiation 0=classicalFirstRadiation 1 := by
  rw [classical_first_radiation, classical_first_radiation]

private theorem classical_whole (d : Fin 2) :
    ((schedule.state (classicalInput d) 2).marginalRight).reindex localChart =
      (hadamardDiary d).tensor (bellDensity Qubit) := by
  have hm : schedule.cumulative 2=cliffordCircuitMatrix word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive order word (by decide) 2 (by decide))
  have hd : (diaryInput d).reindex unitBasisEquiv=basisState d := by
    rw [diaryInput, basisState_reindex]
    rfl
  have hp : relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) *
      (basisState ((0,0) : Qubit × Qubit)).matrix *
      (relocate twoBasisEquiv (cliffordCircuitMatrix bellWord))ᴴ =
        (bellDensity Qubit).matrix := by
    have hh := bell_pair_circuit_return
    unfold circuitZeroDensity at hh
    rw [density_reindex_encode, basisState_reindex] at hh
    exact congrArg Density.matrix hh
  rw [LegalSchedule.state_physical_marginal, classical_input_marginal,
    density_reindex_encode, classical_initial_local, hd]
  apply density_ext
  simp only [Density.encode]
  rw [hm, source_matrix]
  simp only [Density.tensor, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hp, hadamardDiary, hUnitary,
    OneGate.matrix, Density.encode]

/-- At cut2 the selected original D0 is outside; B1 and inside A2 are traced. -/
def classicalEmittedDiary (d : Fin 2) : Density Qubit :=
  (((schedule.state (classicalInput d) 2).marginalRight).reindex localChart).marginalRight

theorem classical_emitted_diary_return (d : Fin 2) :
    classicalEmittedDiary d=hadamardDiary d := by
  rw [classicalEmittedDiary, classical_whole, density_tensor_marginal]

theorem future_X_probability (d b : Fin 2) :
    outcomeProbability xPOVM b (classicalEmittedDiary d)=if b=d then 1 else 0 := by
  rw [classical_emitted_diary_return, xPOVM_hadamard_probability]

/-- A real one-round X instrument, with its complete actual outcome law. -/
theorem future_X_record (d : Fin 2) :
    measurementReadout [.x] Prod.fst (classicalEmittedDiary d)=FiniteLaw.point d := by
  rw [classical_emitted_diary_return]
  exact measurement_x_readout d

/-- Identical current FULL radiation, different actual future instrument laws. -/
theorem actual_source_strictness :
    classicalFirstRadiation 0=classicalFirstRadiation 1 ∧
      measurementReadout [.x] Prod.fst (classicalEmittedDiary 0) ≠
        measurementReadout [.x] Prod.fst (classicalEmittedDiary 1) := by
  refine ⟨classical_cut_split, ?_⟩
  rw [future_X_record, future_X_record]
  intro h
  have hh := congrArg (fun μ : FiniteLaw (Fin 2) => μ.mass 0) h
  norm_num [FiniteLaw.point] at hh

/-- Literal Ref,D,B,A coordinates; no Schmidt basis is chosen. -/
def wholeChart : (Basis (Fin 3) × Basis (Fin 1)) ≃
    ((Qubit × Qubit) × (Qubit × Qubit)) where
  toFun p := ((p.2 0,p.1 0),(p.1 1,p.1 2))
  invFun p := (![p.1.2,p.2.1,p.2.2],fun _ => p.1.1)
  left_inv p := by
    apply Prod.ext
    · funext q; fin_cases q <;> rfl
    · funext q; fin_cases q; rfl
  right_inv p := by rcases p with ⟨⟨r,d⟩,⟨b,a⟩⟩; rfl

private theorem quantum_initial : quantumInput.reindex wholeChart =
    (bellDensity Qubit).tensor (basisState ((0,0) : Qubit × Qubit)) := by
  unfold quantumInput OriginalCircuitReturn.quantumInput productSource
  rw [density_reindex_trans, density_reindex_trans]
  have hc :
      (wireBasisEquiv (physicalEnvironmentChart 3 1 4 rfl)).symm.trans
        ((sumBasisEquiv (Fin 3) (Fin 1)).trans wholeChart) =
      SixBirdsBH.Prediction.QuantumPrefixSplit.holeActionChart.trans
        (Equiv.prodCongr (Equiv.prodComm Qubit Qubit) (Equiv.refl _)) := by
    apply Equiv.ext
    intro p
    rfl
  rw [hc, ← density_reindex_trans,
    SixBirdsBH.Prediction.QuantumPrefixSplit.original_source_chart]
  rw [SixBirdsBH.Prediction.QuantumPrefixSplit.sourceBeforeCopy,
    tensor_reindex_pair, bellDensity_swap]
  rfl

private theorem whole_matrix :
    relocate wholeChart (cliffordCircuitMatrix word ⊗ₖ (1 : CMatrix (Basis (Fin 1)) _)) =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ SingleClifford.h.matrix hadamardCoefficient) ⊗ₖ
        relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) := by
  ext ⟨⟨r,d⟩,ab⟩ ⟨⟨s,e⟩,cd⟩
  have hh := congrArg (fun M : CMatrix (Qubit × (Qubit × Qubit)) _ => M (d,ab) (e,cd))
    source_matrix
  change cliffordCircuitMatrix word ![d,ab.1,ab.2] ![e,cd.1,cd.2] =
    (SingleClifford.h.matrix hadamardCoefficient) d e *
      relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) ab cd at hh
  change cliffordCircuitMatrix word ![d,ab.1,ab.2] ![e,cd.1,cd.2] *
      (1 : CMatrix (Basis (Fin 1)) _) (fun _ => r) (fun _ => s) = _
  rw [hh]
  have he : (fun _ : Fin 1 => r)=(fun _ => s) ↔ r=s :=
    ⟨fun h => congrFun h 0, fun h => congrArg (fun t => fun _ : Fin 1 => t) h⟩
  simp only [Matrix.one_apply, he, Matrix.kronecker_apply]
  ring

def quantumWhole (t : ℕ) := (schedule.state quantumInput t).reindex wholeChart

/-- Full ORIGINAL quantum source: original Ref/H(D) and named Bell(B,A). -/
theorem quantum_whole (t : ℕ) (ht : 1≤t) : quantumWhole t =
    (oneEncodedBell [.h]).tensor (bellDensity Qubit) := by
  have hm : schedule.cumulative t=cliffordCircuitMatrix word := by
    rw [← LegalSchedule.compiled_matrix]
    exact congrArg cliffordCircuitMatrix
      (first_schedule_compiled_positive order word (by decide) t ht)
  have hp : relocate twoBasisEquiv (cliffordCircuitMatrix bellWord) *
      (basisState ((0,0) : Qubit × Qubit)).matrix *
      (relocate twoBasisEquiv (cliffordCircuitMatrix bellWord))ᴴ =
        (bellDensity Qubit).matrix := by
    have hh := bell_pair_circuit_return
    unfold circuitZeroDensity at hh
    rw [density_reindex_encode, basisState_reindex] at hh
    exact congrArg Density.matrix hh
  unfold quantumWhole LegalSchedule.state
  rw [density_reindex_encode, quantum_initial]
  apply density_ext
  simp only [Density.encode, Density.tensor]
  rw [hm, whole_matrix, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hp]
  simp only [oneEncodedBell, oneRun, oneWordChannel, isometryFamily_reference,
    oneWordMatrix, Matrix.one_mul, OneGate.matrix, Density.encode]

def quantumAB : Density (Qubit × Qubit) :=
  ((quantumWhole 1).reindex (Equiv.prodComm _ _)).marginalRight

theorem quantum_AB_bell : quantumAB=bellDensity Qubit := by
  rw [quantumAB, quantum_whole 1 (by omega)]
  apply density_ext
  ext i j
  change (∑ x, (oneEncodedBell [.h]).matrix x x * (bellDensity Qubit).matrix i j)=_
  rw [← Finset.sum_mul]
  change Matrix.trace (oneEncodedBell [.h]).matrix * _ = _
  rw [(oneEncodedBell [.h]).trace_one, one_mul]

theorem quantum_named_AB_overlap : bellOverlap quantumAB=1 := by
  rw [quantum_AB_bell]
  norm_num [bellOverlap, Matrix.trace, Matrix.mul_apply, bell_density_entry,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Qubit]

/-- At cut1 these are exactly Ref/B outside and D/A inside. -/
def firstCutChart : ((Qubit × Qubit) × (Qubit × Qubit)) ≃
    ((Qubit × Qubit) × (Qubit × Qubit)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def firstRadiation : Density (Qubit × Qubit) :=
  ((quantumWhole 1).reindex firstCutChart).marginalRight

private theorem encoded_reference : (oneEncodedBell [.h]).marginalRight=maximallyMixed Qubit := by
  rw [oneEncodedBell, oneRun, oneWordChannel, isometryFamily_reference]
  change (interiorEvolution (bellDensity Qubit) (oneWordMatrix [.h])
    (oneWordMatrix_isometry [.h])).marginalRight=_
  rw [interiorEvolution_marginal, bellDensity_marginal]

theorem first_radiation_independent : firstRadiation =
    (maximallyMixed Qubit).tensor (maximallyMixed Qubit) := by
  rw [firstRadiation, quantum_whole 1 (by omega)]
  apply density_ext
  ext i j
  change (∑ p : Qubit × Qubit,
    (oneEncodedBell [.h]).matrix (i.1,p.1) (j.1,p.1) *
      (bellDensity Qubit).matrix (i.2,p.2) (j.2,p.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  change (oneEncodedBell [.h]).marginalRight.matrix i.1 j.1 *
    (bellDensity Qubit).marginalRight.matrix i.2 j.2 = _
  rw [encoded_reference, bellDensity_marginal]
  rfl

/-- No arbitrary radiation-only CPTP decoder works before original D emits. -/
theorem no_recovery_before_D : ¬CoherentRecovery firstRadiation := by
  apply coherent_kernel_obstruction firstRadiation (!![1,0;0,-1] : CMatrix Qubit Qubit)
  · intro h
    have hh := congrArg (fun M : CMatrix Qubit Qubit => M 0 0) h
    norm_num at hh
  · rw [first_radiation_independent]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [encodedOperator, referenceBlock, Density.tensor, maximallyMixed,
        Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, Qubit]

/-- At cut2 D0 is an emitted wire; this traces the available B1 and retained A2. -/
def emittedDiary : Density (Qubit × Qubit) := (quantumWhole 2).marginalRight

theorem emitted_diary_return : emittedDiary=oneEncodedBell [.h] := by
  rw [emittedDiary, quantum_whole 2 (by omega), density_tensor_marginal]

theorem one_H_recovery_after_D : oneRun [.h] emittedDiary=bellDensity Qubit := by
  rw [emitted_diary_return]
  simpa only [oneInverseWord, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_singleton, OneGate.inverse] using one_inverse_recovery [.h]

/-- Exact D*=1 in the existing fixed-diary-output native one-wire language. -/
theorem fixed_output_minimum_depth (depth : ℕ) : OneSuccessAtDepth emittedDiary depth ↔ 1≤depth := by
  rw [emitted_diary_return, ← oneTerminalSource_encoded]
  exact one_hadamard_minimum_depth depth

def classicalPath (d : Fin 2) (c : EvaporationClock 3) : EntropyGrid 3 :=
  entropyIndex 3 (schedule.entropy (classicalInput d) c.val)

def quantumPath (_ : Unit) (c : EvaporationClock 3) : EntropyGrid 3 :=
  entropyIndex 3 (schedule.entropy quantumInput c.val)

theorem classical_path_literal (d : Fin 2) (c : EvaporationClock 3) :
    (classicalPath d c).val=min c.val (3-c.val) := by
  unfold classicalPath
  rw [classical_tropical, entropyIndex_nat]
  exact min_le_of_right_le (Nat.sub_le _ _)

theorem quantum_path_literal (u : Unit) (c : EvaporationClock 3) :
    (quantumPath u c).val=min c.val (3-c.val+1) := by
  unfold quantumPath
  rw [quantum_tropical, entropyIndex_nat]
  exact (Nat.min_le_left _ _).trans (Nat.le_of_lt_succ c.isLt)

/-- The ORIGINAL classical path gives the literal island kernel for every prior. -/
theorem classical_island (μ : FiniteLaw (Fin 2)) :
    ∀ c : EvaporationClock 3, c.val<3 →
      SixBirdsBH.Information.misspecification (μ.atClock c) (pathObservation classicalPath)
        (fun h => FiniteLaw.point
          (pathObservation classicalPath (scheduleMicroNext h))) (islandKernel 0)=0 := by
  apply (path_island_all_zero_iff μ classicalPath 0 ?_).mpr
  · intro d _ c
    simpa using classical_path_literal d c
  · intro d _
    apply Fin.ext
    simpa using classical_path_literal d (0 : EvaporationClock 3)

/-- The original conditioned quantum path has the one-diary island parameter. -/
theorem quantum_island (μ : FiniteLaw Unit) :
    ∀ c : EvaporationClock 3, c.val<3 →
      SixBirdsBH.Information.misspecification (μ.atClock c) (pathObservation quantumPath)
        (fun h => FiniteLaw.point
          (pathObservation quantumPath (scheduleMicroNext h))) (islandKernel 1)=0 := by
  apply (path_island_all_zero_iff μ quantumPath 1 ?_).mpr
  · intro u _ c
    exact quantum_path_literal u c
  · intro u _
    apply Fin.ext
    simpa using quantum_path_literal u (0 : EvaporationClock 3)

#print axioms classical_production_valid
#print axioms quantum_production_valid
#print axioms actual_wire_order
#print axioms classical_entropy
#print axioms quantum_entropy
#print axioms classical_tropical
#print axioms quantum_tropical
#print axioms quantum_Page_two
#print axioms original_coordinates
#print axioms source_matrix
#print axioms classical_AB_bell
#print axioms named_AB_overlap
#print axioms classical_first_radiation
#print axioms classical_cut_split
#print axioms classical_emitted_diary_return
#print axioms future_X_probability
#print axioms future_X_record
#print axioms actual_source_strictness
#print axioms quantum_whole
#print axioms quantum_AB_bell
#print axioms quantum_named_AB_overlap
#print axioms first_radiation_independent
#print axioms no_recovery_before_D
#print axioms emitted_diary_return
#print axioms one_H_recovery_after_D
#print axioms fixed_output_minimum_depth
#print axioms classical_path_literal
#print axioms quantum_path_literal
#print axioms classical_island
#print axioms quantum_island

end SixBirdsBH.Closure.SourceIndependence.Rainbow
