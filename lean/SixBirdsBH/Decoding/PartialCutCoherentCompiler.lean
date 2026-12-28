import SixBirdsBH.Decoding.MultiAncilla.Frame
import SixBirdsBH.Decoding.NativeLeftReturn
import SixBirdsBH.Decoding.PartialCut.SourceFrameReturn

/-! Original-source coherent compiler, for every finite legal source/cut.
The word, paid ancillary outputs and native QuantumCode are constructed here.
Source success supplies only the semantic decoupling criterion, not a code,
matrix intertwiner, desired output or formation-dependent selector. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.PartialCutCoherentCompiler
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.ControlledPauli SixBirdsBH.Decoding.NativeOutput
open SixBirdsBH.Decoding.NativeLeftReturn SixBirdsBH.Decoding.BellReturn

universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

theorem registerPauli_explicit (b : Bool) (d : D) :
    registerPauli b d = (Pauli.mk 0
      (fun e => if e = d then !b else false) (fun e => if e = d then b else false)) := by
  apply Pauli.ext_labels
  · rfl
  · intro e
    apply bitValue_injective
    change (registerPauli b d).binary.1 e = bitValue (if e = d then !b else false)
    rw [registerPauli, labelPauli_binary]
    cases b <;> by_cases he : e = d <;>
      simp [registerAxis, xLabel, zLabel, Pi.single_apply, he, bitValue]
  · intro e
    apply bitValue_injective
    change (registerPauli b d).binary.2 e = bitValue (if e = d then b else false)
    rw [registerPauli, labelPauli_binary]
    cases b <;> by_cases he : e = d <;>
      simp [registerAxis, xLabel, zLabel, Pi.single_apply, he, bitValue]

theorem registerPauli_single_matrix (b : Bool) (d : D) :
    (registerPauli b d).matrix = (CliffordGate.single (axisGate b) d).matrix := by
  rw [registerPauli_explicit]
  simp only [Pauli.matrix, phase, Fin.val_zero, pow_zero, one_smul]
  have he : (fun e => qubitPauli (if e = d then !b else false) (if e = d then b else false)) =
      fun e => if e = d then axisMatrix b else 1 := by
    funext e
    cases b <;> by_cases h : e = d <;> simp [h, axisMatrix, qubitPauli]
  rw [he]
  change tensorSingle d (axisMatrix b) = _
  ext a c
  rw [tensorSingle_apply, singleGate_matrix_apply]
  cases b <;> rfl

theorem registerPauli_bell_axis (b : Bool) (d : D) :
    (registerPauli b d).matrix = binaryPauliMatrix (axisLabels b {d}) := by
  rw [registerPauli_explicit, binaryPauliMatrix_actual]
  apply congrArg Pauli.matrix
  apply Pauli.ext_labels
  · rfl
  · intro e
    cases b <;> by_cases h : e = d <;> simp [axisLabels, h]
  · intro e
    cases b <;> by_cases h : e = d <;> simp [axisLabels, h]

theorem globalAxis_register (b : Bool) (d : D) :
    globalAxis (W:=W) b d = tensorOnSum (1 : CMatrix (Basis W) _) (registerPauli b d).matrix := by
  rw [registerPauli_single_matrix]
  have h := cliffordWord_map_inr (V:=W) [CliffordGate.single (axisGate b) d]
  simpa only [List.map_cons, List.map_nil, CliffordGate.map,
    cliffordCircuitMatrix, Matrix.one_mul, globalAxis] using h

theorem native_code_bound (word : List (CliffordGate (W ⊕ D))) (bound : ℕ)
    (hbound : word.length ≤ bound) :
    (nativeOutputCode word).1.1.val = Fintype.card D ∧
    multiGateCount (nativeOutputCode word).1.2.1.val ≤ bound ∧
    multiGateDepth (nativeOutputCode word).1.2.1.val ≤ bound ∧
    multiMeasurementRounds (nativeOutputCode word).1.2.1.val = 0 ∧
    multiTCount (nativeOutputCode word).1.2.1.val = 0 := by
  rcases native_code_bill word with ⟨ha, hg, hd, hm, ht⟩
  exact ⟨ha, hg.trans_le hbound, hd.trans_le hbound, hm, ht⟩

variable {F Z : Type u} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def originalWord (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :=
  decoderWord (fun d => radiationLogical S c J hs false d)
    (fun d => radiationLogical S c J hs true d)

/-- Exactly card D paid fresh outputs, with only the native wire-selection
chart, and actual singleton-gate word depth. -/
def originalCode (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :=
  nativeOutputCode (originalWord S c J hs)

def compilationBound (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :=
  Fintype.card D * (12 * Fintype.card (Selected (accessSet (order:=order) c J)) + 5)

theorem original_word_bound (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :
    (originalWord S c J hs).length ≤ compilationBound (order:=order) c J :=
  decoderWord_bound _ _

theorem original_word_X (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (d : D) :
    cliffordCircuitMatrix (originalWord S c J hs) *
        globalRadiation (D:=D) (radiationLogical S c J hs false d).matrix =
      globalAxis false d * cliffordCircuitMatrix (originalWord S c J hs) := by
  exact decoderWord_X_intertwines _ _
    (fun e => radiationLogical_hermitian S c J hs false e)
    (fun e => radiationLogical_pair_anticommute S c J hs e)
    (fun e f => radiationLogical_same_commute S c J hs false e f)
    (fun e f hef => radiationLogical_other_commute S c J hs e f hef) d

theorem original_word_Z (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (d : D) :
    cliffordCircuitMatrix (originalWord S c J hs) *
        globalRadiation (D:=D) (radiationLogical S c J hs true d).matrix =
      globalAxis true d * cliffordCircuitMatrix (originalWord S c J hs) := by
  exact decoderWord_Z_intertwines _ _
    (fun e => radiationLogical_hermitian S c J hs true e)
    (fun e => radiationLogical_pair_anticommute S c J hs e)
    (fun e f => radiationLogical_same_commute S c J hs true e f)
    (fun e f hef => radiationLogical_other_commute S c J hs e f hef) d

theorem original_code_generator_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) (b : Bool) (d : D) :
    ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix) *
        (quantumCodeRun (originalCode S c J hs)
          (referenceAccess (coherentScheduleState S c J))).matrix =
      (quantumCodeRun (originalCode S c J hs)
        (referenceAccess (coherentScheduleState S c J))).matrix := by
  apply native_quantum_code_left_fixed (originalWord S c J hs)
    (referenceAccess (coherentScheduleState S c J)) (registerPauli b d).matrix
    (radiationLogical S c J hs b d).matrix (registerPauli b d).matrix
  · exact radiationLogical_source_left_fixed S c J hs b d
  · rw [← globalAxis_register]
    cases b
    · exact original_word_X S c J hs d
    · exact original_word_Z S c J hs d

/-- Actual native recovery of the complete original quantum diary, not only
its computational basis or a diagonal marginal. The SAME code works on the
actual formation-averaged Ref/access density. -/
theorem original_code_exact (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :
    QuantumExactSuccess (referenceAccess (coherentScheduleState S c J)) (originalCode S c J hs) := by
  apply bell_of_generator_left_fixed
  · intro d
    simpa only [registerPauli_bell_axis] using original_code_generator_left_fixed S c J hs false d
  · intro d
    simpa only [registerPauli_bell_axis] using original_code_generator_left_fixed S c J hs true d

theorem original_code_uniform_formation (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :
    ∀ f : F → Bool, QuantumExactSuccess (conditionedReferenceAccess S c J f) (originalCode S c J hs) := by
  classical
  let code := originalCode S c J hs
  letI : Fintype (MultiHistory code.1.2.1.val) :=
    SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)) := inferInstance
  have hM := coherent_recovery_uniform_formation S c J (quantumCodeFamily code)
    ((quantumCodeFamily_run code _).trans (original_code_exact S c J hs))
  intro f
  exact (quantumCodeFamily_run code _).symm.trans (hM f)

/-- All charges belong to that SAME native code; zero outputs use the genuine
zero-ancilla branch. No optimality or gate-synthesis runtime bound is asserted. -/
theorem original_code_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :
    (originalCode S c J hs).1.1.val = Fintype.card D ∧
    multiGateCount (originalCode S c J hs).1.2.1.val ≤ compilationBound (order:=order) c J ∧
    multiGateDepth (originalCode S c J hs).1.2.1.val ≤ compilationBound (order:=order) c J ∧
    multiMeasurementRounds (originalCode S c J hs).1.2.1.val = 0 ∧
    multiTCount (originalCode S c J hs).1.2.1.val = 0 := by
  exact native_code_bound (originalWord S c J hs) _ (original_word_bound S c J hs)

/-- Original C.2 coherent existence/resource return, with every source and
formation quantifier retained. J=empty is the radiation-only specialization. -/
theorem original_coherent_native_compiler (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : CoherentSuccess S c J) :
    ∃ depth ≤ compilationBound (order:=order) c J,
    ∃ code : QuantumCode (Selected (accessSet (order:=order) c J)) D (Fintype.card D) depth,
      QuantumExactSuccess (referenceAccess (coherentScheduleState S c J)) code ∧
      (∀ f : F → Bool, QuantumExactSuccess (conditionedReferenceAccess S c J f) code) ∧
      code.1.1.val = Fintype.card D ∧
      multiGateCount code.1.2.1.val ≤ compilationBound (order:=order) c J ∧
      multiMeasurementRounds code.1.2.1.val = 0 ∧ multiTCount code.1.2.1.val = 0 := by
  refine ⟨(originalWord S c J hs).length, original_word_bound S c J hs,
    originalCode S c J hs, original_code_exact S c J hs,
    original_code_uniform_formation S c J hs, ?_⟩
  have hb := original_code_bill S c J hs
  exact ⟨hb.1, hb.2.1, hb.2.2.2.1, hb.2.2.2.2⟩

end SixBirdsBH.Decoding.PartialCutCoherentCompiler

#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.registerPauli_single_matrix
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.globalAxis_register
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_word_X
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_word_Z
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_code_generator_left_fixed
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_code_exact
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_code_uniform_formation
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_code_bill
#print axioms SixBirdsBH.Decoding.PartialCutCoherentCompiler.original_coherent_native_compiler
