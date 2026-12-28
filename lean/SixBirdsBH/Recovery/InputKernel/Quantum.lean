import SixBirdsBH.Recovery.InputKernel.Source
import SixBirdsBH.Decoding.PartialCutCoherentCompiler

/-! UNCHECKED until focused receipt. NoBadQ directly constructs ONE paid
native quantum code, with actual original Bell return and the SAME code for
all formation rows. No semantic success premise or final-channel transfer. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.ControlledPauli SixBirdsBH.Decoding.NativeOutput
open SixBirdsBH.Decoding.NativeLeftReturn SixBirdsBH.Decoding.BellReturn
open SixBirdsBH.Decoding.PartialCutCoherentCompiler
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

def quantumWord (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :=
  decoderWord (quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ false)
    (quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ true)

def quantumCode (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :=
  nativeOutputCode (quantumWord S c J hQ)

def quantumGateBound (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :=
  Fintype.card D*(12*Fintype.card (Selected (accessSet (order:=order) c J))+5)

theorem quantumGateBound_card (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :
    quantumGateBound (order:=order) c J=Fintype.card D*(12*(accessSet (order:=order) c J).card+5) := by
  simp [quantumGateBound,Selected]

theorem quantum_word_bound (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :
    (quantumWord S c J hQ).length≤quantumGateBound (order:=order) c J := decoderWord_bound _ _

theorem quantum_word_X (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) (d : D) :
    cliffordCircuitMatrix (quantumWord S c J hQ)*
      globalRadiation (D:=D) (quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ false d).matrix=
      globalAxis false d*cliffordCircuitMatrix (quantumWord S c J hQ) := by
  exact decoderWord_X_intertwines _ _
    (fun e=>quantumAxis_hermitian _ _ hQ false e)
    (fun e=>quantumAxis_pair_anticommute _ _ hQ e)
    (fun e f=>quantumAxis_same_commute _ _ hQ false e f)
    (fun e f hef=>quantumAxis_other_commute _ _ hQ e f hef) d

theorem quantum_word_Z (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) (d : D) :
    cliffordCircuitMatrix (quantumWord S c J hQ)*
      globalRadiation (D:=D) (quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ true d).matrix=
      globalAxis true d*cliffordCircuitMatrix (quantumWord S c J hQ) := by
  exact decoderWord_Z_intertwines _ _
    (fun e=>quantumAxis_hermitian _ _ hQ true e)
    (fun e=>quantumAxis_pair_anticommute _ _ hQ e)
    (fun e f=>quantumAxis_same_commute _ _ hQ true e f)
    (fun e f hef=>quantumAxis_other_commute _ _ hQ e f hef) d

theorem quantum_code_generator_left_fixed (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) (b : Bool) (d : D) :
    ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix)*
      (quantumCodeRun (quantumCode S c J hQ) (referenceAccess (coherentScheduleState S c J))).matrix=
      (quantumCodeRun (quantumCode S c J hQ) (referenceAccess (coherentScheduleState S c J))).matrix := by
  apply native_quantum_code_left_fixed (quantumWord S c J hQ)
    (referenceAccess (coherentScheduleState S c J)) (registerPauli b d).matrix
    (quantumAxis (S.compiled c.val) (accessSet (order:=order) c J) hQ b d).matrix (registerPauli b d).matrix
  · exact noBadQ_original_source_left_fixed S c J hQ b d
  · rw [←globalAxis_register]
    cases b
    · exact quantum_word_X S c J hQ d
    · exact quantum_word_Z S c J hQ d

theorem noBadQ_code_exact (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :
    QuantumExactSuccess (referenceAccess (coherentScheduleState S c J)) (quantumCode S c J hQ) := by
  apply bell_of_generator_left_fixed
  · intro d
    simpa only [registerPauli_bell_axis] using quantum_code_generator_left_fixed S c J hQ false d
  · intro d
    simpa only [registerPauli_bell_axis] using quantum_code_generator_left_fixed S c J hQ true d

theorem noBadQ_code_uniform_formation (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :
    ∀f : F→Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f) (quantumCode S c J hQ) := by
  classical
  let code := quantumCode S c J hQ
  letI : Fintype (MultiHistory code.1.2.1.val) := SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1) := inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)) := inferInstance
  have hM := coherent_recovery_uniform_formation S c J (quantumCodeFamily code)
    ((quantumCodeFamily_run code _).trans (noBadQ_code_exact S c J hQ))
  intro f
  exact (quantumCodeFamily_run code _).symm.trans (hM f)

theorem noBadQ_code_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :
    (quantumCode S c J hQ).1.1.val=Fintype.card D ∧
    multiGateCount (quantumCode S c J hQ).1.2.1.val≤quantumGateBound (order:=order) c J ∧
    multiGateDepth (quantumCode S c J hQ).1.2.1.val≤quantumGateBound (order:=order) c J ∧
    multiMeasurementRounds (quantumCode S c J hQ).1.2.1.val=0 ∧
    multiTCount (quantumCode S c J hQ).1.2.1.val=0 :=
  native_code_bound (quantumWord S c J hQ) _ (quantum_word_bound S c J hQ)

/-- Native code is the CONCLUSION of the criterion, with its actual resource
charges. Empty D uses the actual zero-output/zero-ancilla native branch. -/
theorem noBadQ_native_recovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hQ:NoBadQ (S.compiled c.val) (accessSet (order:=order) c J)) :
    ∃depth≤quantumGateBound (order:=order) c J,
    ∃code : QuantumCode (Selected (accessSet (order:=order) c J)) D (Fintype.card D) depth,
      QuantumExactSuccess (referenceAccess (coherentScheduleState S c J)) code ∧
      (∀f : F→Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f) code) ∧
      code.1.1.val=Fintype.card D ∧
      multiGateCount code.1.2.1.val≤quantumGateBound (order:=order) c J ∧
      multiMeasurementRounds code.1.2.1.val=0 ∧ multiTCount code.1.2.1.val=0 := by
  refine ⟨(quantumWord S c J hQ).length,quantum_word_bound S c J hQ,
    quantumCode S c J hQ,noBadQ_code_exact S c J hQ,noBadQ_code_uniform_formation S c J hQ,?_⟩
  have hb := noBadQ_code_bill S c J hQ
  exact ⟨hb.1,hb.2.1,hb.2.2.2.1,hb.2.2.2.2⟩

#print axioms quantumGateBound_card
#print axioms quantum_word_X
#print axioms quantum_word_Z
#print axioms noBadQ_code_exact
#print axioms noBadQ_code_uniform_formation
#print axioms noBadQ_code_bill
#print axioms noBadQ_native_recovery
end SixBirdsBH.Recovery.InputKernel
