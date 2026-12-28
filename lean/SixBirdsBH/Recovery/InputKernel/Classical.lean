import SixBirdsBH.Recovery.InputKernel.Source
import SixBirdsBH.Decoding.PartialCutClassicalCompiler

/-! UNCHECKED until focused receipt. NoBadC directly returns ONE actual native
full-diary readout for ALL original diary and unknown formation values. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.ClassicalNativeWord
open SixBirdsBH.Decoding.PartialCutCoherentCompiler
open SixBirdsBH.Decoding.PartialCutClassicalCompiler
open SixBirdsBH.Decoding.NativeClassicalOutput
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

def classicalRecoveryWord (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :=
  classicalWord (classicalAxis (S.compiled c.val) (accessSet (order:=order) c J) hC)

def classicalRecoveryCode (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :=
  nativeClassicalCode (classicalRecoveryWord S c J hC)

def classicalRecoveryBound (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :=
  Fintype.card D*(4*Fintype.card (Selected (accessSet (order:=order) c J))+3)

theorem classicalRecoveryBound_card (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :
    classicalRecoveryBound (order:=order) c J=Fintype.card D*(4*(accessSet (order:=order) c J).card+3) := by
  simp [classicalRecoveryBound,Selected]

theorem classical_recovery_word_bound (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :
    (classicalRecoveryWord S c J hC).length≤classicalRecoveryBound (order:=order) c J :=
  classicalWord_bound _

theorem classical_recovery_word_intertwines (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) (d : D) :
    cliffordCircuitMatrix (classicalRecoveryWord S c J hC)*
      (globalRadiation (D:=D) (classicalAxis (S.compiled c.val) (accessSet (order:=order) c J) hC d).matrix*
        globalAxis true d)=
      tensorOnSum (1 : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _)
        (CliffordGate.single .z d).matrix*cliffordCircuitMatrix (classicalRecoveryWord S c J hC) := by
  have h := classicalWord_intertwines
    (classicalAxis (S.compiled c.val) (accessSet (order:=order) c J) hC)
    (fun e=>classicalAxis_hermitian _ _ hC e)
    (fun e f=>classicalAxis_commute _ _ hC e f) d
  calc
    _=globalAxis true d*cliffordCircuitMatrix (classicalRecoveryWord S c J hC) := h
    _=_ := by rw [globalAxis_register,registerPauli_single_matrix]; rfl

/-- Original zero preparation pays Zfresh, the actual native word pays the
conjugation, and terminal full Z/free handler returns the WHOLE diary law. -/
theorem noBadC_code_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J))
    (diary : D→Bool) (formation : F→Bool) :
    codeReadout (classicalRecoveryCode S c J hC) (classicalAccessDensity S c J diary formation)=
      FiniteLaw.point diary := by
  apply native_classical_from_prepared_eigen (classicalRecoveryWord S c J hC)
    (classicalAccessDensity S c J diary formation) diary
    (fun d=>globalRadiation (D:=D)
      (classicalAxis (S.compiled c.val) (accessSet (order:=order) c J) hC d).matrix*globalAxis true d)
  · intro d
    exact prepared_kickback_eigen _ _ d _ (noBadC_original_source_eigen S c J hC d diary formation)
  · intro d
    exact classical_recovery_word_intertwines S c J hC d

theorem noBadC_code_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :
    (classicalRecoveryCode S c J hC).1.val=Fintype.card D ∧
    multiGateCount (classicalRecoveryCode S c J hC).2.1.val≤classicalRecoveryBound (order:=order) c J ∧
    multiMeasurementRounds (classicalRecoveryCode S c J hC).2.1.val≤1 ∧
    multiDepth (classicalRecoveryCode S c J hC).2.1.val≤classicalRecoveryBound (order:=order) c J+1 ∧
    multiTCount (classicalRecoveryCode S c J hC).2.1.val=0 :=
  native_classical_code_bound (classicalRecoveryWord S c J hC) _ (classical_recovery_word_bound S c J hC)

/-- The native constructor's actual empty-diary branch has NO readout round. -/
theorem noBadC_empty_diary_no_measurement [IsEmpty D] (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :
    multiMeasurementRounds (classicalRecoveryCode S c J hC).2.1.val=0 := by
  have h := (native_classical_bill (classicalRecoveryWord S c J hC)).2.2.2.1
  have hn : ¬Nonempty D := by rintro ⟨d⟩; exact IsEmpty.false d
  simpa only [classicalRecoveryCode,if_neg hn] using h

theorem noBadC_native_recovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hC:NoBadC (S.compiled c.val) (accessSet (order:=order) c J)) :
    ∃depth≤classicalRecoveryBound (order:=order) c J+1,
    ∃code : MultiCode (Selected (accessSet (order:=order) c J)) (D→Bool) (Fintype.card D) depth,
      (∀diary formation,codeReadout code (classicalAccessDensity S c J diary formation)=FiniteLaw.point diary) ∧
      code.1.val=Fintype.card D ∧
      multiGateCount code.2.1.val≤classicalRecoveryBound (order:=order) c J ∧
      multiMeasurementRounds code.2.1.val≤1 ∧ multiTCount code.2.1.val=0 := by
  refine ⟨(classicalRecoveryWord S c J hC).length+1,
    Nat.add_le_add_right (classical_recovery_word_bound S c J hC) 1,
    classicalRecoveryCode S c J hC,noBadC_code_return S c J hC,?_⟩
  have hb := noBadC_code_bill S c J hC
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.2⟩

#print axioms classicalRecoveryBound_card
#print axioms classical_recovery_word_intertwines
#print axioms noBadC_code_return
#print axioms noBadC_code_bill
#print axioms noBadC_empty_diary_no_measurement
#print axioms noBadC_native_recovery
end SixBirdsBH.Recovery.InputKernel
