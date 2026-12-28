import SixBirdsBH.Limits.RecoveryFailure.Counts
import SixBirdsBH.Decoding.PartialCut.ClassicalFrame
import SixBirdsBH.Recovery.CoherentClassicalOrder

/-! UNCHECKED until focused receipt. Full original recovery implies at least
one actual cleaned diary-Z support witness. No converse is asserted. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.RecoveryTime
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.RecoveryFailure
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def blankCorrection (z : Z→ZMod 2) : BinaryLabel (ClassicalWires D F Z) :=
  packLabels 0 0 z

theorem blank_correction_mem (z : Z→ZMod 2) :
    blankCorrection (D:=D) (F:=F) z∈blankLabels := by
  exact ⟨fun w=>by rcases w with d|f|z <;> rfl,fun d=>rfl,fun f=>rfl⟩

theorem blank_correction_return (v : BinaryLabel (ClassicalWires D F Z))
    (hv:v∈blankLabels) : blankCorrection (blankZLabels v)=v := by
  apply Prod.ext
  · funext w
    rcases w with d|f|z <;> exact (hv.1 _).symm
  · funext w
    rcases w with d|f|z
    · exact (hv.2.1 d).symm
    · exact (hv.2.2 f).symm
    · rfl

def correctedInput (d : D) (z : Z→ZMod 2) : BinaryLabel (ClassicalWires D F Z) :=
  zLabel (.inl d)+blankCorrection z

theorem corrected_input_nonzero (d : D) (z : Z→ZMod 2) :
    correctedInput (F:=F) d z≠0 := by
  intro h
  have he := congrArg (fun v : BinaryLabel (ClassicalWires D F Z)=>v.2 (.inl d)) h
  simpa [correctedInput,blankCorrection,packLabels,zLabel,Pi.single_apply] using he

theorem correction_count : Fintype.card (Z→ZMod 2)=2^Fintype.card Z := by
  rw [Fintype.card_fun,ZMod.card]

variable {N : ℕ} {order : ClassicalWires D F Z≃Fin N}

theorem classical_success_support_witness (S : LegalSchedule order)
    (c : EvaporationClock N) (J : Finset (ClassicalWires D F Z))
    (hs:ClassicalSuccess S c J) (d : D) :
    ∃z : Z→ZMod 2,wordBinary (S.compiled c.val) (correctedInput (F:=F) d z)∈
      supportedOn (accessSet (order:=order) c J) := by
  obtain ⟨v,hv,hsupp⟩ := classical_diaryZ_witness S c J hs d
  refine ⟨blankZLabels v,?_⟩
  rw [←wordBinary_actual,Pauli.binary_multiply,labelPauli_binary,blankPauli_binary v hv] at hsupp
  simpa only [correctedInput,blank_correction_return v hv] using hsupp

/-- Coherent success supplies full classical recovery by actual original
source order, then the same necessary one-diary-Z witness. -/
theorem coherent_success_support_witness (S : LegalSchedule order)
    (c : EvaporationClock N) (J : Finset (ClassicalWires D F Z))
    (hs:CoherentSuccess S c J) (d : D) :
    ∃z : Z→ZMod 2,wordBinary (S.compiled c.val) (correctedInput (F:=F) d z)∈
      supportedOn (accessSet (order:=order) c J) := by
  have hclean := (successful_diary_cleanable S c J hs d).2
  obtain ⟨v,hv,hsupp⟩ := signed_cleaning_witness _ _ _ hclean
  refine ⟨blankZLabels v,?_⟩
  rw [←wordBinary_actual,Pauli.binary_multiply,labelPauli_binary,blankPauli_binary v hv] at hsupp
  simpa only [correctedInput,blank_correction_return v hv] using hsupp

#print axioms blank_correction_mem
#print axioms blank_correction_return
#print axioms corrected_input_nonzero
#print axioms correction_count
#print axioms classical_success_support_witness
#print axioms coherent_success_support_witness
end SixBirdsBH.Limits.RecoveryTime
