import SixBirdsBH.Decoding.LiteralNative.Return

noncomputable section
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.MultiAncilla SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeClassicalOutput
variable {W : Type} [Fintype W] [DecidableEq W]

theorem swapOnOne_length (p q : Pauli W) (qs : List W) :
    (swapOnOne p q qs).length=2*controlCost p qs+controlCost q qs+2 := by
  simp only [swapOnOne,liftPairWord_length,orderedSwap_length]

theorem kickbackOnOne_length (p : Pauli W) (qs : List W) :
    (kickbackOnOne p qs).length=controlCost p qs+2 := by
  simp only [kickbackOnOne,liftPairWord_length,orderedKickback_length]

theorem swapOnOne_exact_bill (p q : Pauli W) (qs : List W) :
    (nativeOutputCode (swapOnOne p q qs)).1.1.val=1 ∧
    multiGateCount (nativeOutputCode (swapOnOne p q qs)).1.2.1.val=2*controlCost p qs+controlCost q qs+2 ∧
    multiGateDepth (nativeOutputCode (swapOnOne p q qs)).1.2.1.val=2*controlCost p qs+controlCost q qs+2 ∧
    multiMeasurementRounds (nativeOutputCode (swapOnOne p q qs)).1.2.1.val=0 ∧
    multiTCount (nativeOutputCode (swapOnOne p q qs)).1.2.1.val=0 := by
  simpa only [Fintype.card_fin,swapOnOne_length] using native_code_bill (swapOnOne p q qs)

theorem kickbackOnOne_exact_bill (p : Pauli W) (qs : List W) :
    (nativeClassicalCode (kickbackOnOne p qs)).1.val=1 ∧
    multiGateCount (nativeClassicalCode (kickbackOnOne p qs)).2.1.val=controlCost p qs+2 ∧
    multiGateDepth (nativeClassicalCode (kickbackOnOne p qs)).2.1.val=controlCost p qs+2 ∧
    multiMeasurementRounds (nativeClassicalCode (kickbackOnOne p qs)).2.1.val=1 ∧
    multiDepth (nativeClassicalCode (kickbackOnOne p qs)).2.1.val=controlCost p qs+3 ∧
    multiTCount (nativeClassicalCode (kickbackOnOne p qs)).2.1.val=0 := by
  simpa only [Fintype.card_fin,kickbackOnOne_length,if_pos (show Nonempty (Fin 1) from inferInstance),Nat.add_assoc]
    using native_classical_bill (kickbackOnOne p qs)

theorem one_classical_code_is_positive (word : List (CliffordGate (W⊕Fin 1))) :
    nativeClassicalCode word=nativeClassicalPositiveCode word (0 : Fin 1) := by
  have hpos:Nonempty (Fin 1):=inferInstance
  have h0:Classical.choice hpos=(0 : Fin 1):=Subsingleton.elim _ _
  unfold nativeClassicalCode
  rw [dif_pos hpos,h0]

theorem one_classical_code_full_program (word : List (CliffordGate (W⊕Fin 1))) :
    HEq (nativeClassicalCode word).2.1.val
      (nativeProgram word++[allZInstruction (freshWitness (W:=W) (0 : Fin 1))]) := by
  rw [one_classical_code_is_positive]
  exact heq_of_eq (positive_code_last_Z word (0 : Fin 1))

theorem one_classical_code_discards_all (word : List (CliffordGate (W⊕Fin 1))) :
    (nativeClassicalCode word).2.2.1=∅ := by
  have hpos:Nonempty (Fin 1):=inferInstance
  unfold nativeClassicalCode
  rw [dif_pos hpos]
  rfl

#print axioms one_classical_code_is_positive
#print axioms one_classical_code_full_program
#print axioms one_classical_code_discards_all
#print axioms swapOnOne_length
#print axioms kickbackOnOne_length
#print axioms swapOnOne_exact_bill
#print axioms kickbackOnOne_exact_bill
end SixBirdsBH.Decoding.LiteralNative
