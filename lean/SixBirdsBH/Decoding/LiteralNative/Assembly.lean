import SixBirdsBH.Decoding.LiteralNative.Total
import SixBirdsBH.Decoding.LiteralNative.EF
import SixBirdsBH.Decoding.LiteralNative.Terminal

noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.NativeOutput
open SixBirdsBH.Decoding.NativeClassicalOutput
variable {F Z : Type} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires (Fin 1) F Z≃Fin n}

/-- One explicit signed corrected-Z word: every original diary/formation row,
full formation-purified cq return, and the EXACT bill of that same code. -/
theorem literal_classical_source_and_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z)) (sZ : BinaryLabel (ClassicalWires (Fin 1) F Z))
    (hsZ:sZ∈blankLabels)
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    let Q:=suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) true 0 sZ
    let word:=suppliedClassicalWord S c J sZ qs
    (∀diary formation,codeReadout (nativeClassicalCode word) (classicalAccessDensity S c J diary formation)=FiniteLaw.point diary) ∧
    (∀diary,(actualNativeClassicalRecord word (jointAccess (accessSet (order:=order) c J)
      (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val))).reindex
        (Equiv.prodCongr (Equiv.refl (Basis F)) (flagWordEquiv (Fin 1)))=
      ((S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val).reindex
        (Equiv.prodComm _ _)).marginalRight.tensor (basisState (flagWord diary))) ∧
    (nativeClassicalCode word).1.val=1 ∧
    multiGateCount (nativeClassicalCode word).2.1.val=controlCost Q qs+2 ∧
    multiGateDepth (nativeClassicalCode word).2.1.val=controlCost Q qs+2 ∧
    multiMeasurementRounds (nativeClassicalCode word).2.1.val=1 ∧
    multiDepth (nativeClassicalCode word).2.1.val=controlCost Q qs+3 ∧
    multiTCount (nativeClassicalCode word).2.1.val=0 := by
  dsimp only
  refine ⟨supplied_classical_return S c J sZ hsZ hpZ qs hn hall,
    original_classical_purified_record_flag S c J sZ hsZ hpZ qs hn hall,?_⟩
  exact kickbackOnOne_exact_bill _ qs

/-- The supplied signed corrected X/Z pair compiles to ONE literal word/code
before all source inputs, with full coherent EF return, SAME all-f Bell return
and the exact paid serial bill. No output/source criterion is an input. -/
theorem literal_coherent_source_and_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires (Fin 1) F Z))
    (sX sZ : BinaryLabel (ClassicalWires (Fin 1) F Z)) (hsX:sX∈blankLabels) (hsZ:sZ∈blankLabels)
    (hpX:(suppliedPhysical (S.compiled c.val) false 0 sX).binary∈supportedOn (accessSet (order:=order) c J))
    (hpZ:(suppliedPhysical (S.compiled c.val) true 0 sZ).binary∈supportedOn (accessSet (order:=order) c J))
    (qs : List (Selected (accessSet (order:=order) c J))) (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    let P:=suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) false 0 sX
    let Q:=suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) true 0 sZ
    let word:=suppliedQuantumWord S c J sX sZ qs
    QuantumExactSuccess (referenceAccess (coherentScheduleState S c J)) (nativeOutputCode word) ∧
    (∀f : F→Bool,QuantumExactSuccess (conditionedReferenceAccess S c J f) (nativeOutputCode word)) ∧
    ((coherentNativeOutput S c J sX sZ qs).reindex efBellChart=
      (originalCoherentEF S c).tensor (bellDensity (Basis (Fin 1)))) ∧
    (nativeOutputCode word).1.1.val=1 ∧
    multiGateCount (nativeOutputCode word).1.2.1.val=2*controlCost P qs+controlCost Q qs+2 ∧
    multiGateDepth (nativeOutputCode word).1.2.1.val=2*controlCost P qs+controlCost Q qs+2 ∧
    multiMeasurementRounds (nativeOutputCode word).1.2.1.val=0 ∧
    multiTCount (nativeOutputCode word).1.2.1.val=0 ∧
    multiDepth (nativeOutputCode word).1.2.1.val=2*controlCost P qs+controlCost Q qs+2 := by
  dsimp only
  refine ⟨supplied_quantum_exact S c J sX sZ hsX hsZ hpX hpZ qs hn hall,
    supplied_quantum_uniform_formation S c J sX sZ hsX hsZ hpX hpZ qs hn hall,
    coherent_native_EF_return S c J sX sZ hsX hsZ hpX hpZ qs hn hall,?_⟩
  rcases swapOnOne_exact_bill
    (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) false 0 sX)
    (suppliedAccess (S.compiled c.val) (accessSet (order:=order) c J) true 0 sZ) qs with
      ⟨ha,hg,hd,hm,ht⟩
  exact ⟨ha,hg,hd,hm,ht,swapOnOne_exact_total _ _ qs⟩

#print axioms literal_classical_source_and_bill
#print axioms literal_coherent_source_and_bill
end SixBirdsBH.Decoding.LiteralNative
