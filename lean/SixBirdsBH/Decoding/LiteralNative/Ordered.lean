import SixBirdsBH.Decoding.ControlledPauli.Swap
import SixBirdsBH.Decoding.PartialCut.PhaseKickback
import SixBirdsBH.Decoding.NativeClassicalOutput.Code
import SixBirdsBH.Decoding.NativeOutput.Run

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli SixBirdsBH.Decoding.PartialCut
variable {W : Type} [Fintype W] [DecidableEq W]

def orderedCP (p : Pauli W) (qs : List W) := controlledWordOn p qs

def controlCost (p : Pauli W) (qs : List W) : ℕ :=
  (if p.phaseIndex=0 then 0 else 1)+
    (qs.map (fun q=>(if p.z q then 3 else 0)+(if p.x q then 1 else 0))).sum

theorem orderedCP_length (p : Pauli W) (qs : List W) :
    (orderedCP p qs).length=controlCost p qs := by
  have hh : (qs.flatMap (localControlWord p)).length=
      (qs.map (fun q=>(if p.z q then 3 else 0)+(if p.x q then 1 else 0))).sum := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [List.flatMap_cons,List.length_append,localControlWord_length,
        List.map_cons,List.sum_cons,ih]
  simp only [orderedCP,controlledWordOn,List.length_append,phaseControlWord_length,hh,controlCost]

theorem orderedCP_matrix (p : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    relocate controlChart (cliffordCircuitMatrix (orderedCP p qs))=controlledMatrix p.matrix := by
  unfold orderedCP controlledWordOn
  rw [cliffordCircuit_append,relocate_mul,rowsWord_matrix p qs hn,phaseControlWord_matrix,
    ←controlledMatrix_mul,hall]
  apply congrArg controlledMatrix
  simp [partialPauli,Pauli.matrix,Matrix.mul_smul]

def orderedKickback (p : Pauli W) (qs : List W) :=
  [.single .h controlWire]++orderedCP p qs++[.single .h controlWire]

def orderedSwap (p q : Pauli W) (qs : List W) :=
  orderedCP p qs++[.single .h controlWire]++orderedCP q qs++
    [.single .h controlWire]++orderedCP p qs

theorem orderedKickback_length (p : Pauli W) (qs : List W) :
    (orderedKickback p qs).length=controlCost p qs+2 := by
  simp only [orderedKickback,List.length_append,List.length_singleton,orderedCP_length]
  omega

theorem orderedSwap_length (p q : Pauli W) (qs : List W) :
    (orderedSwap p q qs).length=2*controlCost p qs+controlCost q qs+2 := by
  simp only [orderedSwap,List.length_append,List.length_singleton,orderedCP_length]
  omega

theorem orderedKickback_matrix (p : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    relocate controlChart (cliffordCircuitMatrix (orderedKickback p qs))=kickbackMatrix p.matrix := by
  simp only [orderedKickback,cliffordCircuit_append,relocate_mul,orderedCP_matrix p qs hn hall,
    cliffordCircuitMatrix,Matrix.one_mul,single_control_matrix,kickbackMatrix,controlH,controlOp,
    Matrix.mul_assoc]

theorem orderedSwap_matrix (p q : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    relocate controlChart (cliffordCircuitMatrix (orderedSwap p q qs))=swapMatrix p.matrix q.matrix := by
  simp only [orderedSwap,cliffordCircuit_append,relocate_mul,orderedCP_matrix p qs hn hall,
    orderedCP_matrix q qs hn hall,cliffordCircuitMatrix,Matrix.one_mul,single_control_matrix,
    swapMatrix,controlH,controlOp,Matrix.mul_assoc]

theorem orderedSwap_same_operator (p q : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    cliffordCircuitMatrix (orderedSwap p q qs)=cliffordCircuitMatrix (encodedSwapWord p q) := by
  apply relocate_injective controlChart
  rw [orderedSwap_matrix p q qs hn hall,encodedSwapWord_matrix]

theorem orderedKickback_same_operator (p : Pauli W) (qs : List W)
    (hn:qs.Nodup) (hall:qs.toFinset=Finset.univ) :
    cliffordCircuitMatrix (orderedKickback p qs)=cliffordCircuitMatrix (phaseKickbackWord p) := by
  apply relocate_injective controlChart
  rw [orderedKickback_matrix p qs hn hall,phaseKickbackWord_matrix]

theorem orderedSwap_code_bill (p q : Pauli W) (qs : List W) :
    (NativeOutput.nativeOutputCode (orderedSwap p q qs)).1.1.val=1 ∧
    multiGateCount (NativeOutput.nativeOutputCode (orderedSwap p q qs)).1.2.1.val=
      2*controlCost p qs+controlCost q qs+2 ∧
    multiGateDepth (NativeOutput.nativeOutputCode (orderedSwap p q qs)).1.2.1.val=
      2*controlCost p qs+controlCost q qs+2 ∧
    multiMeasurementRounds (NativeOutput.nativeOutputCode (orderedSwap p q qs)).1.2.1.val=0 ∧
    multiTCount (NativeOutput.nativeOutputCode (orderedSwap p q qs)).1.2.1.val=0 := by
  simpa only [Fintype.card_unit,orderedSwap_length] using
    NativeOutput.native_code_bill (orderedSwap p q qs)

theorem orderedKickback_code_bill (p : Pauli W) (qs : List W) :
    (NativeClassicalOutput.nativeClassicalCode (orderedKickback p qs)).1.val=1 ∧
    multiGateCount (NativeClassicalOutput.nativeClassicalCode (orderedKickback p qs)).2.1.val=
      controlCost p qs+2 ∧
    multiGateDepth (NativeClassicalOutput.nativeClassicalCode (orderedKickback p qs)).2.1.val=
      controlCost p qs+2 ∧
    multiMeasurementRounds (NativeClassicalOutput.nativeClassicalCode (orderedKickback p qs)).2.1.val=1 ∧
    multiDepth (NativeClassicalOutput.nativeClassicalCode (orderedKickback p qs)).2.1.val=
      controlCost p qs+3 ∧
    multiTCount (NativeClassicalOutput.nativeClassicalCode (orderedKickback p qs)).2.1.val=0 := by
  simpa only [Fintype.card_unit,orderedKickback_length,if_pos (show Nonempty Unit from inferInstance),
    Nat.add_assoc] using NativeClassicalOutput.native_classical_bill (orderedKickback p qs)

#print axioms orderedCP_length
#print axioms orderedCP_matrix
#print axioms orderedKickback_length
#print axioms orderedSwap_length
#print axioms orderedSwap_matrix
#print axioms orderedKickback_same_operator
#print axioms orderedSwap_code_bill
#print axioms orderedKickback_code_bill
end SixBirdsBH.Decoding.LiteralNative
