import SixBirdsBH.Decoding.ControlledPauli.Local
import SixBirdsBH.Evaporation.GateTransport

/-! P58 literal native words. All ancilla/control wires are explicit and paid.
This leaf defines the universal finite word and proves its actual resource bill;
the operator semantics is proved separately, not supplied as a field. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.ControlledPauli
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
variable {W : Type*} [Fintype W] [DecidableEq W]

abbrev ControlWires (W : Type*) := W ⊕ Unit

def controlWire : ControlWires W := .inr ()
def radiationWire (q : W) : ControlWires W := .inl q

def pairEmbedding (q : W) : Bool ↪ ControlWires W where
  toFun b := if b then radiationWire q else controlWire
  inj' := by intro a b h; cases a <;> cases b <;> simp_all [radiationWire,controlWire]

def localControlWord (p : Pauli W) (q : W) : List (CliffordGate (ControlWires W)) :=
  (smallControlWord (p.x q) (p.z q)).map (CliffordGate.map (pairEmbedding q))

def phaseControlWord (r : Fin 4) : List (CliffordGate (ControlWires W)) :=
  if r=0 then [] else if r=1 then [.single .s controlWire]
  else if r=2 then [.single .z controlWire] else [.single .sdg controlWire]

def controlledWordOn (p : Pauli W) (qs : List W) : List (CliffordGate (ControlWires W)) :=
  phaseControlWord p.phaseIndex ++ qs.flatMap (localControlWord p)

def controlledWord (p : Pauli W) : List (CliffordGate (ControlWires W)) :=
  controlledWordOn p Finset.univ.toList

def placedControlledWord (p : Pauli W) : List (PlacedGate (ControlWires W)) :=
  (controlledWord p).map ofCliffordGate

def controlledProgram (p : Pauli W) : List (MultiInstruction (ControlWires W)) :=
  gateInstructions (placedControlledWord p)

theorem phaseControlWord_length (r : Fin 4) :
    (phaseControlWord (W:=W) r).length=if r=0 then 0 else 1 := by
  unfold phaseControlWord
  split_ifs <;> rfl

theorem localControlWord_length (p : Pauli W) (q : W) :
    (localControlWord p q).length=(if p.z q then 3 else 0)+(if p.x q then 1 else 0) := by
  simp only [localControlWord,List.length_map,smallControlWord_length]

theorem localControlWord_bound (p : Pauli W) (q : W) :
    (localControlWord p q).length≤4 := by
  simpa only [localControlWord,List.length_map] using smallControlWord_bound (p.x q) (p.z q)

theorem controlledWordOn_bound (p : Pauli W) (qs : List W) :
    (controlledWordOn p qs).length≤4*qs.length+1 := by
  have hh : (qs.flatMap (localControlWord p)).length≤4*qs.length := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have hq := localControlWord_bound p q
      omega
  have hp : (phaseControlWord (W:=W) p.phaseIndex).length≤1 := by
    rw [phaseControlWord_length]; split <;> omega
  simp only [controlledWordOn,List.length_append]
  omega

theorem controlledWord_bound (p : Pauli W) :
    (controlledWord p).length≤4*Fintype.card W+1 := by
  simpa [controlledWord] using controlledWordOn_bound p Finset.univ.toList

theorem placedControlledWord_matrix (p : Pauli W) :
    placedWordMatrix (placedControlledWord p)=cliffordCircuitMatrix (controlledWord p) :=
  ofCliffordWord_matrix _

theorem controlledProgram_resources (p : Pauli W) :
    multiGateCount (controlledProgram p)=(controlledWord p).length ∧
    multiGateDepth (controlledProgram p)=(controlledWord p).length ∧
    multiMeasurementRounds (controlledProgram p)=0 ∧
    multiTCount (controlledProgram p)=0 := by
  have ht : ((controlledWord p).map (fun g => (ofCliffordGate g).tCost)).sum=0 := by
    simp only [ofCliffordGate_no_T,List.map_const',List.sum_replicate,smul_zero]
  simp only [controlledProgram,gateInstructions_gateCount,gateInstructions_gateDepth,
    gateInstructions_measurementRounds,gateInstructions_TCount,placedControlledWord,
    List.length_map,List.map_map,Function.comp_def]
  simpa only [true_and] using ht

#print axioms controlledWord_bound
#print axioms placedControlledWord_matrix
#print axioms controlledProgram_resources
end SixBirdsBH.Decoding.ControlledPauli
