import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Paths
import SixBirdsBH.Prediction.EntropyConditional.Source
import SixBirdsBH.Architecture.PhysicalRetention

/-! Frozen original quantum candidate.  The source is the conditioned Bell
Ref/diary source with formation=false and both original blanks=0.  No formation
average, extra purifier, target entropy, or substituted input occurs here. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Replica.QuantumAmbiguity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Prediction.EntropyAmbiguity.Source

inductive Variant | A | B | C | D deriving DecidableEq, Fintype

def f0 : OriginalF → Bool := fun _ => false

def source : Density (Basis OriginalP4 × Basis OriginalD) :=
  quantumScheduleInitial (D:=OriginalD) (Z:=OriginalZ4) f0

def qA : LegalSchedule originalOrder4 := originalNetworkSchedule4 localSwap [] []
def qB : LegalSchedule originalOrder4 := originalNetworkSchedule4 [] [] []
def qC : LegalSchedule originalOrder4 := originalNetworkSchedule4 [] localSwap []
def qD : LegalSchedule originalOrder4 := originalNetworkSchedule4 localSwap bellWord []

def rootWord : Variant → List (CliffordGate Bool)
  | .A | .D => localSwap
  | .B | .C => []
def leftWord : Variant → List (CliffordGate Bool)
  | .C => localSwap
  | .D => bellWord
  | .A | .B => []
def schedule (v : Variant) : LegalSchedule originalOrder4 :=
  originalNetworkSchedule4 (rootWord v) (leftWord v) []

/-- Original full physical+Ref source has the earned preparation required by
EntropyConditional.sourceIndex; its physical marginal alone is mixed. -/
theorem source_prepared : HasCliffordPreparation
    (source.reindex (sumBasisEquiv OriginalP4 OriginalD).symm) :=
  EntropyConditional.quantum_initial_prepared f0

/-- The complete Ref register remains present in this exact source return. -/
theorem actual_quantum_frontier (v : Variant) (t : ℕ) :
    frontierDensity4 (rootWord v) (leftWord v) [] t (quantumDFInput4 f0) =
      ((schedule v).state source t).reindex (originalNumericChart4 OriginalD) :=
  original_quantum_frontier4 _ _ _ _ f0

def singlePoint (i : Fin 4) (d : Qubit) : Basis (Fin 4) :=
  fun q => if q=i then d else 0

def bellPoint (d b : Qubit) : Basis (Fin 4) := ![b,b,d,0]

def diaryWire : Variant → Fin 4
  | .A | .D => 2
  | .B => 0
  | .C => 1

/-- These are output amplitudes derived below from the local graph columns,
not a supplied entropy or density-path assumption. -/
def branchKet (v : Variant) (d : Qubit) (p : Basis (Fin 4)) : ℂ :=
  match v with
  | .D => catKet (bellPoint d 0) (bellPoint d 1) p
  | _ => if p=singlePoint (diaryWire v) d then 1 else 0

#print axioms source_prepared
#print axioms actual_quantum_frontier
end SixBirdsBH.Replica.QuantumAmbiguity
