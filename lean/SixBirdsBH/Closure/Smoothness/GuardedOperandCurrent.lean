import SixBirdsBH.Closure.Smoothness.GuardedActionMarked

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts


open SixBirdsBH.Access.TerminalField
open Executed

namespace Motor
variable {L : Type} [Fintype L] [DecidableEq L]

/-- Supply the entire placed layer to the local Hermitian current.
    The two factors of a CX are already ordered by its PlacedGate. -/
def turn (i : MultiInstruction L) (z : Device i.Outcome Unit) :=
  (SpectralContact.run (Console.generator i.instrument) 0 (-Real.pi/2)).submatrix
    (place z) (place none)

theorem at_socket (p : Accuracy) (i : MultiInstruction L) (z : Device i.Outcome Unit) :
    turn i z = row i.instrument none z := by
  rw [turn,(Console.local_action i.instrument p).2.1]
  rfl

theorem gates (p : Accuracy) (layer : GateLayer L) :
    turn (.gates layer) (some (PUnit.unit,())) = placedWordMatrix (gateLayerWord layer) := by
  rw [at_socket p]
  rfl

theorem one (p : Accuracy) (g : PlacedGate L) :
    turn (.gates (singletonLayer g)) (some (PUnit.unit,())) = g.matrix := by
  rw [gates p,singletonLayer_word,placedWordMatrix,placedWordMatrix,Matrix.one_mul]

theorem measured (p : Accuracy) (u : PauliRound L) (z : LayerOutcome u.val) :
    turn (.measure u) (some (z,())) = (pauliLayer u.val).op z (fun _ => ()) := by
  rw [at_socket p]
  rfl

/-- This property is about the *same* operand on a perturbed sector
    and on the nominal occupied column. -/
theorem calibrated (p : Accuracy) (i : MultiInstruction L) (δ : ℝ)
    (h : |δ| ≤ CalibratedCommands.radius p (Console.generator i.instrument)
      (Console.local_action i.instrument p).1 (-Real.pi/2)) :
    Issued p (SpectralContact.run (Console.generator i.instrument) 0 (-Real.pi/2+δ))
             (mirror (stack i.instrument)) := by
  have ha := (Console.local_action i.instrument p).1
  have hs := Issued.spin (p:=p) _ ha (-Real.pi/2) (-Real.pi/2+δ) (by
    rw [add_sub_cancel_left]
    exact h)
  rwa [(Console.local_action i.instrument p).2.1] at hs
end Motor

end Mail

#print axioms Mail.Motor.turn
#print axioms Mail.Motor.at_socket
#print axioms Mail.Motor.gates
#print axioms Mail.Motor.one
#print axioms Mail.Motor.measured
#print axioms Mail.Motor.calibrated
end SixBirdsBH.Closure.Smoothness.ProtectedReader
