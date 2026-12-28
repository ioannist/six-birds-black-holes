import SixBirdsBH.Closure.Smoothness.GuardedOperandProduct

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

open HeldDiary
open Retimed SixBirdsBH.Closure.Approximate
variable (c : Legal) (X : Density (Inlet 1 R)) {t k : ℕ}


namespace Motor

/-- Input is X itself, with both references. The only other entrance
    is the blank chart of the declared context. The partial trace comes
    after the entire pair of matrix products. -/
def signalAt (t n : ℕ) :
    CMatrix (Image 1 t R n × Tape c.2.val) (Image 1 t R n × Tape c.2.val) :=
  let inlet := ((Instrument.ofChannel (TemporalSource.prepare
      (P:=PortIndex 1) c.1.val)).withReference (Qubit × R)).branch ()
       (relocate (chart 1 R) X.matrix)
  let final := fun z v => ((Instrument.ofChannel (discard (P:=PortIndex 1) c.1.val)).withReference
       (Qubit × R)).branch () (contract c.2.val z v inlet)
  fun i j => screen t n (fun _ : Unit => relocate (chart 1 R).symm (final i.2 j.2)) () i.1 j.1

theorem before_read (p : Accuracy) (t n : ℕ) :
    signalAt c X t n = liveTape c X t n := by
  ext i j
  simp only [signalAt,induction_rows p,liveTape,crossedTape]

theorem at_tape (p : Accuracy) (t n : ℕ) :
    diagonalAt (signalAt c X t n) = screen t n (emitted c X) := by
  rw [before_read c X p,tape_diagonal]

end Motor

end Mail

#print axioms Mail.Motor.signalAt
#print axioms Mail.Motor.before_read
#print axioms Mail.Motor.at_tape
end SixBirdsBH.Closure.Smoothness.ProtectedReader
