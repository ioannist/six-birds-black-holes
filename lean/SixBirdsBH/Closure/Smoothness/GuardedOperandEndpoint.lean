import SixBirdsBH.Closure.Smoothness.GuardedOperandInlet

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

/-- This density is evaluated by turning the physical motors on the supplied
    word and chart, then performing the specified projection. Neither a
    benchmark density nor a history of Born outcomes is an argument. -/
def landed (p : Accuracy) (t n : ℕ) (b : Tape c.2.val → J) :
    Density ((Image 1 t R n × J) × Tape c.2.val) :=
  installed b (diagonalAt (signalAt c X t n))
    (by rw [at_tape c X p]; exact cut_psd c X t n)
    (by rw [at_tape c X p]; exact cut_total c X t n)

theorem measured_mark (p : Accuracy) (t n : ℕ) (b : Tape c.2.val → J) (i j y z) :
    (landed c X p t n b).matrix ((i,y),z) ((j,y),z) =
       if y=b z then liveTape c X t n (i,z) (j,z) else 0 := by
  simp only [landed,installed,load_entry,diagonalAt,before_read c X p]

theorem measured_local (p : Accuracy) (t n : ℕ) (i j z) :
    partialTraceSpec (landed c X p t n id).matrix (i,z) (j,z) =
      liveTape c X t n (i,z) (j,z) := by
  simp only [partialTraceSpec,Matrix.of_apply,measured_mark,id_eq]
  simp

end Motor

end Mail

#print axioms Mail.Motor.landed
#print axioms Mail.Motor.measured_mark
#print axioms Mail.Motor.measured_local
end SixBirdsBH.Closure.Smoothness.ProtectedReader
