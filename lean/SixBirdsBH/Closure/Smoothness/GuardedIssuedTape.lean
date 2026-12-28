import SixBirdsBH.Closure.Smoothness.GuardedIssuedFold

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

open HeldDiary
variable (c : Legal) (X : Density (Inlet 1 R))

/-- The diagonal actually emitted by the clean padded apparatus.
The tape still has all its unused addresses at this point. -/
def emitted : CQ (Tape c.2.val) (Inlet 1 R) :=
  fun z => relocate (chart 1 R).symm
    (((Instrument.ofChannel (discard (P:=PortIndex 1) c.1.val)).withReference
       (Qubit × R)).branch ()
      (follow c.2.val z (((Instrument.ofChannel (TemporalSource.prepare
        (P:=PortIndex 1) c.1.val)).withReference (Qubit × R)).branch ()
          (relocate (chart 1 R) X.matrix))))

theorem at_record (o : Letterbox c) :
    emitted c X (readyRecord c o) = deliver (nativeLaw (localOp 1) c R) X.matrix o := by
  rcases o with ⟨⟨⟨⟩,h⟩,⟨⟩⟩
  unfold emitted readyRecord
  rw [follow_clean]
  exact (congrArg (relocate (chart 1 R).symm)
    (Console.terminal (localOp 1) c h X.matrix)).symm.trans (relocate_symm _ _)

theorem elsewhere (z : Tape c.2.val)
    (h : readyRecord c ((capWord c).label z) ≠ z) : emitted c X z = 0 := by
  have he : readyTape c.2.val ((assemble c.2.val).label z) ≠ z := h
  unfold emitted
  rw [supported _ _ _ he]
  simp [Instrument.branch,krausMap,relocate]

theorem from_rows :
    Executed.merge (capWord c).label (emitted c X) =
    deliver (nativeLaw (localOp 1) c R) X.matrix := by
  funext o
  rw [Executed.merge,Finset.sum_eq_single (readyRecord c o)]
  · rw [if_pos (clean_record _ _),at_record]
  · intro z _ hz
    split
    next h => exact elsewhere c X z (by rw [h]; exact Ne.symm hz)
    next => rfl
  · simp

theorem marked (t n : ℕ) :
    Executed.merge (capWord c).label (screen t n (emitted c X)) =
      ProtectedReader.original (localOp 1) c X t n := by
  rw [← screen_sum,from_rows]
  rfl

end Mail

#print axioms Mail.at_record
#print axioms Mail.elsewhere
#print axioms Mail.from_rows
#print axioms Mail.marked
end SixBirdsBH.Closure.Smoothness.ProtectedReader
