import SixBirdsBH.Closure.Smoothness.GuardedIssuedRow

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

abbrev Full (R : Type) (f a : ℕ) := CMatrix (R × Base f a) (R × Base f a)

def produced (i : Letter f a) (z : Pointer i) (X : Full R f a) :=
  krausMap (fun k => (1 : CMatrix R R) ⊗ₖ issuedRow i z k) X

theorem on_label (i : Letter f a) (o : Visible i) (X : Full R f a) :
    produced i (Mail.clean i o) X = ((gateRow i).withReference R).branch o X := by
  simp only [produced,fires]
  rfl

theorem missed (i : Letter f a) (z : Pointer i)
    (h : Mail.clean i ((command i).label z) ≠ z) (X : Full R f a) :
    produced i z X = 0 := by
  simp [produced,krausMap,fun k => unused i z k h]

def follow : (w : List (Letter f a)) → Tape w → Full R f a → Full R f a
  | [],_,X => X
  | i::w,z,X => follow w z.2 (produced i z.1 X)

theorem white (w : List (Letter f a)) (z : Tape w) :
    follow (R:=R) w z 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hh : produced (R:=R) i z.1 0 = 0 := by simp [produced,krausMap]
    rw [follow,hh,ih]

theorem supported (w : List (Letter f a)) (z : Tape w) (X : Full R f a)
    (h : readyTape w ((assemble w).label z) ≠ z) : follow w z X = 0 := by
  induction w generalizing X with
  | nil => exact (h (Subsingleton.elim (α:=PUnit) _ _)).elim
  | cons i w ih =>
    rw [follow]
    by_cases hz : Mail.clean i ((command i).label z.1) = z.1
    · apply ih
      intro hw
      apply h
      change (Mail.clean i ((command i).label z.1),readyTape w ((assemble w).label z.2)) = z
      rw [hz,hw]
      rfl
    · rw [missed i z.1 hz,white]

theorem follow_clean (w : List (Letter f a)) (o : VisibleHistory (report (localOp f)) w)
    (X : Full R f a) :
    follow w (readyTape w o) X =
      branchFold (fun i => (gateRow i).withReference R) w o X := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih =>
    simp only [follow,readyTape,branchFold,on_label]
    exact ih o.2 _

end Mail

#print axioms Mail.on_label
#print axioms Mail.missed
#print axioms Mail.white
#print axioms Mail.supported
#print axioms Mail.follow_clean
end SixBirdsBH.Closure.Smoothness.ProtectedReader
