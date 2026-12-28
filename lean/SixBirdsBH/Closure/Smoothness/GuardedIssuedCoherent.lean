import SixBirdsBH.Closure.Smoothness.GuardedIssuedTape
import SixBirdsBH.Closure.Smoothness.GuardedGuide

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

/-- The two arguments are independent tape addresses of the density
    matrix. Only the private label is traced at a step. No measurement
    is performed on either address as part of this recursion. -/
def bothSides (i : Letter f a) (z z' : Pointer i) (X : Full R f a) : Full R f a :=
  ∑ k, ((1 : CMatrix R R) ⊗ₖ issuedRow i z k) * X *
       ((1 : CMatrix R R) ⊗ₖ issuedRow i z' k)ᴴ

def pairedFold : (w : List (Letter f a)) → Tape w → Tape w → Full R f a → Full R f a
  | [],_,_,X => X
  | i::w,z,z',X => pairedFold w z.2 z'.2 (bothSides i z.1 z'.1 X)

theorem at_pair (w : List (Letter f a)) (z : Tape w) (X : Full R f a) :
    pairedFold w z z X = follow w z X := by
  induction w generalizing X with
  | nil => rfl
  | cons i w ih =>
    rw [pairedFold,follow,ih]
    rfl

open HeldDiary
variable (c : Legal) (X : Density (Inlet 1 R))

def crossedTape (z z' : Tape c.2.val) : CMatrix (Inlet 1 R) (Inlet 1 R) :=
  relocate (chart 1 R).symm
    (((Instrument.ofChannel (discard (P:=PortIndex 1) c.1.val)).withReference
       (Qubit × R)).branch ()
      (pairedFold c.2.val z z' (((Instrument.ofChannel (TemporalSource.prepare
        (P:=PortIndex 1) c.1.val)).withReference (Qubit × R)).branch ()
          (relocate (chart 1 R) X.matrix))))

/-- Keep the two distinct tape indices through the actual owner chart,
    the inaccessible partial trace and the port isometry. -/
def liveTape (t n : ℕ) :
    CMatrix (Image 1 t R n × Tape c.2.val) (Image 1 t R n × Tape c.2.val) :=
  fun i j => screen t n (fun _ : Unit => crossedTape c X i.2 j.2) () i.1 j.1

theorem tape_diagonal (t n : ℕ) :
    diagonalAt (liveTape c X t n) = screen t n (emitted c X) := by
  funext z i j
  simp only [diagonalAt, liveTape, crossedTape,at_pair]
  rfl

theorem projecting (t n : ℕ) :
    localView (capWord c).label (liveTape c X t n) =
    Executed.merge (capWord c).label (screen t n (emitted c X)) := by
  rw [view_sum,tape_diagonal]

theorem arriving (t n : ℕ) {h : ℕ} (hp : (capWord c).q ≤ h)
    (old : Option (Fin (capWord c).q)) :
    let B := duplicate (Image 1 t R n) (transmit c hp old)
    receiving (project c hp old) (B * liveTape c X t n * Bᴴ) =
    Executed.merge (capWord c).label (screen t n (emitted c X)) :=
  (delivered c hp old _).trans (projecting c X t n)

end Mail

#print axioms Mail.at_pair
#print axioms Mail.tape_diagonal
#print axioms Mail.projecting
#print axioms Mail.arriving
end SixBirdsBH.Closure.Smoothness.ProtectedReader
