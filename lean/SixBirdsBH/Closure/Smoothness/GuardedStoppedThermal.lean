import SixBirdsBH.Closure.Smoothness.GuardedStoppedScreen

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

variable [Fintype Z] [DecidableEq Z] [DecidableEq C]

def combine (μ : FiniteLaw J) (blocks : J → CQ Z F) : CQ Z F :=
  fun z => ∑ j, (μ.mass j:ℂ) • blocks j z

theorem weighted (label : Z → C) (μ : FiniteLaw J) (blocks : J → CQ Z F) :
    Executed.merge label (combine μ blocks) =
      combine μ (fun j => Executed.merge label (blocks j)) := by
  funext c
  simp only [Executed.merge,combine,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : label z = c <;> simp [h]

open HeldDiary
variable (c : Legal) {E : Fin (need c) → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  {D : Cells E → Type} [∀ j, Fintype (D j)]
  (A : ∀ j, Instrument (Inlet 1 R) (Inlet 1 R) (Tape c.2.val) (D j)) (X : Density (Inlet 1 R))

/-- The diagonal blocks on the stopped raw pointer tape. The clean part
uses the actual all-ready labels, not an injection into convenient unused
bits. On each other input every output of its actual instrument is kept. -/
def sectorsAt (p : Accuracy) : CQ (Tape c.2.val) (Inlet 1 R) := by
  classical
  exact combine (supply E p) (fun j =>
    if j = (fun _ => none) then diagonalAt (cleanEntries (readyRecord c)
      (deliver (nativeLaw (localOp 1) c R) X.matrix)) else deliver (A j) X.matrix)

theorem read_all (p : Accuracy) :
    Executed.merge (capWord c).label (sectorsAt c A X p) =
      loaded (localOp 1) c (fun j => Executed.group (capWord c).label (A j)) X p := by
  classical
  rw [sectorsAt,weighted]
  funext o
  simp only [loaded,Console.sectors,combine]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = (fun _ => none)
  · simp only [hj,ite_true,view_ready]
  · simp only [if_neg hj,Executed.grouping]

theorem stopped_screen (t n : ℕ) (p : Accuracy) :
    Executed.merge (capWord c).label (screen t n (sectorsAt c A X p)) =
    screen t n (loaded (localOp 1) c
      (fun j => Executed.group (capWord c).label (A j)) X p) := by
  rw [← screen_sum,read_all]

end Mail

#print axioms Mail.weighted
#print axioms Mail.read_all
#print axioms Mail.stopped_screen
end SixBirdsBH.Closure.Smoothness.ProtectedReader
