import SixBirdsBH.Closure.Smoothness.GuardedStoppedLaw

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

def diagonalAt (X : CMatrix (F × Z) (F × Z)) : CQ Z F :=
  fun z i j => X (i,z) (j,z)

theorem view_sum (label : Z → C) (X : CMatrix (F × Z) (F × Z)) :
    localView label X = Executed.merge label (diagonalAt X) := by
  funext c i j
  simp only [localView,Executed.merge,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : label z = c <;> simp [h] <;> rfl

theorem cut_sum (label : Z → C) (t : ℕ) (X : CQ Z (Inlet f R)) :
    takeCut t (Executed.merge label X) = Executed.merge label (takeCut t X) := by
  funext c i j
  simp only [takeCut,Executed.merge,partialTraceRight,relocate,Matrix.submatrix_apply,
    Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : label z = c <;> simp [h] <;> rfl

theorem screen_sum (label : Z → C) (t n : ℕ) (X : CQ Z (Inlet f R)) :
    screen t n (Executed.merge label X) = Executed.merge label (screen t n X) := by
  rw [screen,cut_sum]
  funext c
  simp only [screen,printed,Executed.merge,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : label z = c <;> simp [h] <;> rfl

theorem view_ready (c : Legal) (Y : CQ (Letterbox c) F) :
    Executed.merge (capWord c).label (diagonalAt (cleanEntries (readyRecord c) Y)) = Y := by
  rw [← view_sum,ready]

end Mail

#print axioms Mail.view_sum
#print axioms Mail.cut_sum
#print axioms Mail.screen_sum
#print axioms Mail.view_ready
end SixBirdsBH.Closure.Smoothness.ProtectedReader
