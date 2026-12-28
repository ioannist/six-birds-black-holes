import SixBirdsBH.Closure.Smoothness.GuardedOperandArmed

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
abbrev Waste (w : List (Letter f a)) := ProgramHistory PrivateBit w

/-- Multiply only activated columns. The product is evaluated on
    arbitrary input matrix units before the two legs are paired. -/
def path (R : Type) [Fintype R] [DecidableEq R] :
    (w : List (Letter f a)) → Tape w → Waste w → Full R f a
  | [],_,_ => 1
  | i::w,z,y => path R w z.2 y.2 * ((1 : CMatrix R R) ⊗ₖ arm i z.1 y.1)

def contract (w : List (Letter f a)) (z v : Tape w) (A : Full R f a) : Full R f a :=
  ∑ y : Waste w, path R w z y * A * (path R w v y)ᴴ

theorem cons (p : Accuracy) (i : Letter f a) (w : List (Letter f a))
    (z v : Tape (i::w)) (A : Full R f a) :
    contract (i::w) z v A = contract w z.2 v.2 (bothSides i z.1 v.1 A) := by
  let L := fun (t : Pointer i) (j : PrivateBit i) =>
    (1 : CMatrix R R) ⊗ₖ arm i t j
  change (∑ y : PrivateBit i × Waste w,
    (path R w z.2 y.2 * L z.1 y.1) * A * (path R w v.2 y.2 * L v.1 y.1)ᴴ) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [contract,bothSides,L,resolve p,Matrix.conjTranspose_mul,Matrix.mul_sum,
    Matrix.sum_mul,Matrix.mul_assoc]

theorem induction_rows (p : Accuracy) (w : List (Letter f a)) (z v : Tape w) (A : Full R f a) :
    contract w z v A = pairedFold w z v A := by
  induction w generalizing A with
  | nil =>
    change (∑ _ : PUnit, (1 : Full R f a) * A * (1 : Full R f a)ᴴ) = A
    simp
  | cons i w ih =>
    rw [cons p,pairedFold]
    exact ih _ _ _

end Motor

end Mail

#print axioms Mail.Motor.path
#print axioms Mail.Motor.contract
#print axioms Mail.Motor.cons
#print axioms Mail.Motor.induction_rows
end SixBirdsBH.Closure.Smoothness.ProtectedReader
