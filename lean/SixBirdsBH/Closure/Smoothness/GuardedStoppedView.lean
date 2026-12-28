import SixBirdsBH.Closure.Smoothness.GuardedGuide
import SixBirdsBH.Closure.Smoothness.ExecutedSector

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

/-- At a stopped mark F includes both references in their original order.
The unobserved chart J includes unused positions and private outcomes. -/
def strip (F : Type) [DecidableEq F] (z : Z) (j : J) :
    CMatrix F ((F × Z) × J) := fun i y => if ((i,z),j) = y then 1 else 0

def rawTape (F Z J : Type) [Fintype F] [DecidableEq F] [Fintype Z]
    [DecidableEq Z] [Fintype J] [DecidableEq J] :
    Instrument ((F × Z) × J) F Z J where
  op := strip F
  complete := by
    ext ⟨⟨i,z⟩,j⟩ ⟨⟨i',z'⟩,j'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, strip]
    simp [ite_and,mul_ite,Matrix.one_apply,apply_ite,eq_comm]
    split_ifs <;> simp_all

theorem raw_blocks (X : CMatrix ((F × Z) × J) ((F × Z) × J)) (z : Z) (i j : F) :
    deliver (rawTape F Z J) X z i j = partialTraceSpec X (i,z) (j,z) := by
  simp only [deliver, Instrument.branch, krausMap, rawTape, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, strip, partialTraceSpec]
  simp [ite_mul, mul_ite, apply_ite]

def localRead (F J : Type) [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
    (label : Z → C) : Instrument ((F × Z) × J) F C (Z × J) :=
  Executed.group label (rawTape F Z J)

theorem stopped (label : Z → C) (X : CMatrix ((F × Z) × J) ((F × Z) × J)) :
    deliver (localRead F J label) X = localView label (partialTraceSpec X) := by
  rw [localRead, Executed.grouping]
  funext c i j
  simp only [Executed.merge, Matrix.sum_apply, localView]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : label z = c <;> simp [h,raw_blocks]

theorem ends (p : Accuracy) (label : Z → C) (ρ : Density ((F × Z) × J)) :
    Executed.Program p ρ (localRead F J label)
      (localView label (partialTraceSpec ρ.matrix)) 0 0 := by
  rw [← stopped]
  exact Executed.Program.read _ _

end Mail

#print axioms Mail.rawTape
#print axioms Mail.raw_blocks
#print axioms Mail.stopped
#print axioms Mail.ends
end SixBirdsBH.Closure.Smoothness.ProtectedReader
