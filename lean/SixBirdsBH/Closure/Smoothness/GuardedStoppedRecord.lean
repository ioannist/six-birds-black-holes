import SixBirdsBH.Closure.Smoothness.GuardedStoppedView
import SixBirdsBH.Closure.Smoothness.GuardedStop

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

def rightChart : (((F × Far m n) × Z) × J) ≃ ((F × Z) × (Far m n × J)) where
  toFun x := ((x.1.1.1,x.1.2),x.1.1.2,x.2)
  invFun x := (((x.1.1,x.2.1),x.1.2),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (label : Z → C) (ρ : Density (((F × Far m n) × Z) × J))

def collectedAt : Density (C × F × Far m n) :=
  (localRead (F × Far m n) J label).recorded.apply ρ

theorem reached : record (collectedAt label ρ) =
    localView label (partialTraceSpec ρ.matrix) := by
  rw [← stopped]
  funext c i j
  change ((localRead (F × Far m n) J label).recorded.apply ρ).matrix (c,i) (c,j) = _
  rw [Instrument.recorded_entry, if_pos rfl]
  rfl

theorem now : ProtectedReader.native (collectedAt label ρ) =
    deliver (localRead F (Far m n × J) label) (ρ.reindex rightChart).matrix := by
  rw [stopped]
  unfold ProtectedReader.native
  rw [reached]
  funext c i j
  simp only [localView,partialTraceSpec,Matrix.of_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : label z = c
  · simp only [hz,ite_true]
    rfl
  · simp [hz]

theorem real_endpoint (p : Accuracy) :
    Executed.Program p (ρ.reindex rightChart)
      (localRead F (Far m n × J) label)
      (ProtectedReader.native (collectedAt label ρ)) 0 0 := by
  rw [now]
  exact Executed.Program.read _ _

end Mail

#print axioms Mail.reached
#print axioms Mail.now
#print axioms Mail.real_endpoint
end SixBirdsBH.Closure.Smoothness.ProtectedReader
