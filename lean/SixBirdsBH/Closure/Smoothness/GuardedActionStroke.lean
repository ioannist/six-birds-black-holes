import SixBirdsBH.Closure.Smoothness.GuardedIssuedFull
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
open Executed

/-- A linear log of operations, typed only by its initial and nominal
    final densities in the respective *whole* charts. It has no readout,
    terminal label, postselection, error or comparison argument. -/
inductive Stroke (p : Accuracy) {F : Type} [Fintype F] [DecidableEq F] (τ : Density F) :
    {I : Type} → [Fintype I] → [DecidableEq I] → Density I → Type 1 where
  | halt : Stroke p τ τ
  | move {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype L] (ρ : Density I) (E : KrausFamily I J L)
      (tail : Stroke p τ (E.apply ρ)) : Stroke p τ ρ
  | blank {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I)
      (tail : Stroke p τ (ρ.tensor (basisState (0:Qubit)))) : Stroke p τ ρ
  | pulse {R I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype R] [DecidableEq R] (ρ : Density (R × I)) (A : Frame (R × I) J)
      {U V : CMatrix I I} (s : Issued p U V)
      (tail : Stroke p τ (A.push (changed s ρ))) : Stroke p τ (A.push ρ)
  | field {I J L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype L] (ρ : Density I) (E : KrausFamily I J L)
      (σ : Density J) (e : ℝ) (h : Executed.normal (E.apply ρ) σ e)
      (tail : Stroke p τ σ) : Stroke p τ ρ
  | lab {R I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      [Fintype R] [DecidableEq R] (ρ : Density (R × I)) (A : Frame (R × I) J)
      {U V : CMatrix I I} (s : Issued p U V)
      (tail : Stroke p τ (A.push (changed s ρ))) : Stroke p τ (A.push (labState s ρ))

/-- The measured physical map of all preceding rows, including on
    directions outside the nominal image. The charged count, field
    amount and complete input map are all outputs of the fold. -/
structure Pull (p : Accuracy) (ρ : Density I) (Y : CQ C O) where
  hidden : Type
  finite : Fintype hidden
  count : ℕ
  fields : ℝ
  actual : @Instrument I O C hidden _ _ _ _ finite
  program : letI := finite
            Executed.Program p ρ actual Y count fields

end Mail

#print axioms Mail.Stroke
#print axioms Mail.Pull
end SixBirdsBH.Closure.Smoothness.ProtectedReader
