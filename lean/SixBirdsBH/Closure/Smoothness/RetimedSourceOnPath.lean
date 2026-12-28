import SixBirdsBH.Closure.Smoothness.RetimedReachedPrice
import SixBirdsBH.Closure.Smoothness.RetimedPhysicalHistory

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact
open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
open Classical
attribute [local instance] readSet readEq spentSet spentEq
open Contexts SixBirdsBH.Access.TerminalField
open HeldDiary SixBirdsBH.Closure.Approximate Mail
namespace Spine
open SixBirdsBH.Singularity.MatchedSource Scale
attribute [local instance] Sheet.finite Sheet.dec
variable {P S : Type} {X : Density (Inlet 1 R)}
attribute [local instance] Space.finite Space.dec
variable {n m k t N : ℕ}
variable {Y Λ G : Type} [AddCommGroup G] [Module ℝ G] {L : Filter Λ}

/-- The regulator chooses a single run for each legal setting.
Only the supplied physical test and its date change with the point.
The three limits are the original field and apparatus inputs. -/
structure Installation (a : Λ → Trial S P X) (Y G : Type)
    [AddCommGroup G] [Module ℝ G] (L : Filter Λ) where
  calls : Y → List (Command S)
  count : Y → ℕ
  site : ∀ x, Fin (count x) → P
  sample : ∀ i y, Sampling (a i) (calls y) (site y)
  base : Legal
  z : Y → Pieces G
  rates : ∀ y, Fin (pickups (calls y) + count y) → ℝ × Form
  bare : ∀ y u j k, Tendsto (fun i =>
    primitive ((sample i y).bench.expose.bare base) u j k) L (𝓝 (primitive (z y) u j k))
  power : ∀ y d, Tendsto (fun i => ((sample i y).bench.item base d).1) L
    (𝓝 (rates y d).1)
  shape : ∀ y d j k, Tendsto (fun i => ((sample i y).bench.item base d).2 j k) L
    (𝓝 ((rates y d).2 j k))

namespace Installation
variable {a : Λ → Trial S P X} (b : Installation a Y G L)

def history : HistoryAt Y Legal Λ G L :=
  HistoryAt.fromPhysical b.calls b.count b.site b.base
    (fun i y => (b.sample i y).bench) b.z b.rates b.bare b.power b.shape

theorem bill (y : Y) (c : Legal) (j k : Fin 4) :
    Tendsto (fun i => (b.sample i y).value c j k) L
      (𝓝 ((b.history.model y).measured j k)) :=
  b.history.bill y c j k

theorem value [NeBot L] (y : Y) (c : Legal) :
    b.history.known c y = fun j k => limUnder L (fun i => (b.sample i y).value c j k) :=
  rfl
end Installation
end Spine

#print axioms Spine.Installation.history
#print axioms Spine.Installation.bill
#print axioms Spine.Installation.value
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
