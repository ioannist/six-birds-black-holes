import SixBirdsBH.Closure.Smoothness.RetimedDatedIntertwining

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

structure Space where
  ix : Type
  finite : Fintype ix
  dec : DecidableEq ix

attribute [local instance] Space.finite Space.dec

/-- All settings and dates on this regulator, with a single
preparation. The unobserved chart J includes every bypass mode.
The two dates need not have the same number of modes. -/
structure Trial (S P : Type) (X : Density (Inlet 1 R)) where
  D : Type
  I : Space
  F : Space
  B : Space
  J : Space
  K : ℕ
  prep : KrausFamily (Basis (PortIndex 1)) F.ix (Fin K)
  tests : D → Square F.ix
  transport : Cauchy S D I.ix
  timeline : Legal → Calendar transport P (sourceSheet (start X prep) tests) Unit B.ix J.ix

namespace Trial
variable (a : Trial S P X) (c : Legal)

abbrev origin := start X a.prep
abbrev time := (a.timeline c).Time
abbrev atDate (i : a.time c) := (a.timeline c).atMark a.origin i
abbrev receipt (i : a.time c) := ((a.timeline c).segment i).book
abbrev σ := (a.timeline c).incoming a.origin

theorem protected_input (i : a.time c) :
    ref (a.atDate c i).matrix = ref (X.reindex (Console.chart 1 R)).matrix ∧
    ref (a.σ c).matrix = ref (a.atDate c i).matrix ∧
    rest (a.atDate c i).matrix = ((a.timeline c).node i).state := by
  obtain ⟨h,g⟩ := one_mark a.origin (a.timeline c) i
  exact ⟨h.trans (start_ref _ _),(one_station a.origin (a.timeline c)).1.trans h.symm,g⟩

def out (i : a.time c) : Sheet a.D :=
  Source.Live.record (rest (a.atDate c i).matrix) ((a.timeline c).node i).fields

theorem recovered (i : a.time c) : a.out c i = (a.timeline c).node i := by
  unfold out
  rw [(a.protected_input c i).2.2]
  rfl
end Trial
end Spine

#print axioms Spine.Trial
#print axioms Spine.Trial.protected_input
#print axioms Spine.Trial.recovered
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
