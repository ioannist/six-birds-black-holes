import SixBirdsBH.Closure.Smoothness.RetimedOnePreparation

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

/-- These two address checks are on command and menu labels only.
They contain no comparison of states, readings or amounts. -/
structure Sampling (a : Trial S P X) (calls : List (Command S)) (site : Fin N → P) where
  time : ∀ c, a.time c
  K : Type
  finite : Fintype K
  mask : Mask a.D K P
  menu : Fin N → Menu
  issued : ∀ c, (a.receipt c (time c)).calls = calls
  places : ∀ c, (a.receipt c (time c)).sites = List.ofFn fun i => (site i,menu i)

namespace Sampling
variable {a : Trial S P X} {calls : List (Command S)} {site : Fin N → P}
    (s : Sampling a calls site) (c : Legal)
attribute [local instance] Sampling.finite

def bench : Bench Legal calls site where
  D := a.D
  K := s.K
  I := a.I.ix
  fi := a.I.finite
  ki := s.finite
  di := a.I.dec
  c := a.transport
  menu := s.menu
  prepared := sourceSheet a.origin a.tests
  mask := s.mask
  out c := a.out c (s.time c)
  held c := (a.receipt c (s.time c)).held
  running c := (a.receipt c (s.time c)).running
  actual c := (a.receipt c (s.time c)).actual
  issued c := by
    rw [a.recovered c]
    have h := (a.receipt c (s.time c)).issued
    rw [s.issued c,s.places c] at h
    exact h

def value :=
  let p := a.receipt c (s.time c)
  s.mask.physical (a.out c (s.time c)) p.held p.actual

theorem reached : s.value c = s.bench.expose.price c := rfl
theorem independent (d : Legal) : s.value c = s.value d :=
  (s.bench.expose.masks c d).2.1.trans (s.bench.expose.masks d d).2.1.symm
end Sampling
end Spine

#print axioms Spine.Sampling.bench
#print axioms Spine.Sampling.reached
#print axioms Spine.Sampling.independent
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
