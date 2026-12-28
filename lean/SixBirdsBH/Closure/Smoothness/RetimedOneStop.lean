import SixBirdsBH.Closure.Smoothness.RetimedReachedPrice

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

structure Stop (a : Trial S P X) (c : Legal) (t n m k : ℕ) where
  time : a.time c
  memory : Space
  privateSpace : Space
  layout : ((a.timeline c).node time).basis ≃ (SpanAt t n m k × memory.ix) × privateSpace.ix
  label : memory.ix → Letterbox c

namespace Stop
variable {a : Trial S P X} {c : Legal}
    (h : Stop a c t n m k)

def snapshot := a.atDate c h.time
def state : Density (Letterbox c × Image 1 t R n × Far m k) :=
  measured h.layout h.label h.snapshot

def delivered :=
  deliver (localRead (Image 1 t R n) (Far m k × h.privateSpace.ix) h.label)
    ((h.snapshot.reindex (arrange h.layout)).reindex rightChart).matrix

theorem on_time : ProtectedReader.native h.state = h.delivered :=
  measured_native _ _ _

theorem all_entries (r s : Qubit × R) (u v : SpanAt t n m k) (p q : Letterbox c) :
    (reindex h.state).matrix ((r,p),u) ((s,q),v) =
      if p=q then ∑ z, if h.label z = p then
        ∑ j : h.privateSpace.ix,
          h.snapshot.matrix (r,h.layout.symm ((u,z),j)) (s,h.layout.symm ((v,z),j))
        else 0 else 0 :=
  measured_entries h.layout h.label h.snapshot r s p q u v

theorem same_reference (r s : Qubit × R) :
    (∑ p, ∑ u, (reindex h.state).matrix ((r,p),u) ((s,p),u)) =
      ref (a.σ c).matrix r s ∧
    ref (a.σ c).matrix r s = ref (X.reindex (Console.chart 1 R)).matrix r s := by
  obtain ⟨hl,hr,_⟩ := a.protected_input c h.time
  exact ⟨(measured_ref h.layout h.label h.snapshot r s).trans
    (congrArg (fun M => M r s) hr.symm),congrArg (fun M => M r s) (hr.trans hl)⟩
end Stop
end Spine

#print axioms Spine.Stop.on_time
#print axioms Spine.Stop.all_entries
#print axioms Spine.Stop.same_reference
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
