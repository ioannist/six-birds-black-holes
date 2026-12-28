import SixBirdsBH.Closure.Smoothness.RetimedOneStop
import SixBirdsBH.Closure.Smoothness.GuardedIssuedFull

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
variable {Λ : Type} (a : Λ → Trial S P X) (c : Legal)
    {u d δ Dtot : ℝ} {Q : ProtectedReader.Visible (R:=R) (localOp 1) c → ℝ}
    {hu : 0 < u} {hs : u ≤ 1}

/-- Exhaust only the reached normal state, with one occurrence
of the charged whole-program comparison. The auxiliary contact
dimension and the physical port cutoff remain independent. -/
def Exhaust (m N : ℕ) (u d δ Dtot : ℝ)
    (Q : ProtectedReader.Visible (R:=R) (localOp 1) c → ℝ)
    (hu : 0 < u) (hs : u ≤ 1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (i : Λ) (n k : ℕ) (h : Stop (a i) c (endAt c) n m k),
    energy h.state ≤ m*δ ∧
    Mail.Instance c X N u (d+ε) hu hs (endAt c) n h.delivered ∧
    Dtot ≤ halfDistance (ProtectedReader.record h.state)
      (padded m k (original (localOp 1) c X (endAt c) n))+ε ∧
    ∀ T, (∀ j, Effect (T j)) → |Q T - prob h.delivered (printed n T)| ≤ ε

theorem on_source (g : Exhaust a c m N u d δ Dtot Q hu hs) :
    Mail.Observed c X m N u d δ Dtot Q hu hs := by
  intro ε hε
  obtain ⟨i,n,k,h,hE,hp,hc,ht⟩ := g ε hε
  refine ⟨n,k,h.state,hE,?_,hc,?_⟩
  · rw [h.on_time]
    exact hp
  · rw [h.on_time]
    exact ht

theorem full_source (g : Exhaust a c m N u d δ Dtot Q hu hs)
    (hδ : (m:ℝ)*δ ≤ (1/1025:ℝ)^2) :
    ProtectedReader.cost m δ < 1/1024 ∧ Dtot ≤ d+2*u+ProtectedReader.cost m δ ∧
    ∀ T, (∀ i, Effect (T i)) →
      |Q T - prob (benchmark (localOp 1) c X) T| ≤ d+2*u :=
  Mail.paid_full c X hδ (on_source a c g)
end Spine

#print axioms Spine.Exhaust
#print axioms Spine.on_source
#print axioms Spine.full_source
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
