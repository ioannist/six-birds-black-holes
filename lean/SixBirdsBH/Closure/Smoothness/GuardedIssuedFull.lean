import SixBirdsBH.Closure.Smoothness.GuardedIssuedStop
import SixBirdsBH.Closure.Smoothness.GuardedScores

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

open HeldDiary
open Retimed SixBirdsBH.Closure.Approximate
variable (c : Legal) (X : Density (Inlet 1 R)) {t k : ℕ}


/-- Only the analysis charts may change with ε. At the physical
    settings chosen for this c, u and N use the whole actual output,
    without conditioning on a successful detection. -/
def Observed (m N : ℕ) (u d δ Dtot : ℝ)
    (Q : ProtectedReader.Visible (R:=R) (localOp 1) c → ℝ)
    (hu : 0 < u) (hs : u ≤ 1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ)
    (ρ : Density (Letterbox c × Image 1 (endAt c) R n × Far m k)),
    energy ρ ≤ m*δ ∧
    Instance c X N u (d+ε) hu hs (endAt c) n (ProtectedReader.native ρ) ∧
    Dtot ≤ halfDistance (ProtectedReader.record ρ)
      (padded m k (original (localOp 1) c X (endAt c) n))+ε ∧
    ∀ T, (∀ i, Effect (T i)) → |Q T - prob (ProtectedReader.native ρ) (printed n T)| ≤ ε

theorem paid_full {Dtot : ℝ} {Q : ProtectedReader.Visible (R:=R) (localOp 1) c → ℝ}
    {hu : 0 < u} {hs : u ≤ 1} (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Observed c X m N u d δ Dtot Q hu hs) :
    ProtectedReader.cost m δ < 1/1024 ∧ Dtot ≤ d+2*u+ProtectedReader.cost m δ ∧
    ∀ T, (∀ i, Effect (T i)) →
      |Q T - prob (benchmark (localOp 1) c X) T| ≤ d+2*u := by
  have he (ε : ℝ) (hε : 0 < ε) : ProtectedReader.cost m δ < 1/1024 ∧
      Dtot ≤ d+2*u+ProtectedReader.cost m δ+ε ∧
      ∀ T, (∀ i, Effect (T i)) →
        |Q T - prob (benchmark (localOp 1) c X) T| ≤ d+2*u+ε := by
    obtain ⟨n,k,ρ,hE,hw,hD,hQ⟩ := h (ε/2) (by linarith)
    obtain ⟨hh,hp,ht⟩ := paid_cut c X ρ hE hspec hw
    refine ⟨hh,by linarith,?_⟩
    intro T hT
    exact (abs_sub_le _ (prob (ProtectedReader.native ρ) (printed n T)) _).trans
      ((add_le_add (hQ T hT) (ht T hT)).trans_eq (by ring))
  exact ⟨(he 1 one_pos).1,le_of_forall_pos_le_add (fun ε hp => (he ε hp).2.1),
    fun T ht => le_of_forall_pos_le_add (fun ε hp => (he ε hp).2.2 T ht)⟩

theorem paid_event {Dtot e : ℝ} {Q : ProtectedReader.Visible (R:=R) (localOp 1) c → ℝ}
    {hu : 0 < u} {hs : u ≤ 1} (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Observed c X m N u d δ Dtot Q hu hs)
    (hc : d+2*u+ProtectedReader.cost m δ ≤ e) (hδ : 0 ≤ δ)
    (T : ProtectedReader.Visible (R:=R) (localOp 1) c) (ht : ∀ i, Effect (T i)) :
    Dtot ≤ e ∧
    (prob (benchmark (localOp 1) c X) T = 1 → 1-e ≤ Q T ∧ (e < 1/2 → 1/2 < Q T)) ∧
    (prob (benchmark (localOp 1) c X) T = 1/2 → Q T ≤ 1/2+e) := by
  obtain ⟨_,hd,hp⟩ := paid_full c X hspec h
  have he : 0 ≤ ProtectedReader.cost m δ := by unfold ProtectedReader.cost; positivity
  have ha := abs_le.mp (hp T ht)
  refine ⟨hd.trans hc,fun h => ⟨by linarith,fun _ => by linarith⟩,fun _ => by linarith⟩

end Mail

#print axioms Mail.paid_full
#print axioms Mail.paid_event
end SixBirdsBH.Closure.Smoothness.ProtectedReader
