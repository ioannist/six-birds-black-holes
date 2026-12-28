import SixBirdsBH.Closure.Smoothness.GuardedIssuedWarm
import SixBirdsBH.Closure.Smoothness.GuardedNormal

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


/-- Concrete inputs of whole_price. M ends at this mark, including
    its projection and hidden complement. The numerical count of cells
    is allowed to include unused predeployment and idle padding. -/
def Instance (N : ℕ) (u d : ℝ) (hu : 0 < u) (hs : u ≤ 1) (t n : ℕ)
    (Z : CQ (Letterbox c) (Image 1 t R n)) : Prop :=
  ∃ (I K : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype K)
    (h : ℕ) (E : Fin h → Type) (_ : ∀ j, Fintype (E j)) (_ : ∀ j, Nonempty (E j))
    (σ : Density I) (M : Instrument (I × Cells E) (Image 1 t R n) (Letterbox c) K)
    (l : ℕ) (r s : ℝ),
    h ≤ N ∧ physical Z (burn (dial N hu hs) σ M) r ∧
    Executed.Program (dial N hu hs) (injectCell σ (fun _ => none)) M
      (Executed.merge (capWord c).label (screen t n (emitted c X))) l s ∧
    l ≤ N ∧ r+s ≤ d

theorem paid_prefix {hu : 0 < u} {hs : u ≤ 1}
    (Z : CQ (Letterbox c) (Image 1 t R n))
    (h : Instance c X N u d hu hs t n Z) :
    halfDistance Z (original (localOp 1) c X t n) ≤ d+2*u := by
  obtain ⟨I,K,fI,dI,fK,m,E,fE,nE,σ,M,l,r,s,hm,hf,hq,hl,hb⟩ := h
  letI := fI
  letI := dI
  letI := fK
  letI := fE
  letI := nE
  rw [← marked]
  exact whole_price hu hs (by simpa only [Fintype.card_fin] using hm) σ M hf hq hl hb

theorem paid_cut {hu : 0 < u} {hs : u ≤ 1}
    (ρ : Density (Letterbox c × Image 1 t R n × Far m k))
    (hE : energy ρ ≤ m*δ) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Instance c X N u d hu hs t n (ProtectedReader.native ρ)) :
    ProtectedReader.cost m δ < 1/1024 ∧
    halfDistance (ProtectedReader.record ρ) (padded m k (original (localOp 1) c X t n)) ≤
      d+2*u+ProtectedReader.cost m δ ∧
    ∀ T : CQ (Letterbox c) (Kept 1 t R), (∀ i, Effect (T i)) →
      |prob (ProtectedReader.native ρ) (printed n T) - prob (exposed (localOp 1) c X t) T| ≤
        d+2*u := by
  have hp := paid_prefix c X _ h
  have he := ProtectedReader.enlarge ρ (original (localOp 1) c X t n) hE hspec hp
  refine ⟨he.1,he.2,?_⟩
  intro T ht
  exact score (exposed (localOp 1) c X t) _ _ ht
    ((marginal_total ρ).trans (exposed_total (localOp 1) c X t).symm) hp

theorem paid_list {hu : 0 < u} {hs : u ≤ 1}
    (ρ : Density (Letterbox c × Image 1 t R n × Far m k))
    (hE : energy ρ ≤ m*δ) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Instance c X N u d hu hs t n (ProtectedReader.native ρ)) :
    (1/2:ℝ) * ∑ i : Fin (Narrow.branches ρ).length, traceNorm
      ((Narrow.branches ρ).get i - Narrow.liftIdeal ρ (padded m k (original (localOp 1) c X t n)) i) ≤
          d+2*u+ProtectedReader.cost m δ :=
  (Narrow.list_price ρ _).trans (paid_cut c X ρ hE hspec h).2.1

end Mail

#print axioms Mail.paid_prefix
#print axioms Mail.paid_cut
#print axioms Mail.paid_list
end SixBirdsBH.Closure.Smoothness.ProtectedReader
