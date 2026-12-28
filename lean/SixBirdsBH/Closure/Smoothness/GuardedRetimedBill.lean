import SixBirdsBH.Closure.Smoothness.GuardedEvents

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

open NormalProgramme NormalProgramme.Console Retimed
open SixBirdsBH.Closure.Approximate
open SixBirdsBH.Access.TerminalField
namespace Narrow
variable [DecidableEq C]
variable (ρ : Density (C × (R × F) × J))

def liftIdeal (Y : CQ C ((R × F) × J)) (i : Fin (branches ρ).length) :=
  segment (index ρ i) (Y (index ρ i))

theorem list_price (Y : CQ C ((R × F) × J)) :
    (1/2:ℝ) * ∑ i : Fin (branches ρ).length, traceNorm
      ((branches ρ).get i - liftIdeal ρ Y i) ≤ halfDistance (record ρ) Y := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← Equiv.sum_comp (index ρ) (fun c => traceNorm (record ρ c - Y c))]
  apply Finset.sum_le_sum
  intro i _
  rw [event]
  exact block_price _ _ _

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {f : ℕ} {L : Fin (f+5+1) → Type}
    [∀ t, Fintype (L t)] {cap : ℕ} {lim : Limits}

attribute [local instance] readSet readEq spentSet spentEq
variable (g : ∀ t, L t → inside f) (c : Contexts.Context (schedule f) cap (menu L) lim)
  {E : Fin (need c) → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
  {D : Cells E → Type} [∀ j, Fintype (D j)]
  (B : ∀ j, Instrument (Inlet f R) (Inlet f R) (Records g c) (D j)) (X : Density (Inlet f R))


theorem actual_list {t k : ℕ} (hu : 0 < u) (hs : u ≤ 1) (hN : pulseCount cap f lim ≤ N)
    (ρ : Density (Records g c × Image f t R n × Far m k))
    (hE : energy ρ ≤ m*δ) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Executed.Working (dial N hu hs) N d (native ρ)
      (screen t n (loaded g c B X (dial N hu hs)))) :
    (1/2:ℝ) * ∑ i : Fin (applyCQWord [observe (Records g c) (Ports (Live f t) n × Far m k)]
          [showAt ρ]).length, traceNorm
        ((branches ρ).get i - liftIdeal ρ (padded m k (original g c X t n)) i) ≤
          d + 2*u + cost m δ :=
  (list_price ρ _).trans (stop g c B X hu hs hN ρ hE hspec h).2.1

end Narrow

#print axioms Narrow.list_price
#print axioms Narrow.actual_list
end SixBirdsBH.Closure.Smoothness.ProtectedReader
