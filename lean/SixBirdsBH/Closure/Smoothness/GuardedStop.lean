import SixBirdsBH.Closure.Smoothness.GuardedTests
import SixBirdsBH.Closure.Smoothness.GuardedCharge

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


def exposed (t : ℕ) := takeCut t (deliver (nativeLaw g c R) X.matrix)

theorem exposed_total (t : ℕ) :
    (∑ i, (exposed g c X t i).trace.re) = 1 := by
  simp only [exposed,takeCut,matrix_trace]
  exact normalized (nativeLaw g c R) X

/-- At each test retain the entire current classical record and both
references. The effect can depend arbitrarily on that record. -/
theorem stop {t k : ℕ} (hu : 0 < u) (hs : u ≤ 1) (hN : pulseCount cap f lim ≤ N)
    (ρ : Density (Records g c × Image f t R n × Far m k))
    (hE : energy ρ ≤ m*δ) (hspec : (m:ℝ)*δ ≤ (1/1025:ℝ)^2)
    (h : Executed.Working (dial N hu hs) N d (native ρ)
      (screen t n (loaded g c B X (dial N hu hs)))) :
    cost m δ < 1/1024 ∧
    halfDistance (record ρ) (padded m k (original g c X t n)) ≤ d + 2*u + cost m δ ∧
    ∀ T : CQ (Records g c) (Kept f t R), (∀ i, Effect (T i)) →
      |prob (native ρ) (printed n T) - prob (exposed g c X t) T| ≤ d + 2*u := by
  classical
  have hp := paid g c B X hu hs hN _ h
  have he := enlarge ρ (original g c X t n) hE hspec hp
  refine ⟨he.1,he.2,?_⟩
  intro T ht
  exact score (exposed g c X t) _ _ ht ((marginal_total ρ).trans (exposed_total g c X t).symm) hp

#print axioms exposed_total
#print axioms stop
end SixBirdsBH.Closure.Smoothness.ProtectedReader
