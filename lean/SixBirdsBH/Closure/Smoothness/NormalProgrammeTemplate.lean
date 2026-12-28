import SixBirdsBH.Closure.Smoothness.NormalProgrammeSight
import SixBirdsBH.Closure.Contexts

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalProgramme
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1520000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords FilteredPortSource MatchedPortReadouts
  InstalledReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open SixBirdsBH.Closure.Contexts SixBirdsBH.Closure.TemporalProgram
variable {P : Type} [Fintype P] [DecidableEq P]
    (order : P ≃ Fin n) (cap : ℕ) (B : Fin (n+1) → Type)
    [∀ t, Fintype (B t)] (lim : Limits)
    (Ω : ∀ a : Fin (cap+1), Action order a.val B → Type)
    [∀ a i, Fintype (Ω a i)]
    (count : HandledContext order cap B lim Ω K → ℕ)

attribute [local instance] Classical.propDecidable
def size := Finset.univ.sup count

/-- Order and number of interactions are known from the original
source schedule and resources before the final material precision.
All histories, failures and free handlers have their true end cut.
The pointwise normal test permits varying hidden spaces. -/
theorem installed (c : Context order cap B lim)
    (f : Visible order cap B lim Ω c → K) :
    let N := size order cap B lim Ω count
    let m := count ⟨c,f⟩
    m ≤ N ∧ wordCost tickWeight c.2.val ≤ n ∧
    (endClock order cap B lim c).val = wordCost tickWeight c.2.val ∧
    ∀ (X Y : CQ C O) (X' Y' : ℕ → CQ C O),
      (∀ i, Route (tune N) m (X' i) (Y' i)) →
      Coeff X' X → Coeff Y' Y → Runs N X Y ∧ halfDistance X Y ≤ allowance := by
  intro N m
  have hn : m ≤ N := Finset.le_sup (f:=count) (Finset.mem_univ _)
  have he := endClock_eq_tick_count order cap B lim c
  have hu := (endClock order cap B lim c).isLt
  refine ⟨hn,by omega,he,?_⟩
  intro X Y X' Y' h hx hy
  have hr := normal h hn hx hy
  exact ⟨hr,charge hr⟩

/-- The actual order test for the weakest affirmative margin. -/
theorem headroom : allowance < 1199/1620 - 7/10 ∧ 2*allowance < 1/256 := by
  norm_num [allowance]

#print axioms installed
#print axioms headroom
end SixBirdsBH.Closure.Smoothness.NormalProgramme
