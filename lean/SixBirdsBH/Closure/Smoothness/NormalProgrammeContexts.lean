import SixBirdsBH.Closure.Smoothness.NormalProgrammeLower
import SixBirdsBH.Closure.Smoothness.NormalProgrammeGuarded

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

namespace Console
open PhysicalProcessor SpectralContact CompleteSuffix
variable [DecidableEq C] [DecidableEq K]
open SixBirdsBH.Closure SixBirdsBH.Decoding TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {P : Type} [Fintype P] [DecidableEq P]
  {order : P ≃ Fin n} {cap a : ℕ} {B : Fin (n+1) → Type}
  [∀ t, Fintype (B t)] {lim : Limits}
variable (Ω W : Sigma B → Type) [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  (s : Sigma B → Finset P)
  (M : ∀ i : Sigma B,
    Instrument (Basis (Selected (s i))) (Basis (Selected (s i))) (Ω i) (W i))

/-- Every reference entry is evaluated by the physical slice list in
the original order, with the original pool and with every record kept.
The free handler is only a subsequent push of this law. -/
theorem whole_history (two : Sigma B → Bool) (c : Contexts.Context order cap B lim)
    (h : VisibleHistory Ω c.2.val) (X : CMatrix (R × Basis P) _) :
    ((CompiledContexts.family Ω W s M (idle order) c).withReference R).branch
      (((),h),()) X =
      ((Instrument.ofChannel (discard (P:=P) c.1.val)).withReference R).branch ()
        (branchFold
          (fun i => (lower (order:=order) (a:=c.1.val) Ω W s M two i).withReference R)
          c.2.val h
          (((Instrument.ofChannel (TemporalSource.prepare (P:=P) c.1.val)).withReference R).branch () X)) := by
  rw [agreement]
  exact CompiledContexts.family_reference_branch Ω W s M (idle order) c h X

/-- A fresh bank per word position. Its identifying number counts down
from the actual length. Projection to either wing keeps these numbers. -/
def addresses {E : Type} : List E → List ℕ
  | [] => []
  | _::w => w.length :: addresses w

theorem private_banks {E : Type} (w : List E) :
    (addresses w).Nodup ∧ ∀ j, j ∈ addresses w → j < w.length := by
  induction w with
  | nil => simp [addresses]
  | cons i w ih =>
    rw [addresses,List.nodup_cons]
    refine ⟨⟨fun h => (Nat.lt_irrefl _ (ih.2 _ h)), ih.1⟩, ?_⟩
    intro j h
    rcases List.mem_cons.mp h with rfl | hj
    · simp
    · simpa only [List.length_cons] using Nat.lt_succ_of_lt (ih.2 _ hj)

/-- Each physical exchange uses three full CX visits.
Fine has two pairs, both local circuits and four fresh pointer copies.
One mirror command plus its fresh device pays a local instruction. -/
def price (two : Sigma B → Bool) : Action order a B → ℕ
  | .inl _ => 3*47
  | .inr (.inl _) => 2
  | .inr (.inr i) => if two i then 8 + 6*7 + 10*47 else 2

def padding (cap n : ℕ) (lim : Limits) := cap + 520*lim.length + 141*n

omit [Fintype P] [DecidableEq P] [∀ t, Fintype (B t)] in
theorem all_prices (two : Sigma B → Bool) (w : List (Action order a B)) :
    wordCost (price two) w ≤ 520 * w.length := by
  induction w with
  | nil => simp [wordCost]
  | cons i w ih =>
    have h : price two i ≤ 520 := by
      rcases i with t | (i | j) <;> simp only [price]
      all_goals first | decide | split <;> decide
    simp only [wordCost,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at *
    omega

/-- Exact cuts and a common physical pad over the original contexts,
including full release through n even for an empty observer word. -/
theorem programme (two : Sigma B → Bool) (c : Contexts.Context order cap B lim) :
    let stop := (Contexts.endClock order cap B lim c).val
    stop = wordCost Contexts.tickWeight c.2.val ∧ stop ≤ n ∧
    (addresses c.2.val).Nodup ∧ (∀ j, j ∈ addresses c.2.val → j < lim.length) ∧
    c.1.val + wordCost (price two) c.2.val + 141 * (n-stop) ≤ padding cap n lim := by
  intro stop
  have h := (Contexts.context_admissible order cap B lim c).2.1
  have hl := Contexts.context_ancilla_bound order cap B lim c
  have hu : stop < n+1 := (Contexts.endClock order cap B lim c).isLt
  have hx := private_banks c.2.val
  refine ⟨Contexts.endClock_eq_tick_count order cap B lim c,by omega,hx.1,
    fun j hj => (hx.2 j hj).trans_le h, ?_⟩
  have hp := all_prices two c.2.val
  unfold padding
  omega

end Console

#print axioms Console.whole_history
#print axioms Console.private_banks
#print axioms Console.all_prices
#print axioms Console.programme
end SixBirdsBH.Closure.Smoothness.NormalProgramme
