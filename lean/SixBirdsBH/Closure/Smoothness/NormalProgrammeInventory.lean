import SixBirdsBH.Closure.Smoothness.NormalProgrammeCatalogue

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
variable {f : ℕ} {L : Fin (f+5+1) → Type}
    [∀ t, Fintype (L t)]

/-- Actual number of independent diagonal inputs. A whole device
is prepared once, regardless of how many records it can distinguish. -/
def cells (two : Sigma B → Bool) : Action order a B → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr i) => if two i then 8 else 1

omit [Fintype P] [DecidableEq P] [∀ t, Fintype (B t)] in
theorem charge_cells (two : Sigma B → Bool) (w : List (Action order a B)) :
    wordCost (cells two) w ≤ wordCost (price two) w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    have h : cells two i ≤ price two i := by
      rcases i with t | (i | j) <;> simp only [cells,price]
      all_goals first | decide | split <;> decide
    simp only [wordCost,List.map_cons,List.sum_cons] at *
    exact add_le_add h ih

omit [DecidableEq C] [DecidableEq K] in
theorem inhabited [Nonempty I] (M : Instrument I I C K) :
    Nonempty (C × K) := by
  classical
  by_contra! h
  obtain ⟨i⟩ := ‹Nonempty I›
  have he := congrFun (congrFun M.forget.complete i) i
  simp at he

def need (c : Contexts.Context (schedule f) cap (menu L) lim) :=
  c.1.val + wordCost (cells crossed) c.2.val

/-- All the blank factors enter the physical input at once. The
measurement includes every failure, both terminals and the reference.
The ideal input is the identical circuit at the single all-ready label.
No supplied cost, error estimate or Route. -/
theorem uniform (c : Contexts.Context (schedule f) cap (menu L) lim)
    {A : Fin (need c) → Type} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (X : Cells A → Density I) (M : Instrument I O C K) :
    let N := NormalProgrammeWord.cap (padding cap (f+5) lim) f
    need c ≤ N ∧ halfDistance (deliver M (loaded (supply A (tune N)) X))
        (deliver M (X (fun _ => none)).matrix) ≤ allowance := by
  intro N
  have h := (programme crossed c).2.2.2.2
  have hb := charge_cells crossed c.2.val
  have hg := (NormalProgrammeWord.cover (padding cap (f+5) lim) f).2.2.2.2.2.1
  have hn : need c ≤ N := by
    change padding cap (f+5) lim ≤ N at hg
    unfold need
    omega
  exact ⟨hn,steady _ _ X M (by simpa using hn)⟩

end Console

#print axioms Console.charge_cells
#print axioms Console.inhabited
#print axioms Console.uniform
end SixBirdsBH.Closure.Smoothness.NormalProgramme
