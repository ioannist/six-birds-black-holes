import SixBirdsBH.Closure.Smoothness.GuardedStop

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


def endAt := (Contexts.endClock (schedule f) cap (menu L) lim c).val

theorem clock :
    endAt c = wordCost Contexts.tickWeight c.2.val ∧ endAt c ≤ f+5 :=
  ⟨(programme crossed c).1,(programme crossed c).2.1⟩

/-- Cut truncation never enlarges a resource. -/
theorem shorter {P : Type} {a r : ℕ} {S : Fin (r+1) → Type}
    {order : P ≃ Fin r} (j : ℕ) (w : List (Action order a S))
    (hw : Admissible lim 0 w) : Admissible lim 0 (w.take j) := by
  have hc (z : Action order a S → ℕ) : wordCost z (w.take j) ≤ wordCost z w := by
    conv_rhs => rw [← List.take_append_drop j w]
    simp only [wordCost,List.map_append,List.sum_append]
    exact Nat.le_add_right _ _
  have hl (i : ℕ) (s : ℕ) (v : List (Action order a S)) (h : LegalFrom s v) :
      LegalFrom s (v.take i) := by
    induction v generalizing s i with
    | nil => simp [LegalFrom]
    | cons k v ih =>
      cases i with
      | zero => simp [LegalFrom]
      | succ j => exact ⟨h.1, ih _ _ h.2⟩
  rcases hw with ⟨h,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  exact ⟨hl _ _ _ h, (List.length_take_le' _ _).trans h₁,(hc _).trans h₂,(hc _).trans h₃,
    (hc _).trans h₄,(hc _).trans h₅,(hc _).trans h₆,(hc _).trans h₇⟩

theorem earlier (j : ℕ) :
    ∃ c' : Contexts.Context (schedule f) cap (menu L) lim, c'.1.val = c.1.val ∧
      HEq c'.2.val (c.2.val.take j) :=
  (Contexts.context_coverage _ _ _ _ _ _).mpr ⟨Contexts.context_ancilla_bound _ _ _ _ c,
    shorter _ _ (Contexts.context_admissible _ _ _ _ c)⟩

#print axioms clock
#print axioms shorter
#print axioms earlier
end SixBirdsBH.Closure.Smoothness.ProtectedReader
