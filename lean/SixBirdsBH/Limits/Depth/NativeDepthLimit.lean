import SixBirdsBH.Limits.Depth.NativeDepthReturn
import SixBirdsBH.Limits.Depth.NativeDepthMinimum

/-!
The returned quantity is the attained minimum of actual radiation-only
coherent native codes. The independent quartic native escape input remains
explicit; all success events, minimum witnesses and finite-code bills are
constructed on the original source. Exact zero-tolerance recovery only.
-/

noncomputable section
open scoped BigOperators Matrix Topology

namespace SixBirdsBH.Limits.Depth.NativeDepthLimit

open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Limits.EarlyClassical
open NativeWordSource NativeEscapeBudget
open NativeDecoderExistence NativeDepthMinimum NativeDepthReturn NativeDepthThreshold

private theorem event_complement {T : Type*} [Fintype T]
    (μ : FiniteLaw T) (P : T → Prop) :
    eventMass μ (fun x => ¬ P x) = 1 - eventMass μ P := by
  classical
  have h : eventMass μ (fun x => ¬ P x) + eventMass μ P = 1 := by
    unfold eventMass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ x, μ.mass x := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : P x <;> simp [hx]
      _ = 1 := μ.total
  linarith

section Finite
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z] {n : ℕ}

/-- Actual minimum, not merely absence of a code in an uninhabited language. -/
theorem terminal_small_minimum_probability
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (cap : ℕ) (diaryWire : D)
    (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : requiredDecoderDepth (ClassicalWires D F Z) D cap B decay ≤ L)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    eventMass (nativeHistoryLaw order L depth) (fun h =>
      terminalMinimum (nativeSampledSchedule order h) cap ≤
        scramblingBudget (ClassicalWires D F Z)) ≤
      Real.exp (-(Fintype.card (ClassicalWires D F Z) : ℝ)) := by
  simpa only [TerminalSuccess, terminal_code_at_budget_iff] using
    terminal_scrambling_budget_probability order L depth cap diaryWire hW B decay hB hd hL hEscape

/-- With probability at least 1-exp(-N), finite exact coherent recovery
exists and its true minimum exceeds the independently declared mixing budget. -/
theorem terminal_over_budget_probability
    (order : ClassicalWires D F Z ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (cap : ℕ) (diaryWire : D)
    (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : requiredDecoderDepth (ClassicalWires D F Z) D cap B decay ≤ L)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay) :
    1 - Real.exp (-(Fintype.card (ClassicalWires D F Z) : ℝ)) ≤
      eventMass (nativeHistoryLaw order L depth) (fun h =>
        scramblingBudget (ClassicalWires D F Z) <
          terminalMinimum (nativeSampledSchedule order h) cap) := by
  have hc := event_complement (nativeHistoryLaw order L depth) (fun h =>
    terminalMinimum (nativeSampledSchedule order h) cap ≤ scramblingBudget (ClassicalWires D F Z))
  simp only [Nat.not_le] at hc
  rw [hc]
  exact sub_le_sub_left
    (terminal_small_minimum_probability order L depth cap diaryWire hW B decay hB hd hL hEscape) 1

end Finite

section GrowingFamily
variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
  (F Z : ℕ → Type*) [∀ r, Fintype (F r)] [∀ r, DecidableEq (F r)]
  [∀ r, Fintype (Z r)] [∀ r, DecidableEq (Z r)]

/-- On any growing original physical family, with any predeclared finite cap
family and every source length paying the constructed bill, the probability
of an exact decoder below the independent mixing budget tends to zero. -/
theorem terminal_minimum_failure_tendsto
    (n L cap : ℕ → ℕ)
    (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (depth : ∀ r, Fin (n r) → ℕ) (diaryWire : D) (B decay : ℕ → ℝ)
    (hN : Tendsto (fun r => Fintype.card (ClassicalWires D (F r) (Z r))) atTop atTop)
    (hW : ∀ r, 4 ≤ Fintype.card (ClassicalWires D (F r) (Z r)))
    (hB : ∀ r, 1 ≤ B r) (hd : ∀ r, 0 < decay r)
    (hL : ∀ r, requiredDecoderDepth (ClassicalWires D (F r) (Z r)) D (cap r)
      (B r) (decay r) ≤ L r)
    (hEscape : ∀ r, QuarticEscapeInput (ClassicalWires D (F r) (Z r)) (L r) (B r) (decay r)) :
    Tendsto (fun r => eventMass (nativeHistoryLaw (order r) (L r) (depth r)) (fun h =>
      terminalMinimum (nativeSampledSchedule (order r) h) (cap r) ≤
        scramblingBudget (ClassicalWires D (F r) (Z r)))) atTop (𝓝 0) := by
  exact squeeze_zero'
    (Eventually.of_forall (fun r => RecoveryFailure.event_mass_nonneg _ _))
    (Eventually.of_forall (fun r => terminal_small_minimum_probability (order r) (L r)
      (depth r) (cap r) diaryWire (hW r) (B r) (decay r) (hB r) (hd r) (hL r) (hEscape r)))
    (exp_failure_tendsto _ hN)

/-- The actual over-budget event tends to probability one. Finite exact
recovery and attained minima were constructed before taking this limit. -/
theorem terminal_over_budget_tendsto
    (n L cap : ℕ → ℕ)
    (order : ∀ r, ClassicalWires D (F r) (Z r) ≃ Fin (n r+1))
    (depth : ∀ r, Fin (n r) → ℕ) (diaryWire : D) (B decay : ℕ → ℝ)
    (hN : Tendsto (fun r => Fintype.card (ClassicalWires D (F r) (Z r))) atTop atTop)
    (hW : ∀ r, 4 ≤ Fintype.card (ClassicalWires D (F r) (Z r)))
    (hB : ∀ r, 1 ≤ B r) (hd : ∀ r, 0 < decay r)
    (hL : ∀ r, requiredDecoderDepth (ClassicalWires D (F r) (Z r)) D (cap r)
      (B r) (decay r) ≤ L r)
    (hEscape : ∀ r, QuarticEscapeInput (ClassicalWires D (F r) (Z r)) (L r) (B r) (decay r)) :
    Tendsto (fun r => eventMass (nativeHistoryLaw (order r) (L r) (depth r)) (fun h =>
      scramblingBudget (ClassicalWires D (F r) (Z r)) <
        terminalMinimum (nativeSampledSchedule (order r) h) (cap r))) atTop (𝓝 1) := by
  have hf := terminal_minimum_failure_tendsto F Z n L cap order depth diaryWire B decay
    hN hW hB hd hL hEscape
  have he (r : ℕ) := event_complement (nativeHistoryLaw (order r) (L r) (depth r))
    (fun h => terminalMinimum (nativeSampledSchedule (order r) h) (cap r) ≤
      scramblingBudget (ClassicalWires D (F r) (Z r)))
  simp only [Nat.not_le] at he
  simp_rw [he]
  simpa only [sub_zero] using tendsto_const_nhds.sub hf

end GrowingFamily

#print axioms terminal_small_minimum_probability
#print axioms terminal_over_budget_probability
#print axioms terminal_minimum_failure_tendsto
#print axioms terminal_over_budget_tendsto

end SixBirdsBH.Limits.Depth.NativeDepthLimit
