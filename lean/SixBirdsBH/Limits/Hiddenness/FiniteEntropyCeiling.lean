import SixBirdsBH.Limits.Hiddenness.NativeRows
import SixBirdsBH.Limits.Hiddenness.FiniteMagnitude

/-! A finite upper magnitude bound, also valid INSIDE the Page window.
It is an upper bound on original CD, not a persistence assertion. The full
fixed clock-tagged alphabet is retained, so this bound is conservative. -/

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Limits.Hiddenness.FiniteEntropyCeiling

open SixBirdsBH.Information SixBirdsBH.Evaporation SixBirdsBH.Prediction
open NativeWordSource NativeRows

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

theorem entropy_le_log_card (p : FiniteLaw Z) : p.entropy ≤ Real.log (Fintype.card Z) := by
  have hn : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : SupportedBy p (FiniteLaw.uniform Z) := by
    intro z hz
    exact ((ne_of_gt (inv_pos.mpr hn)) hz).elim
  have hh := logSum_nonneg_of_supported p (FiniteLaw.uniform Z) hs
  rw [logSum_cross_entropy p (FiniteLaw.uniform Z) hs] at hh
  simp only [FiniteLaw.uniform, Real.log_inv, ← Finset.sum_mul, p.total, one_mul] at hh
  linarith

theorem conditionalEntropy_le_log_card (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw Z) : conditionalEntropy μ q P ≤ Real.log (Fintype.card Z) := by
  unfold conditionalEntropy
  calc
    _ ≤ ∑ y, (μ.push q).mass y * Real.log (Fintype.card Z) :=
      Finset.sum_le_sum (fun y _ =>
        mul_le_mul_of_nonneg_left (entropy_le_log_card _) ((μ.push q).nonneg y))
    _ = _ := by rw [← Finset.sum_mul, (μ.push q).total, one_mul]

theorem deterministic_CD_le_log_card (μ : FiniteLaw X) (q : X → Y) (next : X → Z) :
    intrinsicDeficit μ q (fun x => FiniteLaw.point (next x)) ≤
      ENNReal.ofReal (Real.log (Fintype.card Z)) := by
  rw [deterministic_deficit_eq_entropy]
  exact ENNReal.ofReal_le_ofReal (conditionalEntropy_le_log_card μ q _)

section OriginalNative

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  [Nonempty (ClassicalWires D F Z)] {n : ℕ}

/-- All actual native histories and clocks, including critical and terminal
rows. No ensemble typicality, spectral flatness, or external source law. -/
theorem classical_CD_finite_ceiling (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) :
    classicalCD j hj order h c ≤
      ENNReal.ofReal (Real.log (((n+2)*((n+1)*j+1) : ℕ) : ℝ)) := by
  simpa only [classicalCD, classicalFuture, Macro, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] using
    deterministic_CD_le_log_card (classicalLaw (D := D) (F := F) c)
      (classicalLens j hj order h) (fun x => classicalLens j hj order h (scheduleMicroNext x))

theorem quantum_CD_finite_ceiling (j : ℕ) (hj : 0 < j)
    (order : ClassicalWires D F Z ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (h : NativeHistory order L depth) (c : EvaporationClock (n+1)) :
    quantumCD j hj order h c ≤
      ENNReal.ofReal (Real.log (((n+2)*((n+1)*j+1) : ℕ) : ℝ)) := by
  simpa only [quantumCD, quantumFuture, Macro, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul] using
    deterministic_CD_le_log_card (quantumLaw (F := F) c)
      (quantumLens j hj order h) (fun x => quantumLens j hj order h (scheduleMicroNext x))

end OriginalNative

#print axioms entropy_le_log_card
#print axioms conditionalEntropy_le_log_card
#print axioms deterministic_CD_le_log_card
#print axioms classical_CD_finite_ceiling
#print axioms quantum_CD_finite_ceiling

end SixBirdsBH.Limits.Hiddenness.FiniteEntropyCeiling
