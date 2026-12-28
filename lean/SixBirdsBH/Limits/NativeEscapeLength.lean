import SixBirdsBH.Limits.NativeEscapeApplicability
import SixBirdsBH.Limits.NativeEscapeDepth

/-! The ceiling in the sufficient native-word length pays the single-locus
escape rate before the union over suffixes, clocks and catalogue pairs. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeLength
open SixBirdsBH.Evaporation SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Limits.NativeEscapeBudget SixBirdsBH.Limits.NativeEscapeApplicability

abbrev sufficientLength := NativeEscapeDepth.sufficientDepth

theorem escapeRate_of_sufficientLength (W : Type*) [Fintype W] [Nonempty W]
    {L : ℕ} {B decay : ℝ} (hB : 0 < B) (hd : 0 < decay)
    (hL : sufficientLength (Fintype.card W) B decay ≤ L) :
    escapeRate W L B decay ≤ Real.exp (-5 * (Fintype.card W : ℝ)) := by
  let n := Fintype.card W
  have he := NativeEscapeDepth.sufficientDepth_exponent n L Fintype.card_pos B decay hd hL
  change B * Real.exp (-decay * L / NativeEscapeDepth.alphabetSize n) ≤ Real.exp (-5 * n)
  rw [← Real.exp_log hB, ← Real.exp_add, Real.exp_le_exp, neg_mul, neg_div]
  linarith only [he]

/-- The ceiling discharges the length premise on the literal native
history. The one-locus escape theorem is still needed. -/
theorem native_failure_at_sufficient_length
    {D F Z : Type*} [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
    {n L : ℕ} {depth : Fin n → ℕ} (order : ClassicalWires D F Z ≃ Fin (n + 1))
    (p : D) (hW : 4 ≤ Fintype.card (ClassicalWires D F Z))
    (B decay : ℝ) (hB : 0 < B) (hd : 0 < decay)
    (hEscape : QuarticEscapeInput (ClassicalWires D F Z) L B decay)
    (hL : sufficientLength (n+1) B decay ≤ L) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      Real.exp (-((n+1 : ℕ) : ℝ)) := by
  have hc := Fintype.card_congr order
  simp only [Fintype.card_fin] at hc
  apply native_physical_failure_le_exp_neg order p hW B decay hB.le hEscape
  have bound := escapeRate_of_sufficientLength (ClassicalWires D F Z) hB hd
    (by simpa only [hc] using hL)
  simpa only [hc] using bound

#print axioms escapeRate_of_sufficientLength
#print axioms native_failure_at_sufficient_length

end SixBirdsBH.Limits.NativeEscapeLength
