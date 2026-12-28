import SixBirdsBH.Limits.EarlyClassical.Counts
import Mathlib.Tactic

/-! Exact conversion of the actual finite commuting-pair orbit denominator.
All natural-number subtractions and the division by two are justified first. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical

theorem pair_card_real {W : Type*} [Fintype W] [DecidableEq W]
    (hn : 2 ≤ Fintype.card W) :
    (Fintype.card (CommutingPair W) : ℝ) =
      (((2 : ℝ) ^ Fintype.card W) ^ 2 - 1) *
        (((2 : ℝ) ^ Fintype.card W) ^ 2 - 4) / 2 := by
  let N := Fintype.card W
  have hN : 2 ≤ N := hn
  have hQ : 16 ≤ (4 : ℕ) ^ N := by
    calc
      16 = (4 : ℕ) ^ 2 := by decide
      _ ≤ 4 ^ N := Nat.pow_le_pow_right (by decide) hN
  have hdiv : 2 ∣ (4 : ℕ) ^ N :=
    dvd_trans (show 2 ∣ (4 : ℕ) ^ 1 by decide) (pow_dvd_pow 4 (by omega : 1 ≤ N))
  have hhalf : ((4 ^ N / 2 : ℕ) : ℝ) = (4 : ℝ) ^ N / 2 := by
    have h := Nat.div_mul_cancel hdiv
    have hR : ((4 ^ N / 2 : ℕ) : ℝ) * 2 = (4 : ℝ) ^ N := by exact_mod_cast h
    linarith
  have hsub1 : 1 ≤ (4 : ℕ) ^ N := by omega
  have hsub2 : 2 ≤ (4 : ℕ) ^ N / 2 := by omega
  have hp : ((2 : ℝ) ^ N) ^ 2 = (4 : ℝ) ^ N := by
    rw [pow_two, ← mul_pow]
    norm_num
  rw [commuting_pair_card]
  change (((4 ^ N - 1) * (4 ^ N / 2 - 2) : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_sub hsub1, Nat.cast_sub hsub2, hhalf]
  push_cast
  rw [hp]
  ring

end SixBirdsBH.Limits.OptimizedBudget
