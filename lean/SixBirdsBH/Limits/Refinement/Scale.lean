import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Quantitative return for a retained physical clock under spectator padding.
The padded normalized clock has a different denominator. These statements do
not identify a padded ensemble with an independently chosen larger ensemble. -/
noncomputable section
namespace SixBirdsBH.Limits.Refinement

theorem normalized_clock_padding (n p t : ℕ) (hn : 0 < n) (ht : t ≤ n) :
    |(t : ℝ) / n - (t : ℝ) / (n + p)| ≤ (p : ℝ) / (n + p) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hnp : (0 : ℝ) < n + p := by positivity
  have htR : (t : ℝ) ≤ n := by exact_mod_cast ht
  have he : (t : ℝ) / n - (t : ℝ) / (n + p) =
      (t : ℝ) * p / ((n : ℝ) * (n + p)) := by
    field_simp
    <;> ring
  rw [he, abs_of_nonneg (by positivity)]
  calc
    (t : ℝ) * p / ((n : ℝ) * (n + p)) ≤
        (n : ℝ) * p / ((n : ℝ) * (n + p)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htR hpR) (by positivity)
    _ = (p : ℝ) / (n + p) := by field_simp

/-- The original normalization is recovered by its actual scale factor. -/
theorem normalized_clock_original_return (n p t : ℕ) (hn : 0 < n) :
    ((n : ℝ) + p) / n * ((t : ℝ) / (n + p)) = (t : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n + p := by positivity
  field_simp

/-- The error bound is sharp, so it cannot be silently discarded at an endpoint. -/
theorem normalized_clock_padding_sharp (n p : ℕ) (hn : 0 < n) :
    |(n : ℝ) / n - (n : ℝ) / (n + p)| = (p : ℝ) / (n + p) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n + p := by positivity
  have he : (n : ℝ) / n - (n : ℝ) / (n + p) = (p : ℝ) / (n + p) := by
    field_simp
    <;> ring
  rw [he, abs_of_nonneg (by positivity)]

/-- Direct composition pays the total denominator change, not an invented limit. -/
theorem normalized_clock_two_paddings (n p q t : ℕ) (hn : 0 < n) (ht : t ≤ n) :
    |(t : ℝ) / n - (t : ℝ) / (n + p + q)| ≤
      ((p : ℝ) + q) / (n + p + q) := by
  simpa only [Nat.cast_add, add_assoc] using normalized_clock_padding n (p + q) t hn ht

/-- A concrete incompatible normalization: the retained old endpoint is one
half in the doubled carrier. Exact physical projection alone does not identify
this normalized readout with the original endpoint one. -/
theorem doubled_clock_control (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n + n) = 1 / 2 ∧ (n : ℝ) / n = 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · field_simp
    <;> ring
  · exact div_self (ne_of_gt hnR)

end SixBirdsBH.Limits.Refinement
