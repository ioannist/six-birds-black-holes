import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Algebraic simplification of the earned finite second-moment bound.
The actual orbit moments and the zero-count event return are separate inputs
proved by the counting modules, rather than assumptions of a probability law. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget

def varianceEnvelope (s m b : ℝ) : ℝ :=
  ((m * b / (s ^ 2 - 1)) +
    m * (m - 1) * (b ^ 2 + (s - 2) * b) / ((s ^ 2 - 1) * (s ^ 2 - 4)) -
    (m * b / (s ^ 2 - 1)) ^ 2) / (m * b / (s ^ 2 - 1)) ^ 2

/-- s=2^N, m is the internally commuting input-family size and b the actual
output-ball size. The bound charges inverse expected hits and finite size. -/
theorem variance_envelope_clean (s m b : ℝ) (hs : 2 < s)
    (hm : 0 < m) (hms : m ≤ s + 2) (hb : 0 < b) :
    varianceEnvelope s m b ≤ 2 / (m * b / (s ^ 2 - 1)) + 3 / (s ^ 2 - 4) := by
  have hs1 : 0 < s ^ 2 - 1 := by nlinarith
  have hs4 : 0 < s ^ 2 - 4 := by nlinarith
  have hsminus : 0 < s - 2 := by linarith
  have hsplus : 0 < s + 2 := by linarith
  have hremain : 0 ≤ s + 3 - m := by linarith
  have hid : 2 / (m * b / (s ^ 2 - 1)) + 3 / (s ^ 2 - 4) -
      varianceEnvelope s m b =
      (s ^ 2 - 1) * (b + (s - 2) * (s + 3 - m)) /
        (b * m * (s - 2) * (s + 2)) := by
    unfold varianceEnvelope
    field_simp [ne_of_gt hs1, ne_of_gt hs4, ne_of_gt hm, ne_of_gt hb,
      ne_of_gt hsminus, ne_of_gt hsplus]
    <;> ring
  apply sub_nonneg.mp
  rw [hid]
  exact div_nonneg
    (mul_nonneg hs1.le (add_nonneg hb.le (mul_nonneg hsminus.le hremain)))
    (by positivity)

end SixBirdsBH.Limits.OptimizedBudget
