import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-! A block-selection lower bound used by the actual optimized-support ball.
It supplies an explicit exponentially growing witness layer; it does not assume
a random-code profile, independence of corrected axes, or a decoder minimum. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget

/-- Choose b elements separately in each of r disjoint a-element blocks. -/
theorem choose_blocks_lower (a b r : ℕ) :
    (a.choose b) ^ r ≤ (a * r).choose (b * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hterm : (a * r).choose (b * r) * a.choose b ≤
        (a * r + a).choose (b * r + b) := by
      rw [Nat.add_choose_eq]
      exact Finset.single_le_sum
        (f := fun ij : ℕ × ℕ => (a * r).choose ij.1 * a.choose ij.2)
        (a := (b * r, b))
        (fun _ _ => Nat.zero_le _) (by simp)
    calc
      (a.choose b) ^ (r + 1) = (a.choose b) ^ r * a.choose b := pow_succ _ _
      _ ≤ (a * r).choose (b * r) * a.choose b := Nat.mul_le_mul_right _ ih
      _ ≤ (a * r + a).choose (b * r + b) := hterm
      _ = (a * (r + 1)).choose (b * (r + 1)) := by simp only [Nat.mul_add, Nat.mul_one]

/-- A layer with 10r radiation sites and exactly 4r of the remaining 30r
interior sites nontrivial. Every nontrivial Pauli site has three choices. -/
def blockPauliLayer (r : ℕ) : ℕ :=
  4 ^ (10 * r) * (30 * r).choose (4 * r) * 3 ^ (4 * r)

theorem block_pauli_layer_lower (r : ℕ) :
    2327634247680 ^ r ≤ blockPauliLayer r := by
  have h := choose_blocks_lower 30 4 r
  calc
    2327634247680 ^ r = (4 ^ 10) ^ r * ((30 : ℕ).choose 4) ^ r * (3 ^ 4) ^ r := by
      rw [show Nat.choose 30 4 = 27405 by decide, ← mul_pow, ← mul_pow]
      norm_num
    _ ≤ (4 ^ 10) ^ r * (30 * r).choose (4 * r) * (3 ^ 4) ^ r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = blockPauliLayer r := by simp only [blockPauliLayer, pow_mul]

/-- This witness layer grows faster than the one-axis inverse-coset cost
2^N at N=40r. The probability return must still be supplied by the moment law. -/
theorem block_growth_strict : (2 : ℕ) ^ 40 < 2327634247680 := by
  norm_num

end SixBirdsBH.Limits.OptimizedBudget
