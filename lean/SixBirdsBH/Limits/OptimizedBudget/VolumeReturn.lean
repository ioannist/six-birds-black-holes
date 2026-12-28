import SixBirdsBH.Limits.OptimizedBudget.Ball
import SixBirdsBH.Limits.OptimizedBudget.BlockVolume

/-! The explicit witness layer is included in the actual NONZERO support ball.
The zero label is removed once; the proof pays that subtraction with the
separate zero-weight layer and does not accidentally remove a witness. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget

theorem block_layer_le_volume (r : ℕ) (hr : 0 < r) :
    blockPauliLayer r ≤ volume (40 * r) (10 * r) (4 * r) := by
  let f : ℕ → ℕ := fun j => (30 * r).choose j * 3 ^ j
  have hne : (0 : ℕ) ≠ 4 * r := by omega
  have hsub : ({0, 4 * r} : Finset ℕ) ⊆ Finset.range (4 * r + 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [Finset.mem_range]
    omega
  have hsum : f (4 * r) + 1 ≤ ∑ j ∈ Finset.range (4 * r + 1), f j := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
      (fun _ _ _ => Nat.zero_le _)
    simpa [f, hne, add_comm] using h
  have hpow : 1 ≤ (4 : ℕ) ^ (10 * r) := Nat.one_le_pow _ _ (by decide)
  have hmul := Nat.mul_le_mul_left (4 ^ (10 * r)) hsum
  rw [Nat.mul_add, Nat.mul_one] at hmul
  unfold volume
  rw [show 40 * r - 10 * r = 30 * r by omega]
  change blockPauliLayer r ≤ 4 ^ (10 * r) * (∑ j ∈ Finset.range (4 * r + 1), f j) - 1
  have hfinal : 4 ^ (10 * r) * f (4 * r) ≤
      4 ^ (10 * r) * (∑ j ∈ Finset.range (4 * r + 1), f j) - 1 := by omega
  simpa only [blockPauliLayer, f, Nat.mul_assoc] using hfinal

theorem block_volume_lower (r : ℕ) (hr : 0 < r) :
    2327634247680 ^ r ≤ volume (40 * r) (10 * r) (4 * r) :=
  (block_pauli_layer_lower r).trans (block_layer_le_volume r hr)

end SixBirdsBH.Limits.OptimizedBudget
