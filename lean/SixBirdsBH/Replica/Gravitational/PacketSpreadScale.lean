import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.PacketSpread
open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology Matrix BigOperators
set_option maxHeartbeats 1300000

theorem price {κ c p t x : ℝ} (hk : 1 ≤ κ) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hpk : p ≤ κ^2)
    (hx : |x - κ^(-2:ℤ)*t| ≤ c*κ^(-4:ℤ)) : |p*x| ≤ |t|+c := by
  have hk0 := zero_lt_one.trans_le hk
  have ha : p * κ^(-2:ℤ) ≤ 1 := by
    rw [show (-2:ℤ) = -↑(2:ℕ) by decide, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv,div_le_one (by positivity)]
    exact hpk
  have hb : p * κ^(-4:ℤ) ≤ 1 := by
    rw [show (-4:ℤ) = -↑(4:ℕ) by decide, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv,div_le_one (by positivity)]
    exact hpk.trans (pow_le_pow_right₀ hk (by decide : 2 ≤ 4))
  rw [abs_mul,abs_of_nonneg hp]
  calc
    _ ≤ p*(|κ^(-2:ℤ)*t| + c*κ^(-4:ℤ)) := by
      apply mul_le_mul_of_nonneg_left _ hp
      linarith [abs_sub_abs_le_abs_sub x (κ^(-2:ℤ)*t)]
    _ = (p * κ^(-2:ℤ))*|t| + (p * κ^(-4:ℤ))*c := by
      rw [abs_mul,abs_of_pos (zpow_pos hk0 _)]
      ring
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha) (mul_le_of_le_one_left hc hb)

theorem each_price (f : Fin 8 → ℝ) (i : Fin 8) :
    |f i| ≤ ∑ j : Fin 8, |f j| :=
  Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

#print axioms price
#print axioms each_price
end SixBirdsBH.Replica.Gravitational.PacketSpread
