import SixBirdsBH.SoftHair.BMS.Window

/-! Exact single-stage no-wrap range for Appendix H.2, including N = 1.
For a sum the guard is on the sum of the **stored integers**. Flooring
the sum of the two real inputs first need not give this integer. -/
namespace SixBirdsBH.SoftHair.BMS.Window

theorem centered_iff_square (j : ℕ) (a : ℤ) :
    Centered j a ↔ -(scale j : ℤ)^2 ≤ a ∧ a ≤ (scale j : ℤ)^2 := by
  unfold Centered period
  push_cast
  omega

theorem sharp_centered (j : ℕ) {x : ℝ} (hx : |x| ≤ (scale j : ℝ)) :
    Centered j ⌊(scale j : ℝ) * x⌋ := by
  have hn : (0 : ℝ) ≤ scale j := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [centered_iff_square, Int.le_floor, Int.floor_le_iff]
  push_cast
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl hn]
  · nlinarith [mul_le_mul_of_nonneg_left hu hn]

theorem sharp_error (j : ℕ) {x : ℝ} (hx : |x| ≤ (scale j : ℝ)) :
    |decode j (encode j x) - x| ≤ 1 / (scale j : ℝ) := by
  rw [encode, decode_cast _ _ (sharp_centered j hx)]
  exact floor_lattice_error j x

theorem sharp_add (j : ℕ) {x y : ℝ} (hx : |x| ≤ (scale j : ℝ))
    (hy : |y| ≤ (scale j : ℝ))
    (hs : |⌊(scale j : ℝ) * x⌋ + ⌊(scale j : ℝ) * y⌋| ≤ (scale j : ℤ)^2) :
    decode j (encode j x + encode j y) = decode j (encode j x) + decode j (encode j y) := by
  have hc := (centered_iff_square j _).mpr (abs_le.mp hs)
  unfold encode
  rw [← Int.cast_add, decode_cast _ _ hc, decode_cast _ _ (sharp_centered j hx),
      decode_cast _ _ (sharp_centered j hy), Int.cast_add, add_div]

theorem sharp_neg (j : ℕ) {x : ℝ} (hx : |x| ≤ (scale j : ℝ)) :
    decode j (-encode j x) = -decode j (encode j x) := by
  have hc := sharp_centered j hx
  have hneg : Centered j (-⌊(scale j : ℝ) * x⌋) := by
    rw [centered_iff_square] at hc ⊢
    omega
  unfold encode
  rw [← Int.cast_neg, decode_cast _ _ hneg, decode_cast _ _ hc, Int.cast_neg, neg_div]

#print axioms centered_iff_square
#print axioms sharp_centered
#print axioms sharp_error
#print axioms sharp_add
#print axioms sharp_neg

end SixBirdsBH.SoftHair.BMS.Window
