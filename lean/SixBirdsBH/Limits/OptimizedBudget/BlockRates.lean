import SixBirdsBH.Limits.OptimizedBudget.ScalarRates
import SixBirdsBH.Limits.OptimizedBudget.VolumeReturn

/-! The explicit finite support volume pays the inverse-mean error. These
scalar inequalities will be consumed by actual original-source tail bounds. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget

theorem block_inverse_mean_rate (r : ℕ) (hr : 0 < r) (V : ℝ)
    (hV : (2327634247680 : ℝ) ^ r ≤ V) :
    2 / ((2 : ℝ) ^ (40 * r - 1) * V / ((4 : ℝ) ^ (40 * r) - 1)) ≤
      4 * blockRatio ^ r := by
  have hA : 0 < (2327634247680 : ℝ) ^ r := by positivity
  have hVp : 0 < V := hA.trans_le hV
  have hM : 0 < (2 : ℝ) ^ (40 * r - 1) := by positivity
  have hTw : (2 : ℝ) ^ (40 * r) = (2 : ℝ) ^ (40 * r - 1) * 2 := by
    conv_lhs => rw [show 40 * r = (40 * r - 1) + 1 by omega]
    rw [pow_succ]
  have hQ : (4 : ℝ) ^ (40 * r) =
      (2 : ℝ) ^ (40 * r) * (2 : ℝ) ^ (40 * r) := by
    rw [← mul_pow]
    norm_num
  have hB : (1099511627776 : ℝ) ^ r = (2 : ℝ) ^ (40 * r) := by
    rw [pow_mul]
    norm_num
  have he : 2 * (4 : ℝ) ^ (40 * r) /
      ((2 : ℝ) ^ (40 * r - 1) * (2327634247680 : ℝ) ^ r) =
      4 * blockRatio ^ r := by
    unfold blockRatio
    rw [div_pow, hB, hQ, hTw]
    field_simp [ne_of_gt hM]
    <;> ring
  calc
    _ = 2 * ((4 : ℝ) ^ (40 * r) - 1) / ((2 : ℝ) ^ (40 * r - 1) * V) :=
      div_div_eq_mul_div _ _ _
    _ ≤ 2 * (4 : ℝ) ^ (40 * r) / ((2 : ℝ) ^ (40 * r - 1) * V) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ 2 * (4 : ℝ) ^ (40 * r) /
        ((2 : ℝ) ^ (40 * r - 1) * (2327634247680 : ℝ) ^ r) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hV hM.le)
    _ = 4 * blockRatio ^ r := he

theorem finite_size_correction_le (Q : ℝ) (hQ : 8 ≤ Q) :
    3 / (Q - 4) ≤ 6 / Q := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

theorem block_finite_size_rate (r : ℕ) (hr : 0 < r) :
    3 / ((4 : ℝ) ^ (40 * r) - 4) ≤ 6 * (1 / (4 : ℝ) ^ 40) ^ r := by
  have hQ : (8 : ℝ) ≤ (4 : ℝ) ^ (40 * r) := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num)
      (show 2 ≤ 40 * r by omega)
    norm_num at h
    linarith
  have h := finite_size_correction_le ((4 : ℝ) ^ (40 * r)) hQ
  simpa only [div_pow, one_pow, pow_mul, div_eq_mul_inv, one_mul, inv_pow] using h

theorem block_volume_failure_rate (r : ℕ) (hr : 0 < r) :
    2 / ((2 : ℝ) ^ (40 * r - 1) * (volume (40 * r) (10 * r) (4 * r) : ℝ) /
      ((4 : ℝ) ^ (40 * r) - 1)) + 3 / ((4 : ℝ) ^ (40 * r) - 4) ≤
      blockFailureEnvelope r := by
  have hV : (2327634247680 : ℝ) ^ r ≤ (volume (40 * r) (10 * r) (4 * r) : ℝ) := by
    exact_mod_cast block_volume_lower r hr
  exact add_le_add (block_inverse_mean_rate r hr _ hV) (block_finite_size_rate r hr)

end SixBirdsBH.Limits.OptimizedBudget
