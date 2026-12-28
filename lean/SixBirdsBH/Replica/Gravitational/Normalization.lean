import SixBirdsBH.Dictionary.SoftMin

/-! Exact scalar normalization return from the two-branch T4 partition to
the finite normalized Gaussian purity formula. The independent Gaussian
moment evaluation and gravitational applicability are not assumed proved by
this scalar file. Dimensions r,s are positive reals here; actual dimensions
are positive integers in the gravitational source contract. -/
noncomputable section
open Real
namespace SixBirdsBH.Replica.Gravitational

def twoBranchPurity (r s : ℝ) : ℝ := 1 / r + 1 / s
def finiteNormalizedPurity (r s : ℝ) : ℝ := (r + s) / (r * s + 1)

theorem normalized_purity_factor (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    finiteNormalizedPurity r s = twoBranchPurity r s * (r * s / (r * s + 1)) := by
  unfold finiteNormalizedPurity twoBranchPurity
  field_simp
  <;> ring

theorem normalized_purity_divisor (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    finiteNormalizedPurity r s = twoBranchPurity r s / (1 + 1 / (r * s)) := by
  unfold finiteNormalizedPurity twoBranchPurity
  field_simp
  <;> ring

theorem normalized_purity_entropy (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    -log (finiteNormalizedPurity r s) =
      -log (twoBranchPurity r s) + log (1 + 1 / (r * s)) := by
  rw [normalized_purity_divisor r s hr hs]
  rw [log_div (by unfold twoBranchPurity; positivity) (by positivity)]
  ring

theorem normalization_entropy_correction_bound (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    0 ≤ log (1 + 1 / (r * s)) ∧ log (1 + 1 / (r * s)) ≤ 1 / (r * s) := by
  constructor
  · exact log_nonneg (by have := one_div_pos.mpr (mul_pos hr hs); linarith)
  · have h := log_le_sub_one_of_pos (show 0 < 1 + 1 / (r * s) by positivity)
    linarith

/-- The original T4 partition at epsilon1 has the two inverse-dimension
branches. This is a parameter identity, not a supplied gravitational law. -/
theorem original_T4_partition_return (S₀ t : ℝ) :
    Dictionary.SoftMin.partition S₀ 1 t = twoBranchPurity (exp t) (exp (S₀ - t)) := by
  simp only [Dictionary.SoftMin.partition, twoBranchPurity, div_one, one_div, ← exp_neg]

theorem original_T4_normalized_purity_return (S₀ t : ℝ) :
    finiteNormalizedPurity (exp t) (exp (S₀ - t)) =
      Dictionary.SoftMin.partition S₀ 1 t * (exp S₀ / (exp S₀ + 1)) := by
  have he : exp t * exp (S₀ - t) = exp S₀ := by
    rw [← exp_add]
    congr 1
    ring
  rw [normalized_purity_factor _ _ (exp_pos _) (exp_pos _),
    ← original_T4_partition_return, he]

theorem original_T4_normalized_entropy_return (S₀ t : ℝ) :
    -log (finiteNormalizedPurity (exp t) (exp (S₀ - t))) =
      Dictionary.SoftMin.freeEnergy S₀ 1 t + log (1 + exp (-S₀)) := by
  rw [normalized_purity_entropy _ _ (exp_pos _) (exp_pos _),
    ← original_T4_partition_return]
  rw [← exp_add, show t + (S₀ - t) = S₀ by ring]
  simp [Dictionary.SoftMin.freeEnergy, one_div, exp_neg]

#print axioms normalized_purity_factor
#print axioms normalized_purity_divisor
#print axioms normalized_purity_entropy
#print axioms normalization_entropy_correction_bound
#print axioms original_T4_partition_return
#print axioms original_T4_normalized_purity_return
#print axioms original_T4_normalized_entropy_return

end SixBirdsBH.Replica.Gravitational
