import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Explicit scalar rates for the growing block-volume construction. These
are analytic consumers only: actual current-prefix and source applicability
must be derived before any probability is bounded by this envelope. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget

def blockRatio : ℝ := 1099511627776 / 2327634247680

def blockFailureEnvelope (r : ℕ) : ℝ :=
  4 * blockRatio ^ r + 6 * (1 / (4 : ℝ) ^ 40) ^ r

theorem block_ratio_range : 0 ≤ blockRatio ∧ blockRatio < 1 := by
  norm_num [blockRatio]

theorem block_failure_envelope_nonneg (r : ℕ) : 0 ≤ blockFailureEnvelope r := by
  unfold blockFailureEnvelope
  positivity [block_ratio_range.1]

theorem block_failure_envelope_limit :
    Tendsto blockFailureEnvelope atTop (𝓝 0) := by
  have hfirst := tendsto_pow_atTop_nhds_zero_of_lt_one
    block_ratio_range.1 block_ratio_range.2
  have hlast : Tendsto (fun r : ℕ => (1 / (4 : ℝ) ^ 40) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [blockFailureEnvelope, mul_zero, add_zero] using
    (hfirst.const_mul 4).add (hlast.const_mul 6)

theorem two_axis_failure_envelope_limit :
    Tendsto (fun r => 2 * blockFailureEnvelope r) atTop (𝓝 0) := by
  simpa only [mul_zero] using block_failure_envelope_limit.const_mul 2

end SixBirdsBH.Limits.OptimizedBudget
