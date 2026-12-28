import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

variable {f g : ℕ → ℝ} {a b z : ℝ}

/-- Actual number probabilities, with no truncation of the Fock space. -/
def Series (f : ℕ → ℝ) (z a : ℝ) := HasSum (fun n => f n*z^n) a
def join (f g : ℕ → ℝ) (n : ℕ) := ∑ p ∈ Finset.antidiagonal n, f p.1*g p.2

theorem joined (hf : Series f z a) (hg : Series g z b) :
    Series (join f g) z (a*b) := by
  unfold Series at *
  have hf' := hf.summable
  have hg' := hg.summable
  rw [← hf.tsum_eq,← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf'.norm hg'.norm]
  have h := (summable_sum_mul_antidiagonal_of_summable_norm' hf'.norm hf' hg'.norm hg').hasSum
  convert h using 1
  funext n
  unfold join
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [← he,pow_add]
  ring

theorem zeroth (hf : Summable f) :
    Tendsto (fun z : ℝ => ∑' n, f n*z^n) (𝓝[>] 0) (𝓝 (f 0)) := by
  have he : (∑' n : ℕ, f n*(0:ℝ)^n) = f 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  rw [← he]
  refine tendsto_tsum_of_dominated_convergence hf.norm (fun n => ?_) ?_
  · exact ((continuous_const.mul (continuous_id.pow n)).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with z hz
    intro n
    rw [norm_mul,norm_pow,Real.norm_of_nonneg hz.1.le]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hz.1.le hz.2.le)

theorem tail (hf : Series f z a) (hz : z ≠ 0) :
    Series (fun n => f (n+1)) z ((a-f 0)/z) := by
  have h := ((hasSum_nat_add_iff' 1).2 hf).div_const z
  simpa [Series,pow_succ,← mul_assoc,hz] using h

#print axioms joined
#print axioms zeroth
#print axioms tail
end SixBirdsBH.Closure.Smoothness.CompactReader
