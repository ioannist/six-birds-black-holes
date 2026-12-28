import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! Pending focused receipt. Finite dyadic lattice bound only; no source
moment or probabilistic independence is assumed or asserted here. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.UniformPurity

def dyadicWindow (m N : ℕ) : ℝ :=
  ∑ t∈Finset.range N,(1/2 : ℝ)^Nat.dist (2*t) m

theorem quarter_geometric_le (N : ℕ) :
    (∑ t∈Finset.range N,(1/4 : ℝ)^t)≤4/3 := by
  have h := geom_sum_mul_neg (1/4 : ℝ) N
  have hp : 0≤(1/4 : ℝ)^N := pow_nonneg (by norm_num) N
  nlinarith

theorem dyadic_zero (N : ℕ) :
    dyadicWindow 0 N=∑ t∈Finset.range N,(1/4 : ℝ)^t := by
  unfold dyadicWindow
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.dist_zero_right,pow_mul]
  norm_num

theorem dyadic_one_succ (N : ℕ) :
    dyadicWindow 1 (N+1)=(1/2 : ℝ)*(∑ t∈Finset.range N,(1/4 : ℝ)^t)+1/2 := by
  unfold dyadicWindow
  rw [Finset.sum_range_succ']
  try simp only [Nat.mul_zero,Nat.dist_zero_left,pow_one]
  have hs : (∑ t∈Finset.range N,(1/2 : ℝ)^Nat.dist (2*(t+1)) 1)=
      ∑ t∈Finset.range N,(1/2 : ℝ)*(1/4 : ℝ)^t := by
    apply Finset.sum_congr rfl
    intro t _
    have hd : Nat.dist (2*(t+1)) 1=2*t+1 := by unfold Nat.dist; omega
    rw [hd,pow_add,pow_mul]
    norm_num
    ring
  rw [hs,← Finset.mul_sum]

theorem dyadic_window_step (m N : ℕ) :
    dyadicWindow (m+2) (N+1)=dyadicWindow m N+(1/2 : ℝ)^(m+2) := by
  unfold dyadicWindow
  rw [Finset.sum_range_succ']
  try simp only [Nat.mul_zero,Nat.dist_zero_left]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  rw [show 2*(t+1)=2*t+2 by omega,Nat.dist_add_add_right]

/-- Finite, uniform in both the path length and integer center. The slightly
stronger correction makes induction by TWO in the center close exactly. -/
theorem dyadic_window_bound (m N : ℕ) :
    dyadicWindow m N≤5/3-(1/3 : ℝ)*(1/2 : ℝ)^m := by
  induction m using Nat.strong_induction_on generalizing N with
  | h m ih =>
    cases m with
    | zero =>
      rw [dyadic_zero]
      have h := quarter_geometric_le N
      norm_num only [pow_zero,mul_one]
      linarith
    | succ m =>
      cases m with
      | zero =>
        cases N with
        | zero => norm_num [dyadicWindow]
        | succ N =>
          rw [dyadic_one_succ]
          have h := quarter_geometric_le N
          norm_num only [pow_one]
          linarith
      | succ m =>
        cases N with
        | zero =>
          simp only [dyadicWindow,Finset.range_zero,Finset.sum_empty]
          have hp : (1/2 : ℝ)^(m+1+1)≤1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        | succ N =>
          change dyadicWindow (m+2) (N+1)≤5/3-(1/3 : ℝ)*(1/2 : ℝ)^(m+2)
          rw [dyadic_window_step]
          have h := ih m (by omega) N
          have hp : (1/2 : ℝ)^(m+2)=(1/2 : ℝ)^m/4 := by
            rw [pow_add]
            norm_num
            ring
          rw [hp]
          linarith

theorem dyadic_window_le_five_thirds (m N : ℕ) : dyadicWindow m N≤5/3 := by
  have h := dyadic_window_bound m N
  have hp : 0≤(1/2 : ℝ)^m := pow_nonneg (by norm_num) m
  linarith

#print axioms quarter_geometric_le
#print axioms dyadic_zero
#print axioms dyadic_one_succ
#print axioms dyadic_window_step
#print axioms dyadic_window_bound
#print axioms dyadic_window_le_five_thirds
end SixBirdsBH.Limits.UniformPurity
