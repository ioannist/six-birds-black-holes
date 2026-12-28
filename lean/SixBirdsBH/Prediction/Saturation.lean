import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace SixBirdsBH.Prediction

/-- A saturation predicate for classical (m=0) or conditioned quantum (m>0)
entropy trajectories. All values are in bits. -/
def Saturated (n m : ℕ) (s : ℕ → ℝ) (t : ℕ) : Prop :=
  (n : ℝ) - t + m - 1 ≤ s t

theorem saturated_next {n m t : ℕ} {s : ℕ → ℝ}
    (h : Saturated n m s t) (hstep : s t - 1 ≤ s (t + 1)) :
    Saturated n m s (t + 1) := by
  unfold Saturated at *
  push_cast
  linarith

/-- Once saturated, a one-bit lower step bound preserves saturation through
the last emission step. No monotonicity of entropy is assumed. -/
theorem saturated_persistent {n m start t : ℕ} {s : ℕ → ℝ}
    (hstart : Saturated n m s start)
    (hstep : ∀ j, j < n → s j - 1 ≤ s (j + 1))
    (hst : start ≤ t) (htn : t ≤ n) : Saturated n m s t := by
  induction t, hst using Nat.le_induction with
  | base => exact hstart
  | succ t hst ih =>
    exact saturated_next (ih (by omega)) (hstep t (by omega))

/-- At a saturated emission step, the unbounded Hawking successor is strictly
above the next entropy under the complementary-dimension bound. -/
theorem hawking_unclamped_wrong {n m t : ℕ} {s : ℕ → ℝ}
    (hsat : Saturated n m s t)
    (hnext : s (t + 1) ≤ (n : ℝ) - (t + 1) + m) :
    s (t + 1) < s t + 1 := by
  unfold Saturated at hsat
  linarith

/-- The actual kernel clamps its entropy coordinate to n. The additional
radiation-size bound s(t)<=t ensures that clamping cannot restore agreement. -/
theorem hawking_clamped_wrong {n m t : ℕ} {s : ℕ → ℝ}
    (ht : t < n) (hsat : Saturated n m s t)
    (hrad : s t ≤ t)
    (hnext : s (t + 1) ≤ (n : ℝ) - (t + 1) + m) :
    s (t + 1) < min (s t + 1) (n : ℝ) := by
  apply lt_min
  · exact hawking_unclamped_wrong hsat hnext
  · have htn : (t : ℝ) + 1 ≤ n := by exact_mod_cast (show t + 1 ≤ n by omega)
    unfold Saturated at hsat
    linarith

theorem saturation_tail_mismatch {n m start : ℕ} {s : ℕ → ℝ}
    (hstart : Saturated n m s start)
    (hstep : ∀ j, j < n → s j - 1 ≤ s (j + 1))
    (hrad : ∀ j, j ≤ n → s j ≤ j)
    (hbound : ∀ j, j ≤ n → s j ≤ (n : ℝ) - j + m) :
    ∀ t, start ≤ t → t < n → s (t + 1) ≠ min (s t + 1) (n : ℝ) := by
  intro t hst htn
  exact ne_of_lt (hawking_clamped_wrong htn
    (saturated_persistent hstart hstep hst (by omega))
    (hrad t (by omega)) (by simpa using hbound (t + 1) (by omega)))

theorem classical_saturation_exists {n : ℕ} {s : ℕ → ℝ}
    (hn : 0 < n) (hs : 0 ≤ s (n - 1)) :
    ∃ t, t < n ∧ Saturated n 0 s t := by
  refine ⟨n - 1, by omega, ?_⟩
  unfold Saturated
  have hnsub : (n - 1 : ℕ) + 1 = n := by omega
  have he : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast hnsub
  push_cast
  linarith

theorem quantum_saturation_exists {n m : ℕ} {s : ℕ → ℝ}
    (hend : s n = m) : ∃ t, t ≤ n ∧ Saturated n m s t := by
  refine ⟨n, le_rfl, ?_⟩
  unfold Saturated
  rw [hend]
  linarith

end SixBirdsBH.Prediction
