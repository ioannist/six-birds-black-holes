import SixBirdsBH.Limits.Refinement.Law
import SixBirdsBH.Limits.Refinement.Scale

/-! Returns to the original normalized clock for any actual finite clock law.
In particular the law may be a proved collapse-time law, rather than an assumed
profile or the clock of an unrelated larger ensemble. -/
noncomputable section
namespace SixBirdsBH.Limits.Refinement

theorem mean_clock_padding (n p : ℕ) (hn : 0 < n)
    (μ : FiniteLaw (Fin (n + 1))) :
    |expect μ (fun t => (t.val : ℝ) / n) -
      expect μ (fun t => (t.val : ℝ) / (n + p))| ≤ (p : ℝ) / (n + p) := by
  calc
    _ = |expect μ (fun t => (t.val : ℝ) / n - (t.val : ℝ) / (n + p))| := by
      rw [expect_sub]
    _ ≤ expect μ (fun t => |(t.val : ℝ) / n - (t.val : ℝ) / (n + p)|) :=
      abs_expect_le _ _
    _ ≤ expect μ (fun _ => (p : ℝ) / (n + p)) := by
      apply expect_mono
      intro t
      exact normalized_clock_padding n p t.val hn (by omega)
    _ = (p : ℝ) / (n + p) := expect_const _ _

/-- A small failure window for the changed normalization returns to the original
target only after paying the explicit denominator error. -/
theorem clock_window_original_return (n p : ℕ) (hn : 0 < n)
    (μ : FiniteLaw (Fin (n + 1))) (center ε : ℝ) :
    eventMass μ (fun t => ε + (p : ℝ) / (n + p) < |(t.val : ℝ) / n - center|) ≤
      eventMass μ (fun t => ε < |(t.val : ℝ) / (n + p) - center|) := by
  apply eventMass_mono
  intro t ht
  have hscale := normalized_clock_padding n p t.val hn (by omega)
  have htriangle := abs_sub_le ((t.val : ℝ) / n) ((t.val : ℝ) / (n + p)) center
  linarith

end SixBirdsBH.Limits.Refinement
