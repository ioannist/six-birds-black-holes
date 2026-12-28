import SixBirdsBH.Information.ConditionalRows

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information
variable {X Z : Type*} [Fintype X] [Fintype Z]

def weightedKL (μ : FiniteLaw X) (P Q : X → FiniteLaw Z) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (μ.mass x) * kl (P x) (Q x)

def weightedLog (μ : FiniteLaw X) (P Q : X → FiniteLaw Z) : ℝ :=
  ∑ x, μ.mass x * logSum (P x) (Q x)

theorem weighted_term_top_iff (w : ℝ) (p q : FiniteLaw Z) :
    ENNReal.ofReal w * kl p q = ∞ ↔ 0 < w ∧ ¬ SupportedBy p q := by
  rw [ENNReal.mul_eq_top]
  simp only [ENNReal.ofReal_ne_top, false_and, or_false, ENNReal.ofReal_ne_zero_iff]
  rw [← kl_ne_top_iff]
  simp

theorem weightedKL_top_iff (μ : FiniteLaw X) (P Q : X → FiniteLaw Z) :
    weightedKL μ P Q = ∞ ↔ ∃ x, 0 < μ.mass x ∧ ¬ SupportedBy (P x) (Q x) := by
  simp only [weightedKL, ENNReal.sum_eq_top, Finset.mem_univ, true_and, weighted_term_top_iff]

theorem weightedKL_ne_top_iff (μ : FiniteLaw X) (P Q : X → FiniteLaw Z) :
    weightedKL μ P Q ≠ ∞ ↔ ∀ x, 0 < μ.mass x → SupportedBy (P x) (Q x) := by
  simp only [ne_eq, weightedKL_top_iff, not_exists, not_and, not_not]

theorem weightedLog_nonneg (μ : FiniteLaw X) (P Q : X → FiniteLaw Z)
    (hs : ∀ x, 0 < μ.mass x → SupportedBy (P x) (Q x)) :
    0 ≤ weightedLog μ P Q := by
  apply Finset.sum_nonneg
  intro x _
  by_cases hx : μ.mass x = 0
  · simp [hx]
  · exact mul_nonneg (μ.nonneg x)
      (logSum_nonneg_of_supported (P x) (Q x) (hs x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))))

theorem weightedKL_eq_ofReal (μ : FiniteLaw X) (P Q : X → FiniteLaw Z)
    (hs : ∀ x, 0 < μ.mass x → SupportedBy (P x) (Q x)) :
    weightedKL μ P Q = ENNReal.ofReal (weightedLog μ P Q) := by
  unfold weightedKL weightedLog
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : μ.mass x = 0
    · simp [hx]
    · rw [kl_eq_ofReal_logSum (P x) (Q x)
        (hs x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))), ENNReal.ofReal_mul (μ.nonneg x)]
  · intro x _
    by_cases hx : μ.mass x = 0
    · simp [hx]
    · exact mul_nonneg (μ.nonneg x)
        (logSum_nonneg_of_supported (P x) (Q x)
          (hs x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))))

theorem weightedKL_eq_zero_iff (μ : FiniteLaw X) (P Q : X → FiniteLaw Z) :
    weightedKL μ P Q = 0 ↔ ∀ x, 0 < μ.mass x → P x = Q x := by
  simp only [weightedKL, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    mul_eq_zero, kl_eq_zero_iff, ENNReal.ofReal_eq_zero]
  constructor
  · intro h x hx
    exact (h x).resolve_left (not_le_of_gt hx)
  · intro h x
    by_cases hx : 0 < μ.mass x
    · exact Or.inr (h x hx)
    · exact Or.inl (le_of_not_gt hx)

end SixBirdsBH.Information
