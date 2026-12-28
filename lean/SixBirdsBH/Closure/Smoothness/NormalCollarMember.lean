import SixBirdsBH.Closure.Smoothness.NormalCollarTrapping

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

theorem pulse_bound (x : ℝ) : |pulse x| ≤ 1 := by
  by_cases hx : 1/2 ≤ |x|
  · rw [pulse_zero _ hx];norm_num
  have hh := abs_lt.mp (not_le.mp hx)
  have he : |-x-x^2/2| ≤ 1 := by rw [abs_le];constructor <;> nlinarith
  rw [pulse,abs_mul,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Real.smoothTransition.nonneg _)) (Real.smoothTransition.le_one _)).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans he)

def Subcritical (δ : ℝ) := ∀ t r, 3/8 < globalB δ t r ∧ globalB δ t r < 5/8 ∧
  39/64 < 1 - (globalB δ t r)^2

theorem positive (hd : 0 < δ) (hu : δ ≤ 1/64) : Subcritical δ := by
  intro t r
  have h : |6*δ*pulse (t/δ)*ramp ((r-1)/δ)| ≤ 6*δ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (range_ramp _).1,abs_of_pos (by positivity : 0 < 6*δ)]
    exact (mul_le_of_le_one_right (by positivity) (range_ramp _).2).trans
      (mul_le_of_le_one_right (by positivity) (pulse_bound _))
  have hh := abs_le.mp h
  have he : 3/8 < globalB δ t r ∧ globalB δ t r < 5/8 := by
    unfold globalB
    constructor <;> linarith
  exact ⟨he.1,he.2,by nlinarith [he.1,he.2]⟩

/-- After A and the derivative constants are fixed. The arbitrary
positive bound m retains all earlier small-μ requirements. -/
theorem refine_width {A m K : ℝ} (hA : 0 < A) (hm : 0 < m)
    (α β : ℝ → ℝ → ℝ)
    (metric : ∀ μ, 0 < μ → μ < m → Annulus (α μ) (β μ) K) :
    ∃ μ, 0 < μ ∧ μ < m ∧ Subcritical (μ/A) ∧ Trapping (μ/A) (α μ) (β μ) := by
  let δ := min (m/(2*A)) (min (1/64) (1/(16*(|K|+1))))
  have hd : 0 < δ := by unfold δ; positivity
  have hc : δ ≤ m/(2*A) := min_le_left _ _
  have hs : δ ≤ 1/64 := (min_le_right _ _).trans (min_le_left _ _)
  have ht : δ ≤ 1/(16*(|K|+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hr : 0 < δ*A := mul_pos hd hA
  have hu : δ*A < m := by linarith [(le_div_iff₀ (by positivity)).mp hc]
  have hw := metric _ hr hu
  have hk : 0 ≤ K := (abs_nonneg _).trans (hw.gradient 1 (by unfold place;constructor <;> norm_num)).1
  rw [abs_of_nonneg hk] at ht
  refine ⟨δ*A,hr,hu,?_⟩
  rw [mul_div_cancel_right₀ _ hA.ne']
  exact ⟨positive hd hs,trapping hw hd (by linarith) ht⟩

#print axioms pulse_bound
#print axioms positive
#print axioms refine_width
end SixBirdsBH.Closure.Smoothness.NormalCollar
