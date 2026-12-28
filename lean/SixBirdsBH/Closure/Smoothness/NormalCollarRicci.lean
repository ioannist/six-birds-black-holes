import SixBirdsBH.Closure.Smoothness.NormalCollarPower

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalCollar
open Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1000000
variable {δ r t a b u v : ℝ}

/-- Spherical diagonal of Ric/κ in the orthonormal Einstein frame.
The central value is the smooth limit at m/r = 0. -/
def ricci (ρ z : ℝ) (x : V) :=
  ρ*((1-z)/(2*(1-2*z))*(x 0)^2 + (1-3*z)/(2*(1-2*z))*(x 1)^2 +
    (x 2)^2/2 + (x 3)^2/2)

def tail (r : ℝ) := (1+Real.log (2+r^2))/(1+r^2)^2

theorem tail_pos (r : ℝ) : 0 < tail r := by
  have hh := Real.log_nonneg (by nlinarith [sq_nonneg r] : 1 ≤ 2+r^2)
  unfold tail
  positivity

theorem ricci_lb {z ρ : ℝ} (hz : z < 1/10) (hp : 0 ≤ ρ) (x : V) :
    ρ/4 * norm2 x ≤ ricci ρ z x := by
  have hd : 0 < 2*(1-2*z) := by linarith
  have ht : (1:ℝ)/4 ≤ (1-z)/(2*(1-2*z)) := (le_div_iff₀ hd).mpr (by linarith)
  have hr : (1:ℝ)/4 ≤ (1-3*z)/(2*(1-2*z)) := (le_div_iff₀ hd).mpr (by linarith)
  unfold ricci norm2
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  simp only [Fin.sum_univ_four]
  linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (x 0)),
    mul_le_mul_of_nonneg_right hr (sq_nonneg (x 1)),sq_nonneg (x 2),sq_nonneg (x 3)]

/-- Both losses are charged, on the same vector, before choosing M.
The first estimate is the pulse contribution, the second is the
tail (inside and outside the support) in the physical PDE bound. -/
theorem macro_lb {ρ z : ℝ} (hz : z < 1/10) (hp : 0 ≤ ρ)
    (loss : V → ℝ) (l₁ l₂ : ℝ) (h : ∀ x, loss x ≤ (l₁+l₂)*norm2 x)
    (hs : l₁ ≤ ρ/32) (ht : l₂ ≤ ρ/32) (x : V) :
    ρ/8 * norm2 x ≤ ricci ρ z x - loss x := by
  have hh : l₁+l₂ ≤ ρ/8 := by linarith
  linarith [ricci_lb hz hp x,h x,mul_le_mul_of_nonneg_right hh (norm2_nn x)]

/-- Use a single choice before the scale decision. -/
theorem budget {L N W : ℝ} (hl : 0 ≤ L) (hn : 0 ≤ N) (hw : 0 ≤ W) :
    ∃ A D μ₀ : ℝ, 1 < A ∧ 1 < D ∧ 0 < μ₀ ∧
      L ≤ A/32 ∧ N/D ≤ 1/32 ∧
      ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → D*μ ≤ 1 ∧ W*D*μ^2 ≤ 1/32 := by
  let D := 2+32*N
  have hd : 1 < D := by unfold D; linarith
  have hp : 0 < D := by linarith
  have hq : 0 < 32*(1+W)*D := by positivity
  refine ⟨2+32*L,D,1/(32*(1+W)*D),by linarith,hd,by positivity,by linarith,
    (div_le_iff₀ hp).mpr (by unfold D; linarith),?_⟩
  intro μ hμ hu
  have hm := (le_div_iff₀ hq).mp hu
  have h₁ : D*μ ≤ 1 := by nlinarith [show 0 ≤ W*D*μ by positivity]
  have h₂ : μ ≤ 1 := by nlinarith
  exact ⟨h₁,by nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ W*D*μ by positivity)]⟩

#print axioms tail_pos
#print axioms ricci_lb
#print axioms macro_lb
#print axioms budget
end SixBirdsBH.Closure.Smoothness.NormalCollar
