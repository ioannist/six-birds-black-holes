import SixBirdsBH.Replica.Gravitational.WallWindSummable

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
/-- The order kernel of K for both real and imaginary spectral parameter.
Its first argument is the squared frequency, so the turn at zero is included. -/
def evenPhase (u t : ℝ) :=
  if 0 ≤ u then cos (2 * √u * t) else cosh (2 * √(-u) * t)

theorem phase_pos (hu : 0 ≤ u) (t : ℝ) :
    evenPhase u t = cos (2*√u*t) := if_pos hu

theorem phase_neg (hu : u ≤ 0) (t : ℝ) :
    evenPhase u t = cosh (2*√(-u)*t) := by
  rcases hu.eq_or_lt with rfl|h
  · simp [evenPhase]
  exact if_neg h.not_ge

theorem phase_size (hu : -(9/64) ≤ u) (ht : 0 ≤ t) :
    |evenPhase u t| ≤ cosh t := by
  rcases le_total 0 u with h|h
  · rw [phase_pos h]
    exact (abs_cos_le_one _).trans (one_le_cosh t)
  rw [phase_neg h,abs_of_pos (cosh_pos _),cosh_le_cosh,
    abs_of_nonneg (by positivity : 0 ≤ 2*√(-u)*t),abs_of_nonneg ht]
  have hs : √(-u) ≤ 3/8 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  exact mul_le_of_le_one_left ht (by linarith)

theorem sinh_slope (t : ℝ) : sinh t ≤ t*exp t := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-(t+t))) (exp_pos t).le
  rw [←exp_add,show -(t+t)+t = -t by ring] at he
  rw [Real.sinh_eq]
  nlinarith

theorem phase_budget (ht : 0 ≤ t) :
    2*t^2*exp (3/4*t) ≤ 256*cosh t := by
  have he : t/8 ≤ exp (t/8) := by linarith [add_one_le_exp (t/8)]
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [sq (exp _),←exp_add] at hs
  have hh := mul_le_mul_of_nonneg_right hs (exp_pos (3/4*t)).le
  rw [←exp_add,show t/8+t/8+3/4*t = t by ring] at hh
  rw [Real.cosh_eq]
  linarith [exp_pos (-t)]

#print axioms evenPhase
#print axioms phase_pos
#print axioms phase_neg
#print axioms phase_size
#print axioms sinh_slope
#print axioms phase_budget
end SixBirdsBH.Replica.Gravitational.WallInverse
