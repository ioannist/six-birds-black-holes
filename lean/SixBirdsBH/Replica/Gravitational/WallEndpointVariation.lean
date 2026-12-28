import SixBirdsBH.Replica.Gravitational.WallEndpointEven

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
theorem difference_squares (hu : 0 ≤ u) (hv : 0 ≤ v) (t : ℝ) :
    |(√u+√v)*t| * |(√u-√v)*t| = |u-v| * t^2 := by
  rw [←abs_mul,show (√u+√v)*t*((√u-√v)*t) = ((√u)^2-(√v)^2)*t^2 by ring,
    Real.sq_sqrt hu,Real.sq_sqrt hv,abs_mul,abs_of_nonneg (sq_nonneg t)]

theorem cosine_turn (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    |evenPhase u t - evenPhase v t| ≤ (256*cosh t)*|u-v| := by
  rw [phase_pos hu,phase_pos hv,Real.cos_sub_cos,
    show (2*√u*t+2*√v*t)/2 = (√u+√v)*t by ring,
    show (2*√u*t-2*√v*t)/2 = (√u-√v)*t by ring,
    mul_assoc,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul]
  have h : 2*t^2 ≤ 256*cosh t :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))).trans
      (phase_budget ht)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs
    (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [difference_squares hu hv,mul_left_comm,mul_comm (256*cosh t)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem hyperbolic_delta (x y : ℝ) :
    cosh (2*x) - cosh (2*y) = 2*(sinh (x+y)*sinh (x-y)) := by
  have he := Real.cosh_add (x+y) (x-y)
  have he' := Real.cosh_sub (x+y) (x-y)
  rw [show x+y+(x-y) = 2*x by ring] at he
  rw [show x+y-(x-y) = 2*y by ring] at he'
  linarith

theorem hyperbolic_turn (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 9/64) (hv' : v ≤ 9/64) (ht : 0 ≤ t) :
    |cosh (2*√u*t)-cosh (2*√v*t)| ≤ (256*cosh t)*|u-v| := by
  have ha := Real.sqrt_le_iff.mpr (show 0 ≤ (3:ℝ)/8 ∧ u ≤ (3/8:ℝ)^2 from
    ⟨by norm_num,by linarith⟩)
  have hb : √v ≤ 3/8 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  let x := (√u+√v)*t
  let y := (√u-√v)*t
  have hx : |x|+|y| ≤ 3/4*t := by
    unfold x y
    rw [abs_of_nonneg (by positivity : 0 ≤ (√u+√v)*t),
      abs_mul,abs_of_nonneg ht,←add_mul]
    apply mul_le_mul_of_nonneg_right _ ht
    rcases le_total (√v) (√u) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
  rw [mul_assoc,mul_assoc (2:ℝ) (√v),hyperbolic_delta,←add_mul,←sub_mul,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,Real.abs_sinh,Real.abs_sinh]
  have h := mul_le_mul (sinh_slope |x|) (sinh_slope |y|)
    (Real.sinh_nonneg_iff.mpr (abs_nonneg _)) (by positivity)
  rw [mul_mul_mul_comm,←Real.exp_add] at h
  refine (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold x y
  rw [difference_squares hu hv]
  exact le_trans (le_of_eq (by ring : 2 * (|u-v| * t^2*exp (3/4*t)) =
    2*t^2*exp (3/4*t)*|u-v|)) (mul_le_mul_of_nonneg_right (phase_budget ht) (abs_nonneg _))

#print axioms difference_squares
#print axioms cosine_turn
#print axioms hyperbolic_delta
#print axioms hyperbolic_turn
end SixBirdsBH.Replica.Gravitational.WallInverse
