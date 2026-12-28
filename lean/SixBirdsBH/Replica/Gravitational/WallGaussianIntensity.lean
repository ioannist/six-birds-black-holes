import SixBirdsBH.Replica.Gravitational.WallGaussianMarginal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open ProbabilityTheory
open scoped NNReal
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {D r u p q z : ℝ} {v : ℝ≥0} {X : W → ℝ}

variable (h : PairMarginal μ D r u p v X)

/-- The actual square, with both half powers still present. -/
def squareField (D u p : ℝ) (v : ℝ≥0) (X : W → ℝ) (w : W) : ℝ :=
  (exp (p/(2*D^2)) * (Real.sqrt (1 + (v:ℝ)/D^2))⁻¹ * (1+u+X w/D))^2

def renorm (D p : ℝ) (v : ℝ≥0) := exp (p/D^2)/(1+(v:ℝ)/D^2)

omit [MeasurableSpace W] in
theorem squareField_eq (D u p : ℝ) (v : ℝ≥0) (X : W → ℝ) (w : W) :
    squareField D u p v X w = renorm D p v * (1+u+X w/D)^2 := by
  unfold squareField renorm
  rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)*(p/(2*D^2)) = p/D^2 by ring,div_eq_mul_inv (exp _)]

include h

theorem PairMarginal.sq : r^2 ≤ 1 := by nlinarith [h.nn,h.small]
omit [IsProbabilityMeasure μ] in
theorem PairMarginal.winding : u^2 ≤ r^2 := sq_le_sq' (abs_le.mp h.wind).1 (abs_le.mp h.wind).2

theorem PairMarginal.renormalization : |renorm D p v - 1| ≤ 3*r^2 := by
  have hn : 0 ≤ (v:ℝ)/D^2 := by positivity
  have hp := Real.abs_exp_sub_one_le (h.edit.trans h.sq)
  have he := hp.trans (mul_le_mul_of_nonneg_left h.edit (by norm_num))
  unfold renorm
  rw [abs_le]
  have h1 := (abs_le.mp he).1
  have h2 := (abs_le.mp he).2
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [h.variance,mul_nonneg (sq_nonneg r) hn]
  · rw [_root_.sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg r) hn]

theorem PairMarginal.linear_price (z : ℝ) :
    |renorm D p v * (1+u+z)^2 - (1+2*u+2*z)| ≤ 20 * (r^2 + z^2) := by
  have hu := h.winding
  have hr := h.sq
  have h1 : (u+z)^2 ≤ 2*(r^2+z^2) := by nlinarith [sq_nonneg (u-z)]
  have h2 : (1+u+z)^2 ≤ 6 + 4*z^2 := by nlinarith [sq_nonneg (1-u-z)]
  rw [show renorm D p v * (1+u+z)^2 - (1+2*u+2*z) =
    (renorm D p v - 1)*(1+u+z)^2 + (u+z)^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg (1+u+z)),abs_of_nonneg (sq_nonneg (u+z))]
  have h3 := mul_le_mul h.renormalization h2 (sq_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg z)]

#print axioms squareField_eq
#print axioms PairMarginal.sq
#print axioms PairMarginal.winding
#print axioms PairMarginal.renormalization
#print axioms PairMarginal.linear_price
end SixBirdsBH.Replica.Gravitational.WallInverse
