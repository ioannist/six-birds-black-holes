import SixBirdsBH.Replica.Gravitational.WallGaussianIntensity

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

variable {Y : W → ℝ} {a : ℝ≥0} {s : ℝ}
  (k : PairMarginal μ D r s q a Y)

def ticket (r D : ℝ) (X : W → ℝ) (w : W) := r^2 + (X w/D)^2 + (X w/D)^4
def linearField (D u : ℝ) (X : W → ℝ) (w : W) := 2*u + 2*(X w/D)

include h

theorem PairMarginal.residual (w : W) :
    |squareField D u p v X w - (1 + linearField D u X w)| ≤ 20 * ticket r D X w := by
  rw [squareField_eq,linearField,← add_assoc]
  unfold ticket
  exact (h.linear_price (X w/D)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))

theorem PairMarginal.deviation (w : W) :
    (squareField D u p v X w - 1)^2 ≤ 1700*ticket r D X w := by
  rw [squareField_eq,ticket]
  set z := X w/D
  set F := renorm D p v * (1+u+z)^2
  have hp : |F - (1+2*u+2*z)| ≤ 20 * (r^2 + z^2) := h.linear_price z
  have hp2 := sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2
  have hh : (2*u+2*z)^2 ≤ 8*(r^2+z^2) := by nlinarith [h.winding,sq_nonneg (u-z)]
  have he : (F-1)^2 ≤ 2*(20*(r^2+z^2))^2 + 2*(8*(r^2+z^2)) := by
    nlinarith [sq_nonneg ((F-(1+2*u+2*z))-(2*u+2*z))]
  have hl : (r^2+z^2)^2 ≤ 2*(r^2+z^4) := by
    nlinarith [sq_nonneg (r^2-z^2),mul_le_mul_of_nonneg_right h.sq (sq_nonneg r)]
  linarith [sq_nonneg r,sq_nonneg z,show 0 ≤ z^4 by positivity]

include k in
theorem PairMarginal.joint (w : W) :
    |squareField D u p v X w * squareField D s q a Y w -
      (1 + linearField D u X w + linearField D s Y w)| ≤
      870*(ticket r D X w + ticket r D Y w) := by
  have hx := abs_le.mp (h.residual w)
  have hy := abs_le.mp (k.residual w)
  have h2 := h.deviation w
  have k2 := k.deviation w
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg ((squareField D u p v X w - 1) + (squareField D s q a Y w - 1))]
  · nlinarith [sq_nonneg ((squareField D u p v X w - 1) - (squareField D s q a Y w - 1))]

#print axioms PairMarginal.residual
#print axioms PairMarginal.deviation
#print axioms PairMarginal.joint
end SixBirdsBH.Replica.Gravitational.WallInverse
