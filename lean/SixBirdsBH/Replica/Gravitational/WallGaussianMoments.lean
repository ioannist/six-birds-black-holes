import SixBirdsBH.Replica.Gravitational.WallGaussianPointwise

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

include h

theorem PairMarginal.linear_integrable :
    Integrable (linearField D u X) μ :=
  (integrable_const _).add (((show Integrable X μ by simpa using h.power 1).div_const D).const_mul 2)

theorem PairMarginal.centering :
    (∫ w, linearField D u X w ∂μ) = 2*u := by
  have hi : Integrable X μ := by simpa using h.power 1
  unfold linearField
  rw [integral_add (integrable_const _) ((hi.div_const D).const_mul 2),
    integral_const,integral_const_mul,integral_div,h.mean]
  simp

theorem PairMarginal.ticket_integrable :
    Integrable (ticket r D X) μ := by
  unfold ticket
  simp only [div_pow]
  exact ((integrable_const _).add ((h.power 2).div_const _)).add ((h.power 4).div_const _)

theorem PairMarginal.price :
    (∫ w, ticket r D X w ∂μ) ≤ 5*r^2 := by
  unfold ticket
  simp only [div_pow]
  rw [integral_add (f := fun w => r^2 + X w^2/D^2)
      ((integrable_const _).add ((h.power 2).div_const _))
      ((h.power 4).div_const _),
    integral_add (integrable_const _) ((h.power 2).div_const _),
    integral_div,integral_div,h.square,h.fourth,integral_const,probReal_univ,one_smul]
  have hv : 0 ≤ (v:ℝ)/D^2 := by positivity
  have hz : ((v:ℝ)/D^2)^2 ≤ r^2 := by
    nlinarith [h.variance,h.sq]
  rw [show 3*(v:ℝ)^2/D^4 = 3*((v:ℝ)/D^2)^2 by ring]
  linarith [h.variance]

#print axioms PairMarginal.linear_integrable
#print axioms PairMarginal.centering
#print axioms PairMarginal.ticket_integrable
#print axioms PairMarginal.price
end SixBirdsBH.Replica.Gravitational.WallInverse
