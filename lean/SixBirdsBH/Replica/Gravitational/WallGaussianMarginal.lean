import SixBirdsBH.Replica.PhysicalGaussianMoments
import SixBirdsBH.Replica.Gravitational.JointRowAsymptotic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open ProbabilityTheory
open scoped NNReal
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {D r u p q z : ℝ} {v : ℝ≥0} {X : W → ℝ}

/-- Conditional on the common wall variables, the field is still Gaussian.
This is a statement on each marginal, imposing no cross-edge independence. -/
structure PairMarginal (μ : Measure W) (D r u p : ℝ) (v : ℝ≥0) (X : W → ℝ) : Prop where
  dim : 0 < D
  small : r ≤ 1
  wind : |u| ≤ r
  edit : |p / D^2| ≤ r^2
  variance : (v:ℝ) / D^2 ≤ r^2
  meas : Measurable X
  law : μ.map X = gaussianReal 0 v

variable (h : PairMarginal μ D r u p v X)
include h

theorem PairMarginal.nn : 0 ≤ r := (abs_nonneg _).trans h.wind

theorem PairMarginal.power (k : ℕ) :
    Integrable (fun w => X w ^ k) μ := by
  have t := centered_gaussian_power_integrable v k
  rw [← h.law] at t
  exact t.comp_measurable h.meas

theorem PairMarginal.mean : (∫ w, X w ∂μ) = 0 := by
  have t := integral_map h.meas.aemeasurable (measurable_id.aestronglyMeasurable
    (μ := μ.map X))
  rw [h.law] at t
  simpa only [id_eq,integral_id_gaussianReal] using t.symm

theorem PairMarginal.even (k : ℕ) :
    (∫ w, X w ^ (2*k) ∂μ) = ∫ x : ℝ, x ^ (2*k) ∂gaussianReal 0 v := by
  rw [← h.law]
  exact (integral_map h.meas.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x^(2*k)) (μ.map X) by fun_prop)).symm

theorem PairMarginal.square :
    (∫ w, X w ^ 2 ∂μ) = (v : ℝ) := by
  rw [h.even 1]
  simpa [Nat.doubleFactorial] using centered_gaussian_even_moment v 1

theorem PairMarginal.fourth :
    (∫ w, X w ^ 4 ∂μ) = 3 * (v : ℝ)^2 := by
  rw [h.even 2]
  simpa [Nat.doubleFactorial] using centered_gaussian_even_moment v 2

#print axioms PairMarginal.nn
#print axioms PairMarginal.power
#print axioms PairMarginal.mean
#print axioms PairMarginal.even
#print axioms PairMarginal.square
#print axioms PairMarginal.fourth
end SixBirdsBH.Replica.Gravitational.WallInverse
