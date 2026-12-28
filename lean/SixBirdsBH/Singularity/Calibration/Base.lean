import SixBirdsBH.Thermodynamics.Shells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual coordinate metric and derivative-defined connection for a regular
ingoing Schwarzschild EF patch. The classical metric is the accepted neutral
RN recognition input; new metric/geodesic and operational return proofs are
separate. Coordinate0=v,1=r,2=theta,3=phi. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Singularity.Calibration

abbrev Coord := Fin 4 → ℝ
abbrev Tensor := Matrix (Fin 4) (Fin 4) ℝ

def lapse (M r : ℝ) : ℝ := 1 - 2 * M / r

def metric (M : ℝ) (x : Coord) : Tensor :=
  ![![-lapse M (x 1), 1, 0, 0],
    ![1, 0, 0, 0],
    ![0, 0, (x 1)^2, 0],
    ![0, 0, 0, (x 1)^2 * (Real.sin (x 2))^2]]

def inverseMetric (M : ℝ) (x : Coord) : Tensor :=
  ![![0, 1, 0, 0],
    ![1, lapse M (x 1), 0, 0],
    ![0, 0, 1 / (x 1)^2, 0],
    ![0, 0, 0, 1 / ((x 1)^2 * (Real.sin (x 2))^2)]]

def regular (x : Coord) : Prop := 0 < x 1 ∧ Real.sin (x 2) ≠ 0
def trapped (M : ℝ) (x : Coord) : Prop := regular x ∧ x 1 < 2*M

def pairing (M : ℝ) (x u v : Coord) : ℝ :=
  ∑ a, ∑ b, u a * metric M x a b * v b

/-- Actual coordinate derivatives of the metric coefficients. -/
def metricPartial (M : ℝ) (x : Coord) (k a b : Fin 4) : ℝ :=
  deriv (fun z => metric M (Function.update x k z) a b) (x k)

/-- Standard Levi-Civita formula, using the actual derivative above. Its
metric compatibility, torsion-free property and regularity are proved separately. -/
def christoffel (M : ℝ) (x : Coord) (a b c : Fin 4) : ℝ :=
  (1/2 : ℝ) * ∑ d, inverseMetric M x a d *
    (metricPartial M x b d c + metricPartial M x c d b - metricPartial M x d b c)

def covariantAcceleration (M : ℝ) (x velocity acceleration : Coord) : Coord :=
  fun a => acceleration a + ∑ b, ∑ c,
    christoffel M x a b c * velocity b * velocity c

def frame (M : ℝ) (x : Coord) : Tensor :=
  ![![1, 1, 0, 0],
    ![(lapse M (x 1)-1)/2, (lapse M (x 1)+1)/2, 0, 0],
    ![0, 0, 1/(x 1), 0],
    ![0, 0, 0, 1/(x 1 * Real.sin (x 2))]]

def inverseFrame (M : ℝ) (x : Coord) : Tensor :=
  ![![(lapse M (x 1)+1)/2, -1, 0, 0],
    ![(1-lapse M (x 1))/2, 1, 0, 0],
    ![0, 0, x 1, 0],
    ![0, 0, 0, x 1 * Real.sin (x 2)]]

def minkowski : Tensor := Matrix.diagonal (fun a => if a = 0 then -1 else 1)

def point (r0 kappa v0 theta0 phi0 t : ℝ) : Coord :=
  ![v0, r0-kappa*t, theta0, phi0]

def inward (kappa : ℝ) : Coord := ![0, -kappa, 0, 0]
def killing : Coord := ![1, 0, 0, 0]

#print axioms Coord
#print axioms Tensor
#print axioms lapse
#print axioms metric
#print axioms inverseMetric
#print axioms regular
#print axioms trapped
#print axioms pairing
#print axioms metricPartial
#print axioms christoffel
#print axioms covariantAcceleration
#print axioms frame
#print axioms inverseFrame
#print axioms minkowski
#print axioms point
#print axioms inward
#print axioms killing

end SixBirdsBH.Singularity.Calibration
