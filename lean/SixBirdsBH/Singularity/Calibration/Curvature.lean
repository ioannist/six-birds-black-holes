import SixBirdsBH.Singularity.Calibration.Metric
import SixBirdsBH.Singularity.Calibration.Geodesic

/-! An actual angular curvature readout of the accepted EF metric and its
derivative-defined Levi-Civita connection. Convention:
`riemann a b c d` is the a-coordinate of R(∂c,∂d)∂b, where
R(X,Y)Z = ∇X∇Y Z - ∇Y∇X Z - ∇[X,Y] Z.
The declared scalar is the sectional curvature of the spherical angular
plane, not an assumed Kretschmann formula or all-plane curvature bound.
The derivative existence needed for its two connection derivative terms is
proved below. Geometry is restricted to the accepted regular EF patch. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Singularity.Calibration

/-- Actual one-variable coordinate derivative of the accepted connection. -/
def connectionPartial (M : ℝ) (x : Coord) (k a b c : Fin 4) : ℝ :=
  deriv (fun z => christoffel M (Function.update x k z) a b c) (x k)

/-- R(∂c,∂d)∂b = (∇c∇d-∇d∇c)∂b in a coordinate basis. -/
def riemann (M : ℝ) (x : Coord) (a b c d : Fin 4) : ℝ :=
  connectionPartial M x c a d b - connectionPartial M x d a c b +
    ∑ e, (christoffel M x a c e * christoffel M x e d b -
      christoffel M x a d e * christoffel M x e c b)

/-- Lower the output index using the actual EF metric. -/
def riemannLower (M : ℝ) (x : Coord) (a b c d : Fin 4) : ℝ :=
  ∑ e, metric M x a e * riemann M x e b c d

/-- Sectional curvature of span(∂theta,∂phi), formed from the actual
Riemann component and the actual metric Gram determinant. -/
def angularSectional (M : ℝ) (x : Coord) : ℝ :=
  riemannLower M x 2 3 2 3 /
    (metric M x 2 2 * metric M x 3 3 - metric M x 2 3 * metric M x 3 2)

/-- Earned derivatives of the theta column; no connection table is assumed. -/
theorem metricPartial_theta_column (M : ℝ) (x : Coord) (k a : Fin 4) :
    metricPartial M x k a 2 =
      if a = 2 ∧ k = 1 then 2 * x 1 else 0 := by
  fin_cases a <;> fin_cases k <;>
    simp [metricPartial, metric, deriv_pow_field]

/-- Earned derivatives of the phi column, including both nonconstant entries. -/
theorem metricPartial_phi_column (M : ℝ) (x : Coord) (k a : Fin 4) :
    metricPartial M x k a 3 =
      if a = 3 then
        if k = 1 then 2 * x 1 * (Real.sin (x 2))^2
        else if k = 2 then (x 1)^2 * (2 * Real.sin (x 2) * Real.cos (x 2))
        else 0
      else 0 := by
  fin_cases a
  · fin_cases k <;> simp [metricPartial, metric]
  · fin_cases k <;> simp [metricPartial, metric]
  · fin_cases k <;> simp [metricPartial, metric]
  · fin_cases k
    · simp [metricPartial, metric]
    · change deriv (fun z : ℝ => z^2 * (Real.sin (x 2))^2) (x 1) =
        2 * x 1 * (Real.sin (x 2))^2
      simpa using ((hasDerivAt_pow 2 (x 1)).mul_const ((Real.sin (x 2))^2)).deriv
    · change deriv (fun z : ℝ => (x 1)^2 * (Real.sin z)^2) (x 2) =
        (x 1)^2 * (2 * Real.sin (x 2) * Real.cos (x 2))
      simpa using (((Real.hasDerivAt_sin (x 2)).pow 2).const_mul ((x 1)^2)).deriv
    · simp [metricPartial, metric]

theorem metricPartial_theta_direction (M : ℝ) (x : Coord) (a b : Fin 4) :
    metricPartial M x 2 a b =
      if a = 3 ∧ b = 3 then
        (x 1)^2 * (2 * Real.sin (x 2) * Real.cos (x 2)) else 0 := by
  fin_cases a
  · fin_cases b <;> simp [metricPartial, metric]
  · fin_cases b <;> simp [metricPartial, metric]
  · fin_cases b <;> simp [metricPartial, metric]
  · fin_cases b
    · simp [metricPartial, metric]
    · simp [metricPartial, metric]
    · simp [metricPartial, metric]
    · simpa using metricPartial_phi_column M x 2 3

theorem metricPartial_phi_direction (M : ℝ) (x : Coord) (a b : Fin 4) :
    metricPartial M x 3 a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp [metricPartial, metric]

/-- These four bounded families are derived from the actual metric
derivatives. They are exactly the coefficients used by the angular component. -/
theorem christoffel_theta_theta (M : ℝ) (x : Coord) (hr : x 1 ≠ 0)
    (e : Fin 4) :
    christoffel M x 2 2 e = if e = 1 then 1 / x 1 else 0 := by
  fin_cases e <;>
    simp [christoffel, inverseMetric, Fin.sum_univ_four,
      metricPartial_theta_column, metricPartial_phi_column,
      metricPartial_theta_direction, metricPartial_phi_direction,
      metricPartial_symm] <;> field_simp [hr] <;> ring

theorem christoffel_theta_phi (M : ℝ) (x : Coord) (hr : x 1 ≠ 0)
    (e : Fin 4) :
    christoffel M x 2 3 e =
      if e = 3 then -Real.sin (x 2) * Real.cos (x 2) else 0 := by
  fin_cases e <;>
    simp [christoffel, inverseMetric, Fin.sum_univ_four,
      metricPartial_theta_column, metricPartial_phi_column,
      metricPartial_theta_direction, metricPartial_phi_direction,
      metricPartial_symm] <;> field_simp [hr] <;> ring

theorem christoffel_phi_phi (M : ℝ) (x : Coord) (hr : x 1 ≠ 0)
    (e : Fin 4) :
    christoffel M x e 3 3 =
      (![-x 1 * (Real.sin (x 2))^2,
        -lapse M (x 1) * x 1 * (Real.sin (x 2))^2,
        -Real.sin (x 2) * Real.cos (x 2), 0] : Coord) e := by
  fin_cases e <;>
    simp [christoffel, inverseMetric, Fin.sum_univ_four,
      metricPartial_theta_column, metricPartial_phi_column,
      metricPartial_theta_direction, metricPartial_phi_direction,
      metricPartial_symm] <;> field_simp [hr] <;> ring

theorem christoffel_theta_phi_output (M : ℝ) (x : Coord) (hx : regular x)
    (e : Fin 4) :
    christoffel M x e 2 3 =
      if e = 3 then Real.cos (x 2) / Real.sin (x 2) else 0 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs := hx.2
  fin_cases e <;>
    simp [christoffel, inverseMetric, Fin.sum_univ_four,
      metricPartial_theta_column, metricPartial_phi_column,
      metricPartial_theta_direction, metricPartial_phi_direction,
      metricPartial_symm] <;> field_simp [hr, hs] <;> ring

/-- Existence of the actual connection derivative in the theta term. The
coefficient equality holds along the entire theta coordinate line at r≠0. -/
theorem connection_angular_theta_hasDerivAt (M : ℝ) (x : Coord)
    (hr : x 1 ≠ 0) :
    HasDerivAt (fun z => christoffel M (Function.update x 2 z) 2 3 3)
      ((Real.sin (x 2))^2 - (Real.cos (x 2))^2) (x 2) := by
  have hfun : (fun z => christoffel M (Function.update x 2 z) 2 3 3) =
      (fun z : ℝ => -Real.sin z * Real.cos z) := by
    funext z
    have hru : (Function.update x 2 z) 1 ≠ 0 := by simpa using hr
    simpa using christoffel_theta_phi M (Function.update x 2 z) hru 3
  rw [hfun]
  convert (Real.hasDerivAt_sin (x 2)).neg.mul (Real.hasDerivAt_cos (x 2)) using 1 <;>
    simp only [Pi.neg_apply] <;> ring

/-- Existence of the actual connection derivative in the phi term. -/
theorem connection_angular_phi_hasDerivAt (M : ℝ) (x : Coord)
    (hr : x 1 ≠ 0) :
    HasDerivAt (fun z => christoffel M (Function.update x 3 z) 2 2 3)
      0 (x 3) := by
  have hfun : (fun z => christoffel M (Function.update x 3 z) 2 2 3) =
      (fun _ : ℝ => 0) := by
    funext z
    have hru : (Function.update x 3 z) 1 ≠ 0 := by simpa using hr
    simpa using christoffel_theta_theta M (Function.update x 3 z) hru 3
  rw [hfun]
  exact hasDerivAt_const (x 3) 0

theorem connectionPartial_angular_theta (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) :
    connectionPartial M x 2 2 3 3 =
      (Real.sin (x 2))^2 - (Real.cos (x 2))^2 :=
  (connection_angular_theta_hasDerivAt M x hr).deriv

theorem connectionPartial_angular_phi (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) :
    connectionPartial M x 3 2 2 3 = 0 :=
  (connection_angular_phi_hasDerivAt M x hr).deriv

/-- Direct angular Riemann component of the actual EF connection. No
curvature formula is an input hypothesis. This includes regular horizon points. -/
theorem riemann_angular (M : ℝ) (x : Coord) (hx : regular x) :
    riemann M x 2 3 2 3 = 2 * M * (Real.sin (x 2))^2 / x 1 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs := hx.2
  simp [riemann, connectionPartial_angular_theta M x hr,
    connectionPartial_angular_phi M x hr, Fin.sum_univ_four,
    christoffel_theta_theta M x hr, christoffel_theta_phi M x hr,
    christoffel_phi_phi M x hr, christoffel_theta_phi_output M x hx, lapse]
  field_simp [hr, hs] <;> ring

theorem riemannLower_angular (M : ℝ) (x : Coord) (hx : regular x) :
    riemannLower M x 2 3 2 3 = 2 * M * x 1 * (Real.sin (x 2))^2 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  simp [riemannLower, metric, Fin.sum_univ_four, riemann_angular M x hx]
  field_simp [hr] <;> ring

/-- The denominator is positive because the distinguished angular plane is
spacelike and nondegenerate on the actual regular chart. -/
theorem angular_gram_pos (M : ℝ) (x : Coord) (hx : regular x) :
    0 < metric M x 2 2 * metric M x 3 3 -
      metric M x 2 3 * metric M x 3 2 := by
  have hr2 : 0 < (x 1)^2 := sq_pos_of_pos hx.1
  have hs2 : 0 < (Real.sin (x 2))^2 := sq_pos_of_ne_zero hx.2
  simpa [metric] using mul_pos hr2 (mul_pos hr2 hs2)

/-- The declared curvature map is derived from the metric/connection,
not fitted to the radial trajectory or supplied as a target premise. -/
theorem angularSectional_eq (M : ℝ) (x : Coord) (hx : regular x) :
    angularSectional M x = 2 * M / (x 1)^3 := by
  have hr : x 1 ≠ 0 := ne_of_gt hx.1
  have hs := hx.2
  simp [angularSectional, riemannLower_angular M x hx, metric]
  field_simp [hr, hs] <;> ring

theorem angularSectional_pos {M : ℝ} {x : Coord} (hM : 0 < M) (hx : regular x) :
    0 < angularSectional M x := by
  rw [angularSectional_eq M x hx]
  exact div_pos (mul_pos (by norm_num) hM) (pow_pos hx.1 3)

/-- Exact return to the SAME accepted normalized affine congruence on its
positive-radius domain, using the previously proved chart-membership result. -/
theorem angularSectional_point {M r0 kappa v0 theta0 phi0 t : ℝ}
    (hk : 0 < kappa) (hs : Real.sin theta0 ≠ 0) (ht : t < r0/kappa) :
    angularSectional M (point r0 kappa v0 theta0 phi0 t) =
      2 * M / (r0-kappa*t)^3 := by
  rw [angularSectional_eq M _ (point_regular_before hk hs ht), point_radius]

theorem angularSectional_point_pos {M r0 kappa v0 theta0 phi0 t : ℝ}
    (hM : 0 < M) (hk : 0 < kappa) (hs : Real.sin theta0 ≠ 0)
    (ht : t < r0/kappa) :
    0 < angularSectional M (point r0 kappa v0 theta0 phi0 t) :=
  angularSectional_pos hM (point_regular_before hk hs ht)

#print axioms connectionPartial
#print axioms riemann
#print axioms riemannLower
#print axioms angularSectional
#print axioms metricPartial_theta_column
#print axioms metricPartial_phi_column
#print axioms metricPartial_theta_direction
#print axioms metricPartial_phi_direction
#print axioms christoffel_theta_theta
#print axioms christoffel_theta_phi
#print axioms christoffel_phi_phi
#print axioms christoffel_theta_phi_output
#print axioms connection_angular_theta_hasDerivAt
#print axioms connection_angular_phi_hasDerivAt
#print axioms connectionPartial_angular_theta
#print axioms connectionPartial_angular_phi
#print axioms riemann_angular
#print axioms riemannLower_angular
#print axioms angular_gram_pos
#print axioms angularSectional_eq
#print axioms angularSectional_pos
#print axioms angularSectional_point
#print axioms angularSectional_point_pos

end SixBirdsBH.Singularity.Calibration
