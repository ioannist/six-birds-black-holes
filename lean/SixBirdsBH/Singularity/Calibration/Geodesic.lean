import SixBirdsBH.Singularity.Calibration.Base
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual ingoing radial null affine congruence of the supplied full EF
metric. The connection is differentiated from metric coefficients, rather than
supplied as a Christoffel table. Geometry is claimed only in `regular`; the
total coordinate formula at/beyond r=0 is an algebraic expression, not a
spacetime point. No curvature, Einstein equation, inextendibility, quantum
self-carriage, or evaporation conclusion is asserted here. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Singularity.Calibration

/-- The radial column consists of constants, even under arbitrary coordinate
updates. This is the only connection calculation needed for the congruence. -/
theorem metricPartial_radial_right (M : ℝ) (x : Coord) (k a : Fin 4) :
    metricPartial M x k a 1 = 0 := by
  fin_cases a <;> simp [metricPartial, metric]

theorem metricPartial_radial_left (M : ℝ) (x : Coord) (k a : Fin 4) :
    metricPartial M x k 1 a = 0 := by
  fin_cases a <;> simp [metricPartial, metric]

/-- Actual derivative-defined Levi-Civita radial-radial coefficients vanish. -/
theorem christoffel_radial_radial (M : ℝ) (x : Coord) (a : Fin 4) :
    christoffel M x a 1 1 = 0 := by
  simp [christoffel, metricPartial_radial_right]

theorem inward_covariantAcceleration (M kappa : ℝ) (x : Coord) :
    covariantAcceleration M x (inward kappa) 0 = 0 := by
  funext a
  simp [covariantAcceleration, inward, Fin.sum_univ_four,
    christoffel_radial_radial]

theorem inward_null (M kappa : ℝ) (x : Coord) :
    pairing M x (inward kappa) (inward kappa) = 0 := by
  simp [pairing, inward, metric, Fin.sum_univ_four]

theorem killing_pairing (M : ℝ) (x w : Coord) :
    pairing M x killing w = -lapse M (x 1) * w 0 + w 1 := by
  simp [pairing, killing, metric, Fin.sum_univ_four]

/-- This independently fixes the affine scale by the stationary Killing field. -/
theorem inward_killing_normalization (M kappa : ℝ) (x : Coord) :
    -pairing M x killing (inward kappa) = kappa := by
  simp [killing_pairing, inward]

theorem point_radius (r0 kappa v0 theta0 phi0 t : ℝ) :
    point r0 kappa v0 theta0 phi0 t 1 = r0-kappa*t := by
  simp [point]

/-- Actual coordinate derivative existence, including all three constants. -/
theorem point_hasDerivAt (r0 kappa v0 theta0 phi0 t : ℝ) (a : Fin 4) :
    HasDerivAt (fun s => point r0 kappa v0 theta0 phi0 s a)
      (inward kappa a) t := by
  fin_cases a
  · simpa [point, inward] using hasDerivAt_const t v0
  · simpa [point, inward] using ((hasDerivAt_id t).const_mul kappa).const_sub r0
  · simpa [point, inward] using hasDerivAt_const t theta0
  · simpa [point, inward] using hasDerivAt_const t phi0

theorem point_deriv (r0 kappa v0 theta0 phi0 t : ℝ) (a : Fin 4) :
    deriv (fun s => point r0 kappa v0 theta0 phi0 s a) t = inward kappa a :=
  (point_hasDerivAt r0 kappa v0 theta0 phi0 t a).deriv

/-- The second derivative exists; it is not the fallback derivative value of
an undifferentiable function. -/
theorem point_second_hasDerivAt (r0 kappa v0 theta0 phi0 t : ℝ) (a : Fin 4) :
    HasDerivAt (fun s => deriv (fun u => point r0 kappa v0 theta0 phi0 u a) s)
      0 t := by
  simpa only [point_deriv] using hasDerivAt_const t (inward kappa a)

theorem point_second_deriv (r0 kappa v0 theta0 phi0 t : ℝ) (a : Fin 4) :
    deriv (fun s => deriv (fun u => point r0 kappa v0 theta0 phi0 u a) s) t = 0 :=
  (point_second_hasDerivAt r0 kappa v0 theta0 phi0 t a).deriv

/-- The affine geodesic equation evaluated on actual first and second
coordinate derivatives. Regularity is established separately below. -/
theorem point_geodesic_equation (M r0 kappa v0 theta0 phi0 t : ℝ) :
    covariantAcceleration M (point r0 kappa v0 theta0 phi0 t)
      (fun a => deriv (fun s => point r0 kappa v0 theta0 phi0 s a) t)
      (fun a => deriv (fun s => deriv
        (fun u => point r0 kappa v0 theta0 phi0 u a) s) t) = 0 := by
  have hvelocity :
      (fun a => deriv (fun s => point r0 kappa v0 theta0 phi0 s a) t) =
        inward kappa := by
    funext a
    exact point_deriv r0 kappa v0 theta0 phi0 t a
  have hacceleration :
      (fun a => deriv (fun s => deriv
        (fun u => point r0 kappa v0 theta0 phi0 u a) s) t) = 0 := by
    funext a
    exact point_second_deriv r0 kappa v0 theta0 phi0 t a
  rw [hacceleration, hvelocity]
  exact inward_covariantAcceleration M kappa _

theorem point_regular_before {r0 kappa v0 theta0 phi0 t : ℝ}
    (hk : 0 < kappa) (hs : Real.sin theta0 ≠ 0) (ht : t < r0/kappa) :
    regular (point r0 kappa v0 theta0 phi0 t) := by
  have htr : t*kappa < r0 := (lt_div_iff₀ hk).mp ht
  constructor
  · simp only [point_radius]
    nlinarith
  · simpa [point] using hs

theorem point_trapped_before {M r0 kappa v0 theta0 phi0 t : ℝ}
    (hk : 0 < kappa) (hs : Real.sin theta0 ≠ 0)
    (ht0 : 0 ≤ t) (ht : t < r0/kappa) (hr : r0 < 2*M) :
    trapped M (point r0 kappa v0 theta0 phi0 t) := by
  refine ⟨point_regular_before hk hs ht, ?_⟩
  simp only [point_radius]
  nlinarith [mul_nonneg (le_of_lt hk) ht0]

/-- Finite positive affine endpoint belongs to the algebraic zero-radius
boundary, hence is excluded from the regular spacetime patch. -/
theorem point_endpoint_not_regular {r0 kappa v0 theta0 phi0 : ℝ}
    (hk : kappa ≠ 0) : ¬ regular (point r0 kappa v0 theta0 phi0 (r0/kappa)) := by
  have he : r0-kappa*(r0/kappa) = 0 := by
    field_simp [hk] <;> ring
  simp [regular, point, he]

theorem point_not_regular_at_or_after {r0 kappa v0 theta0 phi0 t : ℝ}
    (hk : 0 < kappa) (ht : r0/kappa ≤ t) :
    ¬ regular (point r0 kappa v0 theta0 phi0 t) := by
  have htr : r0 ≤ t*kappa := (div_le_iff₀ hk).mp ht
  intro hx
  have hxpos := hx.1
  rw [point_radius] at hxpos
  nlinarith

/-- Independent spatial-to-affine clock identification for every mesh index. -/
theorem point_radius_at_mesh (r0 kappa v0 theta0 phi0 delta : ℝ) (j : ℕ)
    (hk : kappa ≠ 0) :
    point r0 kappa v0 theta0 phi0 ((j:ℝ)*delta/kappa) 1 = r0-(j:ℝ)*delta := by
  rw [point_radius]
  field_simp [hk] <;> ring

theorem point_at_mesh (r0 kappa v0 theta0 phi0 delta : ℝ) (j : ℕ)
    (hk : kappa ≠ 0) :
    point r0 kappa v0 theta0 phi0 ((j:ℝ)*delta/kappa) =
      (![v0,r0-(j:ℝ)*delta,theta0,phi0] : Coord) := by
  funext a
  fin_cases a <;> simp [point]
  field_simp [hk] <;> ring

theorem point_mesh_advance (r0 kappa v0 theta0 phi0 delta t : ℝ)
    (hk : kappa ≠ 0) :
    point r0 kappa v0 theta0 phi0 (t+delta/kappa) =
      point (r0-delta) kappa v0 theta0 phi0 t := by
  funext a
  fin_cases a <;> simp [point]
  field_simp [hk] <;> ring

/-- Full static Schwarzschild bilinear form, the Q=0 specialization of the
accepted RN source, in the same coordinate ordering. -/
def staticPairing (M : ℝ) (x u w : Coord) : ℝ :=
  -lapse M (x 1)*u 0*w 0 + u 1*w 1/lapse M (x 1) +
    (x 1)^2*u 2*w 2 + (x 1)^2*(Real.sin (x 2))^2*u 3*w 3

/-- Components under dt=dv-dr/F. This expression is used only where F≠0. -/
def efToStaticVector (M : ℝ) (x u : Coord) : Coord :=
  ![u 0-u 1/lapse M (x 1), u 1, u 2, u 3]

theorem static_to_ef_pairing (M : ℝ) (x u w : Coord)
    (hF : lapse M (x 1) ≠ 0) :
    staticPairing M x (efToStaticVector M x u) (efToStaticVector M x w) =
      pairing M x u w := by
  simp [staticPairing, efToStaticVector, pairing, metric, Fin.sum_univ_four]
  field_simp [hF] <;> ring

/-- A fixed Killing normalization with zero advanced-coordinate velocity
forces the radial velocity, without assuming an endpoint time. -/
theorem normalized_radial_velocity {M kappa : ℝ} {x w : Coord}
    (hw : w 0 = 0) (hn : -pairing M x killing w = kappa) : w 1 = -kappa := by
  rw [killing_pairing, hw] at hn
  linarith

/-- Actual coordinate derivatives for an arbitrary differentiable radial
curve with fixed advanced and angular coordinates. -/
theorem radial_curve_hasDerivAt {r : ℝ → ℝ} {t rd : ℝ}
    (hr : HasDerivAt r rd t) (v0 theta0 phi0 : ℝ) (a : Fin 4) :
    HasDerivAt (fun s => (![v0, r s, theta0, phi0] : Coord) a)
      ((![0, rd, 0, 0] : Coord) a) t := by
  fin_cases a
  · simpa using hasDerivAt_const t v0
  · simpa using hr
  · simpa using hasDerivAt_const t theta0
  · simpa using hasDerivAt_const t phi0

theorem radial_curve_radius_deriv {r : ℝ → ℝ} {M kappa v0 theta0 phi0 t : ℝ}
    (hn : -pairing M (![v0,r t,theta0,phi0] : Coord) killing
      (![0,deriv r t,0,0] : Coord) = kappa) : deriv r t = -kappa := by
  exact normalized_radial_velocity (by simp) hn

/-- On a connected open parameter interval, the normalized radial curve is
forced to have the stated affine radius law. Neither the endpoint nor the
radius law is a hypothesis. Actual physical use restricts further to r>0. -/
theorem radial_curve_radius_unique {D : Set ℝ} {r : ℝ → ℝ}
    {M r0 kappa v0 theta0 phi0 : ℝ}
    (hDo : IsOpen D) (hDc : IsPreconnected D) (h0 : 0 ∈ D)
    (hr : DifferentiableOn ℝ r D) (hr0 : r 0 = r0)
    (hn : ∀ t ∈ D, -pairing M (![v0,r t,theta0,phi0] : Coord) killing
      (![0,deriv r t,0,0] : Coord) = kappa) :
    ∀ t ∈ D, r t = r0-kappa*t := by
  have hmodel : ∀ t : ℝ, HasDerivAt (fun s : ℝ => r0-kappa*s) (-kappa) t := by
    intro t
    simpa using ((hasDerivAt_id t).const_mul kappa).const_sub r0
  have hmodelDiff : DifferentiableOn ℝ (fun t : ℝ => r0-kappa*t) D :=
    fun t _ => (hmodel t).differentiableAt.differentiableWithinAt
  exact hDo.eqOn_of_deriv_eq hDc hr hmodelDiff
    (fun t ht => (radial_curve_radius_deriv (hn t ht)).trans (hmodel t).deriv.symm)
    h0 (by simpa using hr0)

#print axioms metricPartial_radial_right
#print axioms metricPartial_radial_left
#print axioms christoffel_radial_radial
#print axioms inward_covariantAcceleration
#print axioms inward_null
#print axioms killing_pairing
#print axioms inward_killing_normalization
#print axioms point_radius
#print axioms point_hasDerivAt
#print axioms point_deriv
#print axioms point_second_hasDerivAt
#print axioms point_second_deriv
#print axioms point_geodesic_equation
#print axioms point_regular_before
#print axioms point_trapped_before
#print axioms point_endpoint_not_regular
#print axioms point_not_regular_at_or_after
#print axioms point_radius_at_mesh
#print axioms point_at_mesh
#print axioms point_mesh_advance
#print axioms staticPairing
#print axioms efToStaticVector
#print axioms static_to_ef_pairing
#print axioms normalized_radial_velocity
#print axioms radial_curve_hasDerivAt
#print axioms radial_curve_radius_deriv
#print axioms radial_curve_radius_unique

end SixBirdsBH.Singularity.Calibration
