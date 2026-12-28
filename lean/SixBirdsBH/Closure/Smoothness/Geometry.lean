import SixBirdsBH.Singularity.Calibration.Geodesic

/-! Geometric parameters for the physical smoothness construction.
The actual accepted EF metric and derivative-defined Levi-Civita connection
fix the horizon Killing nonaffinity. Actual horizon-regular outgoing null
coordinates are then constructed. Units are G=c=hbar=1. This surface gravity
is distinct from the inward sampler's arbitrary affine normalization.
No field vacuum, smoothness threshold, detector or evaporating return is
assumed or supplied by this geometric parameter construction.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SixBirdsBH.Closure.Smoothness.Geometry

open SixBirdsBH.Singularity.Calibration

def surfaceGravity (M : ℝ) : ℝ := 1/(4*M)

theorem surfaceGravity_pos {M : ℝ} (hM : 0 < M) : 0 < surfaceGravity M := by
  unfold surfaceGravity
  positivity

theorem lapse_horizon {M : ℝ} (hM : 0 < M) : lapse M (2*M)=0 := by
  unfold lapse
  field_simp [ne_of_gt hM]
  <;> ring

private theorem time_partial (M : ℝ) (x : Coord) (a b : Fin 4) :
    metricPartial M x 0 a b=0 := by
  fin_cases a <;> fin_cases b <;> simp [metricPartial,metric,lapse]

private theorem vv_radial (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) :
    metricPartial M x 1 0 0= -(2*M/(x 1)^2) := by
  change deriv (fun z : ℝ => -(1-2*M/z)) (x 1)= _
  have hd := ((hasDerivAt_const (x 1) (1 : ℝ)).sub
    ((hasDerivAt_const (x 1) (2*M)).div (hasDerivAt_id (x 1)) hr)).neg
  convert hd.deriv using 1 <;> simp <;> ring

private theorem vv_partial (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) (k : Fin 4) :
    metricPartial M x k 0 0=if k=1 then -(2*M/(x 1)^2) else 0 := by
  fin_cases k
  · simpa only [Fin.zero_eq_one_iff,ite_false] using time_partial M x 0 0
  · simpa only [ite_true] using vv_radial M x hr
  · simp [metricPartial,metric,lapse]
  · simp [metricPartial,metric,lapse]

/-- Actual connection coefficients, derived from the original metric's
coordinate derivatives rather than a supplied surface-gravity equation. -/
theorem killing_connection (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) (a : Fin 4) :
    christoffel M x a 0 0=
      if a=0 then M/(x 1)^2 else if a=1 then lapse M (x 1)*M/(x 1)^2 else 0 := by
  fin_cases a <;>
    simp [christoffel,time_partial,vv_partial M x hr,inverseMetric,Fin.sum_univ_succ] <;> ring

/-- The chosen Killing generator is genuinely null at this regular radius. -/
theorem horizon_killing_null {M : ℝ} (hM : 0 < M) (x : Coord) (hx : x 1=2*M) :
    pairing M x killing killing=0 := by
  rw [killing_pairing,hx,lapse_horizon hM]
  simp [killing]

/-- The Killing horizon nonaffinity is earned from the same EF connection.
This fixes kappa_H=1/(4M), not the unrelated inward-null sampler parameter. -/
theorem horizon_killing_nonaffinity {M : ℝ} (hM : 0 < M)
    (x : Coord) (hx : x 1=2*M) :
    covariantAcceleration M x killing 0=surfaceGravity M • killing := by
  have hr : x 1 ≠ 0 := by rw [hx]; positivity
  funext a
  fin_cases a <;>
    simp [covariantAcceleration,killing,Fin.sum_univ_succ,killing_connection M x hr,
      hx,lapse_horizon hM,surfaceGravity] <;>
    field_simp [ne_of_gt hM] <;> ring

/-- A horizon-regular outgoing null coordinate, with its length normalization
fixed explicitly. It vanishes at r=2M and changes sign across that surface. -/
def outgoingCoordinate (M v r : ℝ) : ℝ := (2*M-r)*Real.exp ((2*r-v)/(4*M))

def ingoingCoordinate (M v : ℝ) : ℝ := Real.exp (v/(4*M))

theorem outgoing_v_derivative (M v r : ℝ) :
    HasDerivAt (fun s => outgoingCoordinate M s r)
      (-surfaceGravity M*outgoingCoordinate M v r) v := by
  have hd := ((((hasDerivAt_const v (2*r)).sub (hasDerivAt_id v)).div_const (4*M)).exp).const_mul (2*M-r)
  convert hd using 1 <;> simp [outgoingCoordinate,surfaceGravity] <;> ring

theorem outgoing_r_derivative {M : ℝ} (hM : 0 < M) (v r : ℝ) :
    HasDerivAt (fun s => outgoingCoordinate M v s)
      (-(r/(2*M))*Real.exp ((2*r-v)/(4*M))) r := by
  have ha := (hasDerivAt_const r (2*M)).sub (hasDerivAt_id r)
  have hb := ((((hasDerivAt_id r).const_mul 2).sub_const v).div_const (4*M)).exp
  convert ha.mul hb using 1 <;> simp [outgoingCoordinate]
  <;> field_simp [ne_of_gt hM] <;> ring

theorem ingoing_v_derivative (M v : ℝ) :
    HasDerivAt (ingoingCoordinate M)
      (surfaceGravity M*ingoingCoordinate M v) v := by
  convert (((hasDerivAt_id v).div_const (4*M)).exp) using 1 <;>
    simp [ingoingCoordinate,surfaceGravity] <;> ring

/-- Actual outgoing radial null characteristics preserve this coordinate;
the identity holds across the horizon, not only where the lapse is positive. -/
theorem outgoing_characteristic {M r : ℝ} (hM : 0 < M) (hr : r ≠ 0) (v : ℝ) :
    deriv (fun s => outgoingCoordinate M s r) v +
      lapse M r/2*deriv (fun s => outgoingCoordinate M v s) r=0 := by
  rw [(outgoing_v_derivative M v r).deriv,(outgoing_r_derivative hM v r).deriv]
  unfold outgoingCoordinate surfaceGravity lapse
  field_simp [ne_of_gt hM,hr]
  <;> ring

/-- The outgoing coordinate has a nonzero radial derivative at the horizon.
Its regularity has not been inferred from the singular static retarded time. -/
theorem horizon_coordinate_regular {M : ℝ} (hM : 0 < M) (v : ℝ) :
    outgoingCoordinate M v (2*M)=0 ∧
      deriv (fun r => outgoingCoordinate M v r) (2*M) ≠ 0 := by
  constructor
  · simp [outgoingCoordinate]
  · rw [(outgoing_r_derivative hM v (2*M)).deriv]
    have he := Real.exp_ne_zero ((2*(2*M)-v)/(4*M))
    have hm : (2*M)/(2*M)=(1 : ℝ) := div_self (by positivity)
    simpa only [hm,neg_one_mul,ne_eq,neg_eq_zero] using he

/-- The two-dimensional radial coordinate Jacobian is strictly positive
through the regular horizon. Both derivatives are actual `deriv` values. -/
theorem radial_jacobian_pos {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (v : ℝ) :
    0 < -(deriv (fun s => outgoingCoordinate M v s) r) * deriv (ingoingCoordinate M) v := by
  rw [(outgoing_r_derivative hM v r).deriv,(ingoing_v_derivative M v).deriv]
  have hfirst : 0 < -(-(r/(2*M))*Real.exp ((2*r-v)/(4*M))) := by
    simp only [neg_mul,neg_neg]
    positivity
  exact mul_pos hfirst (mul_pos (surfaceGravity_pos hM) (Real.exp_pos _))

/-- Dimensionless horizon mode ratio to be consumed by the actual analytic
field source. Geometry alone does not prove that a physical state has it. -/
def amplitudeRatio (M omega : ℝ) : ℝ := Real.exp (-Real.pi*omega/surfaceGravity M)

theorem amplitudeRatio_bounds {M omega : ℝ} (hM : 0 < M) (hw : 0 < omega) :
    0 < amplitudeRatio M omega ∧ amplitudeRatio M omega < 1 := by
  refine ⟨Real.exp_pos _,?_⟩
  apply Real.exp_lt_one_iff.mpr
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (surfaceGravity_pos hM)

theorem amplitudeRatio_mass {M : ℝ} (hM : 0 < M) (omega : ℝ) :
    amplitudeRatio M omega=Real.exp (-4*Real.pi*M*omega) := by
  unfold amplitudeRatio surfaceGravity
  congr 1
  field_simp [ne_of_gt hM]
  <;> ring

theorem amplitudeRatio_thermal_square (M omega : ℝ) :
    (amplitudeRatio M omega)^2=Real.exp (-(2*Real.pi*omega)/surfaceGravity M) := by
  unfold amplitudeRatio
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

#print axioms surfaceGravity
#print axioms surfaceGravity_pos
#print axioms lapse_horizon
#print axioms killing_connection
#print axioms horizon_killing_null
#print axioms horizon_killing_nonaffinity
#print axioms outgoingCoordinate
#print axioms ingoingCoordinate
#print axioms outgoing_v_derivative
#print axioms outgoing_r_derivative
#print axioms ingoing_v_derivative
#print axioms outgoing_characteristic
#print axioms horizon_coordinate_regular
#print axioms radial_jacobian_pos
#print axioms amplitudeRatio
#print axioms amplitudeRatio_bounds
#print axioms amplitudeRatio_mass
#print axioms amplitudeRatio_thermal_square

end SixBirdsBH.Closure.Smoothness.Geometry
