import SixBirdsBH.Closure.Smoothness.Geometry
import SixBirdsBH.Singularity.Calibration.Metric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A radial E=1 timelike geodesic with an earned proper clock.
The parameter w=sqrt(2M/r) increases along the curve. Its horizon is w=1,
proper time zero. No null affine clock is substituted for a person's clock.
Units G=c=1, M>0, w>0; angular coordinates must satisfy the original regularity
condition. Field coupling, detector response and evaporation are separate.
-/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace SixBirdsBH.Closure.Smoothness.Observer
open SixBirdsBH.Singularity.Calibration

def radius (M w : ℝ) : ℝ := 2*M/w^2
def properClock (M w : ℝ) : ℝ := 4*M/3*(1-1/w^3)
def clockRate (M w : ℝ) : ℝ := 4*M/w^4

def advanced (M vH w : ℝ) : ℝ :=
  vH+4*M*(-1/(3*w^3)+1/(2*w^2)-1/w+5/6+
    Real.log (1+w)-Real.log w-Real.log 2)

def position (M vH theta phi w : ℝ) : Coord :=
  ![advanced M vH w,radius M w,theta,phi]

def velocity (w : ℝ) : Coord := ![1/(1+w),-w,0,0]
def acceleration (M w : ℝ) : Coord :=
  ![-w^4/(4*M*(1+w)^2),-w^4/(4*M),0,0]

theorem properClock_hasDerivAt {w : ℝ} (hw : w ≠ 0) (M : ℝ) :
    HasDerivAt (properClock M) (clockRate M w) w := by
  have hd := (((hasDerivAt_const w (1 : ℝ)).div
    ((hasDerivAt_id w).pow 3) (pow_ne_zero 3 hw)).const_sub 1).const_mul (4*M/3)
  convert hd using 1 <;> dsimp [properClock,clockRate] <;> field_simp <;> ring

theorem clockRate_pos {M w : ℝ} (hM : 0 < M) (hw : 0 < w) :
    0 < clockRate M w := by unfold clockRate;positivity

theorem radius_hasDerivAt {w : ℝ} (hw : w ≠ 0) (M : ℝ) :
    HasDerivAt (radius M) (clockRate M w*(-w)) w := by
  have hd := (hasDerivAt_const w (2*M)).div ((hasDerivAt_id w).pow 2) (pow_ne_zero 2 hw)
  convert hd using 1 <;> dsimp [radius,clockRate] <;> field_simp <;> ring

theorem advanced_hasDerivAt {w : ℝ} (hw : 0 < w) (M vH : ℝ) :
    HasDerivAt (advanced M vH) (clockRate M w/(1+w)) w := by
  have hn : w ≠ 0 := ne_of_gt hw
  have hp : 1+w ≠ 0 := ne_of_gt (by linarith)
  have h1 := (hasDerivAt_const w (-1 : ℝ)).div
    (((hasDerivAt_id w).pow 3).const_mul 3) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn))
  have h2 := (hasDerivAt_const w (1 : ℝ)).div
    (((hasDerivAt_id w).pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn))
  have h3 := (hasDerivAt_const w (1 : ℝ)).div (hasDerivAt_id w) hn
  have h4 := ((hasDerivAt_id w).const_add 1).log hp
  have h5 := (hasDerivAt_id w).log hn
  have hd := ((((((h1.add h2).sub h3).add_const (5/6 : ℝ)).add h4).sub h5).sub_const
    (Real.log 2)).const_mul (4*M)
  have hd' := hd.const_add vH
  convert hd' using 1 <;> dsimp [advanced,clockRate] <;> field_simp <;> ring

/-- Coordinate derivatives are scaled by the SAME proper-clock rate. -/
theorem position_hasDerivAt {w : ℝ} (hw : 0 < w)
    (M vH theta phi : ℝ) (a : Fin 4) :
    HasDerivAt (fun z => position M vH theta phi z a)
      (clockRate M w*velocity w a) w := by
  fin_cases a
  · simpa [position,velocity,div_eq_mul_inv] using advanced_hasDerivAt hw M vH
  · simpa [position,velocity] using radius_hasDerivAt (ne_of_gt hw) M
  · simpa [position,velocity] using hasDerivAt_const w theta
  · simpa [position,velocity] using hasDerivAt_const w phi

theorem velocity_hasDerivAt {M w : ℝ} (hM : M ≠ 0) (hw : 0 < w) (a : Fin 4) :
    HasDerivAt (fun z => velocity z a)
      (clockRate M w*acceleration M w a) w := by
  have hp : 1+w ≠ 0 := ne_of_gt (by linarith)
  fin_cases a
  · have hd := (hasDerivAt_const w (1 : ℝ)).div ((hasDerivAt_id w).const_add 1) hp
    convert hd using 1 <;> dsimp [velocity,acceleration,clockRate] <;> field_simp <;> ring
  · have hd := (hasDerivAt_id w).neg
    convert hd using 1 <;> dsimp [velocity,acceleration,clockRate] <;> field_simp <;> ring
  · simpa [velocity,acceleration] using hasDerivAt_const w (0 : ℝ)
  · simpa [velocity,acceleration] using hasDerivAt_const w (0 : ℝ)

theorem lapse_return {M w : ℝ} (hM : M ≠ 0) (hw : w ≠ 0) :
    lapse M (radius M w)=1-w^2 := by
  unfold lapse radius
  field_simp

/-- Metric normalization earns proper time; it is not a clock declaration. -/
theorem timelike_unit {M w : ℝ} (hM : 0 < M) (hw : 0 < w)
    (vH theta phi : ℝ) :
    pairing M (position M vH theta phi w) (velocity w) (velocity w)= -1 := by
  have hp : 1+w ≠ 0 := ne_of_gt (by linarith)
  simp [pairing,metric,position,velocity,Fin.sum_univ_four,
    lapse_return (ne_of_gt hM) (ne_of_gt hw)]
  field_simp
  <;> ring

theorem killing_energy_one {M w : ℝ} (hM : 0 < M) (hw : 0 < w)
    (vH theta phi : ℝ) :
    -pairing M (position M vH theta phi w) killing (velocity w)=1 := by
  rw [killing_pairing]
  simp [position,velocity,lapse_return (ne_of_gt hM) (ne_of_gt hw)]
  field_simp
  <;> ring

private theorem radial_time_partial (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) (d : Fin 4) :
    metricPartial M x 1 0 d=if d=0 then -(2*M/(x 1)^2) else 0 := by
  fin_cases d
  · change deriv (fun z : ℝ => -(1-2*M/z)) (x 1)= _
    have hd := ((hasDerivAt_const (x 1) (1 : ℝ)).sub
      ((hasDerivAt_const (x 1) (2*M)).div (hasDerivAt_id (x 1)) hr)).neg
    convert hd.deriv using 1 <;> simp <;> ring
  · simp [metricPartial,metric]
  · simp [metricPartial,metric]
  · simp [metricPartial,metric]

private theorem connection_cross (M : ℝ) (x : Coord) (hr : x 1 ≠ 0) (a : Fin 4) :
    christoffel M x a 0 1=if a=1 then -M/(x 1)^2 else 0 := by
  fin_cases a <;>
    simp [christoffel,metricPartial_radial_left,metricPartial_radial_right,
      radial_time_partial M x hr,metricPartial_symm,inverseMetric,Fin.sum_univ_four] <;> ring

/-- Actual derivative-defined Levi-Civita geodesic equation, across w=1.
The velocity and acceleration are already returned from the coordinate curve
and its independently normalized proper clock. -/
theorem geodesic_equation {M w : ℝ} (hM : 0 < M) (hw : 0 < w)
    (vH theta phi : ℝ) :
    covariantAcceleration M (position M vH theta phi w) (velocity w) (acceleration M w)=0 := by
  have hr : (position M vH theta phi w) 1 ≠ 0 := by
    change radius M w ≠ 0
    unfold radius
    positivity
  have hp : 1+w ≠ 0 := ne_of_gt (by linarith)
  have hM' := ne_of_gt hM
  have hw' := ne_of_gt hw
  have hc (a : Fin 4) : christoffel M (position M vH theta phi w) a 1 0 =
      if a=1 then -M/((position M vH theta phi w) 1)^2 else 0 :=
    (christoffel_torsion_free M _ a 1 0).trans (connection_cross M _ hr a)
  funext a
  fin_cases a <;>
    simp [covariantAcceleration,velocity,acceleration,Fin.sum_univ_four,
      christoffel_radial_radial,hc,connection_cross M _ hr,
      Geometry.killing_connection M _ hr] <;>
    simp [position,radius,lapse] <;>
    field_simp <;> ring

theorem horizon_return (M vH theta phi : ℝ) :
    position M vH theta phi 1=(![vH,2*M,theta,phi] : Coord) ∧
      properClock M 1=0 ∧ velocity 1=(![1/2,-1,0,0] : Coord) := by
  constructor
  · funext a
    fin_cases a <;> norm_num [position,advanced,radius] <;> ring
  · constructor <;> norm_num [properClock,velocity]

theorem position_regular {M w : ℝ} (hM : 0 < M) (hw : 0 < w)
    {theta : ℝ} (htheta : Real.sin theta ≠ 0) (vH phi : ℝ) :
    regular (position M vH theta phi w) := by
  constructor
  · change 0 < radius M w
    unfold radius
    positivity
  · simpa [position] using htheta

#print axioms radius
#print axioms properClock
#print axioms clockRate
#print axioms advanced
#print axioms position
#print axioms velocity
#print axioms acceleration
#print axioms properClock_hasDerivAt
#print axioms clockRate_pos
#print axioms radius_hasDerivAt
#print axioms advanced_hasDerivAt
#print axioms position_hasDerivAt
#print axioms velocity_hasDerivAt
#print axioms lapse_return
#print axioms timelike_unit
#print axioms killing_energy_one
#print axioms geodesic_equation
#print axioms horizon_return
#print axioms position_regular

end SixBirdsBH.Closure.Smoothness.Observer
