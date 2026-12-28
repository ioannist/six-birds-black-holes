import SixBirdsBH.Replica.Gravitational.WallEndpointRadial

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

include hl

theorem two_endpoints (hz : 0 < z) (hs : 0 < s) :
    PairLip (chamber lam) (1+pointPrice lam)
      (fun x y => endpoint lam x z * endpoint lam y s) := by
  have hp := pointPrice_pos hl
  refine ⟨by positivity,?_,?_⟩
  · intro x hx y hy
    exact (price_mul (endpoint_bound hl hx hz) (endpoint_bound hl hy hs)).trans (by linarith)
  · intro x hx y hy x' hx' y' hy'
    have h := price_diff_mul (endpoint_bound hl hx hz) (endpoint_bound hl hy' hs)
      (endpoint_motion hl hx hx' hz) (endpoint_motion hl hy hy' hs)
    exact h.trans (by linarith [abs_nonneg (x-x'),abs_nonneg (y-y')])

theorem radial_term_bound {d w : ℝ} (hd : d ∈ Ioo 0 b) (hz : 0 < z) (hw : 0 < w) :
    PairLip (chamber lam) (exp (-2*w)*(exp (-2*z)*(1+pointPrice lam)))
      (radialTerm lam b d z w) := by
  have hh := two_endpoints hl (argument_pos hd.1 hz hw)
    (argument_pos (sub_pos.mpr hd.2) hz hw)
  refine (hh.scale (exp (-(height b d*(z+w))))).enlarge ?_
  rw [abs_of_pos (exp_pos _),←mul_assoc (exp (-2*w))]
  exact mul_le_mul_of_nonneg_right (radial_drop hd hz hw) hh.nn

theorem radial_bound {d : ℝ} (hd : d ∈ Ioo 0 b) :
    PairLip (chamber lam) ((1+pointPrice lam)/4) (radial lam b d) := by
  rw [show (1+pointPrice lam)/4 = (1+pointPrice lam)/2/2 by ring]
  refine radial_average (fun z x y => ∫ w in Ioi 0, radialTerm lam b d z w x y) _
    (fun x y => radial_inner_meas lam measurable_const measurable_const measurable_id
      measurable_const measurable_const) ?_
  intro z hz
  rw [←mul_div_assoc]
  exact radial_average (radialTerm lam b d z) _
    (fun x y => radialTerm_meas lam measurable_const measurable_const measurable_const
      measurable_id measurable_const measurable_const)
    (fun w hw => radial_term_bound hl hd hz hw)

#print axioms two_endpoints
#print axioms radial_term_bound
#print axioms radial_bound
end SixBirdsBH.Replica.Gravitational.WallInverse
