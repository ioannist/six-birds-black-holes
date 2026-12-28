import SixBirdsBH.Replica.Gravitational.WallEndpointLipschitz

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

theorem chamber_fits (lam : ℝ) : chamber lam ≤ window lam := min_le_left _ _

include hl

theorem chamber_large : wall lam < chamber lam := by
  refine lt_min (window_large hl) ?_
  unfold wall
  change bohrRawRadius lam * bohrRawWallFactor (canonicalHeatQ lam) < _
  apply mul_lt_mul_of_pos_left _ (radius_pos hl)
  simp only [bohrRawWallFactor,canonicalHeatQ,Real.log_exp,neg_neg]
  refine add_lt_add_right ((min_le_right _ _).trans_lt ?_) _
  nlinarith [sq_pos_of_pos hl]

theorem chamber_positive : 0 < chamber lam := (wall_pos hl).trans (chamber_large hl)

theorem effective_fits (hx : |x| ≤ chamber lam) :
    -(9/64) ≤ effective (bohrRawRadius lam) lam x :=
  effective_budget (radius_pos hl) hl ((le_abs_self x).trans (hx.trans (min_le_right _ _)))

def pointPrice (lam : ℝ) := 256 * (2/(bohrRawRadius lam * lam^2))

theorem pointPrice_pos : 0 < pointPrice lam := by
  have ha := radius_pos hl
  unfold pointPrice; positivity

def endpoint (lam x z : ℝ) := besselA (effective (bohrRawRadius lam) lam x) z

theorem endpoint_bound (hx : |x| ≤ chamber lam) (hz : 0 < z) :
    |endpoint lam x z| ≤ 1 :=
  besselA_size (effective_fits hl hx) hz

theorem endpoint_motion (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) (hz : 0 < z) :
    |endpoint lam x z-endpoint lam y z| ≤ pointPrice lam * |x-y| := by
  refine (besselA_move (effective_fits hl hx) (effective_fits hl hy) hz).trans_eq ?_
  rw [effective_distance (radius_pos hl) hl,pointPrice,mul_assoc]

#print axioms chamber_fits
#print axioms chamber_large
#print axioms chamber_positive
#print axioms effective_fits
#print axioms pointPrice
#print axioms pointPrice_pos
#print axioms endpoint
#print axioms endpoint_bound
#print axioms endpoint_motion
end SixBirdsBH.Replica.Gravitational.WallInverse
