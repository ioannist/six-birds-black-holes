import SixBirdsBH.Replica.Gravitational.WallEndpointBessel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
theorem segment_move (hu : -(9/64) ≤ u) (hv : -(9/64) ≤ v) (hz : 0 < z)
    (ht : 0 ≤ t) :
    ‖segment u z t - segment v z t‖ ≤ dominator z t * (256*|u-v|) := by
  unfold segment dominator
  rw [←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < z*exp (-(z*cosh t)))]
  exact (mul_le_mul (majorize hz t) (phase_motion hu hv ht) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem besselA_move (hu : -(9/64) ≤ u) (hv : -(9/64) ≤ v) (hz : 0 < z) :
    |besselA u z-besselA v z| ≤ 256*|u-v| := by
  rw [besselA,besselA,← integral_sub (segment_integrable hu hz) (segment_integrable hv hz),
    ←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((dominator_integral hz).1.mul_const (256*|u-v|))
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
        segment_move hu hv hz (le_of_lt ht))).trans_eq ?_
  rw [integral_mul_const,(dominator_integral hz).2,one_mul]

def effective (a lam x : ℝ) := 2*(1-x/a)/lam^2

def chamber (lam : ℝ) := min (window lam) (bohrRawRadius lam * (1+lam^2*9/128))

theorem effective_budget (ha : 0 < a) (hl : 0 < lam)
    (hx : x ≤ a*(1+lam^2*9/128)) :
    -(9/64) ≤ effective a lam x := by
  have he := (div_le_iff₀ ha).mpr (show x ≤ (1+lam^2*9/128)*a by rwa [mul_comm])
  rw [effective,le_div_iff₀ (by positivity)]
  linarith

theorem effective_distance (ha : 0 < a) (hl : 0 < lam) (x y : ℝ) :
    |effective a lam x-effective a lam y| = 2/(a*lam^2)*|x-y| := by
  rw [show effective a lam x-effective a lam y = -(2/(a*lam^2))*(x-y) by
    unfold effective; ring,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2/(a*lam^2))]

#print axioms segment_move
#print axioms besselA_move
#print axioms effective
#print axioms chamber
#print axioms effective_budget
#print axioms effective_distance
end SixBirdsBH.Replica.Gravitational.WallInverse
