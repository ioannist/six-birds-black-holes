import SixBirdsBH.Closure.Smoothness.RetimedCone

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

variable {α R r : ℝ} {x V : ℝ → ℝ} {u v w : ℝ}

def ζ (R r : ℝ) := smoothTransition (r/R-1)

theorem low_radius (hR : 0 < R) (hr : r ≤ R) : ζ R r = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hR).mpr hr))

theorem high_radius (hR : 0 < R) (hr : 2*R ≤ r) : ζ R r = 1 :=
  smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hR).mpr hr])

theorem stationary (hR : 0 < R) (ha : 0 < α) (h : v+1 < w+2*R^α)
    (r t : ℝ) (ht : t ≤ v) : ζ R r * cut ((t-w)/r^α) = 0 := by
  rcases le_or_gt r R with hr|hr
  · rw [low_radius hR hr,zero_mul]
  have hp := Real.rpow_le_rpow hR.le hr.le ha.le
  have he : (t-w)/r^α ≤ 2 :=
    (div_le_iff₀ (Real.rpow_pos_of_pos (hR.trans hr) α)).mpr (by linarith)
  rw [low he,mul_zero]

theorem settled (hR : 0 < R) (hr : R ≤ r) (hv : Monotone V)
    (h : ∀ t ≥ R, 4 ≤ (V (u+2*x t)-w)/t^α)
    (U : ℝ) (hu : u ≤ U) :
    cut ((V (U+2*x r)-w)/r^α) = 1 := by
  apply high
  have hp := hv (add_le_add_left hu (2*x r))
  have hd := Real.rpow_pos_of_pos (hR.trans_le hr) α
  apply (le_div_iff₀ hd).mpr
  linarith [(le_div_iff₀ hd).mp (h r hr)]

end Shield

#print axioms Shield.low_radius
#print axioms Shield.high_radius
#print axioms Shield.stationary
#print axioms Shield.settled
end SixBirdsBH.Closure.Smoothness.NarrowStation
