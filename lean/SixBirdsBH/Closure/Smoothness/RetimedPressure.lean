import SixBirdsBH.Closure.Smoothness.RetimedCollar

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

/-- Combined pressure in (1953) on the settled fixed-lapse strip. -/
def angular (r m n l f g : ℝ) :=
  (2*n-r*l)/r^2 + 3/2*f*(2*m/r^2 - 2*n/r) + (1-2*m/r)*(g+f^2)
def shifted (r m n l f g z w v t d : ℝ) :=
  angular r (mass m z t d) (radial m n z w t d) (twice m n l z w v t d) f g

theorem affine (r m n l f g z w v t d : ℝ) :
    shifted r m n l f g z w v t d =
      angular r m n l f g + d*(shifted r m n l f g z w v t 1 - angular r m n l f g) := by
  unfold shifted angular mass radial twice
  ring

/-- All three physical weights at once. The date affects the radius
only through the actual switch and its loss coefficient. -/
theorem radial_rows {B f r m z t d : ℝ} (hb : B ∈ Ioc (0:ℝ) 2)
    (hf : 0 < f) (hr : 0 < r) (hm : 0 < m) (hc : 0 < 1-2*m/r)
    (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : d ∈ Icc (0:ℝ) (1/4)) {J : ℝ} (hj : 0 ≤ J) :
    0 < 2*f/r ∧
    (1-2*m/r)^2*f/(2*r) + J/r^2 ≤
      (1-2*mass m z t d/r)^2*f/(2*r) + 2*J/(B*r^2) := by
  have hh := (signs hm hz ht (a:=0) le_rfl hd (b:=1) zero_lt_one).2.1
  have he := div_le_div_of_nonneg_right (show 2*mass m z t d ≤ 2*m by linarith) hr.le
  refine ⟨by positivity, add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (by linarith) _) hf.le)
    (by positivity)) ?_⟩
  have hx := hb.1
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ J*r^2 by positivity)]

end Shield

#print axioms Shield.affine
#print axioms Shield.radial_rows
end SixBirdsBH.Closure.Smoothness.NarrowStation
