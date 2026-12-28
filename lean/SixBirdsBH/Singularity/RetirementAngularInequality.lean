import SixBirdsBH.Singularity.RetirementAngularInputs

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Frozen

/-- Uniform in the taper, including the moving annulus.
All six arguments are evaluated on a single radial jet. -/
theorem angular_strip {r m n l f g v z dz : ℝ} (hr : 0 < r)
    (hm : 0 ≤ m) (hc : 2*m ≤ r) (hn : 0 ≤ n) (hf : 0 ≤ f) (ht : r*f ≤ 1/12)
    (hl : 3*n ≤ 2*n-r*l) (hg : -n ≤ r^2*g)
    (hv : v ∈ Icc (3/4 : ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hd : 0 ≤ dz) (hs : r*dz ≤ z/4) :
    z*n/(2*r^2) ≤ Shield.angular r m (v*z*n) (v*(z*l+dz*n)) (z*f) (dz*f+z*g) := by
  have hnz := mul_nonneg hz.1 hn
  have hp := hz.1
  have hvp : 0 ≤ v := by linarith [hv.1]
  have hvz : v*z ≤ 1 := mul_le_one₀ hv.2 hp hz.2
  have h₁ : 2*(v*z*n)-r*(v*(z*l+dz*n)) ≥ 2*z*n := by
    have hu : 11/4*(z*n) ≤ 2*z*n-r*(z*l+dz*n) := by
      linarith [mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_right hs hn]
    linarith [mul_le_mul_of_nonneg_left hu hvp,mul_le_mul_of_nonneg_right hv.1 hnz]
  have h₂ : -(z*n)/4 ≤ 3*(z*f)*(m-r*(v*z*n)) := by
    have ht' : r*f*(v*z) ≤ 1/12 :=
      (mul_le_of_le_one_right (mul_nonneg hr.le hf) hvz).trans ht
    linarith [mul_le_mul_of_nonneg_right ht' hnz,mul_nonneg (mul_nonneg hp hf) hm]
  have h₃ : -(z*n) ≤ (1-2*m/r)*(r^2*(dz*f+z*g+(z*f)^2)) := by
    have hb : 1-2*m/r ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_iff₀ hr).mpr (by linarith)), sub_le_self _ (by positivity)⟩
    have h : -(z*n) ≤ r^2*(dz*f+z*g+(z*f)^2) := by
      linarith [mul_le_mul_of_nonneg_left hg hp,
        mul_nonneg (sq_nonneg r) (add_nonneg (mul_nonneg hd hf) (sq_nonneg (z*f)))]
    linarith [mul_le_mul_of_nonneg_left h hb.1,mul_le_mul_of_nonneg_right hb.2 hnz]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  unfold Shield.angular
  rw [show r^2*(z*n/(2*r^2))=z*n/2 by field_simp,
     show r^2*((2*(v*z*n)-r*(v*(z*l+dz*n)))/r^2+
       3/2*(z*f)*(2*m/r^2-2*(v*z*n)/r)+(1-2*m/r)*(dz*f+z*g+(z*f)^2)) =
       (2*(v*z*n)-r*(v*(z*l+dz*n)))+3*(z*f)*(m-r*(v*z*n))+
        (1-2*m/r)*(r^2*(dz*f+z*g+(z*f)^2)) by field_simp]
  linarith

end Frozen

#print axioms Frozen.angular_strip
end SixBirdsBH.Singularity.Retirement
