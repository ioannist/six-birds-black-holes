import SixBirdsBH.Singularity.RetirementSlopeIntegral
import SixBirdsBH.Singularity.RetirementTubeStock

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Frozen
variable (p : Frozen) {r : ℝ}
theorem small_density :
    ∀ᶠ r in atTop, r*p.density r ≤ p.μ/1000 := by
  have hh : Tendsto (fun r : ℝ => r*p.density r) atTop (𝓝 0) := by
    have hu := p.density_limit.mul p.z_jet.value
    rw [mul_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp only [z,Pi.mul_apply]
    rw [mul_right_comm,←Real.rpow_add hx,add_neg_cancel_right,Real.rpow_one]
  exact (hh.eventually (gt_mem_nhds (show (0:ℝ)<p.μ/1000 by linarith [p.μ_pos]))).mono
    fun _ h => le_of_lt h

theorem half_slope :
    ∀ᶠ r in atTop, p.a/2*r^(-2-p.k) ≤ p.slope r := by
  have hh : Tendsto (fun r => p.charge*p.z r) atTop (𝓝 0) := by
    simpa using p.z_jet.value.const_mul p.charge
  filter_upwards [eventually_gt_atTop (0:ℝ),p.slope_bound,
    hh.eventually (gt_mem_nhds (half_pos p.lapse))] with x hx h hh'
  have hu := h.2.2.1
  have h₀ : p.charge*x^(-2-2*p.k) ≤ p.a/2*x^(-2-p.k) := by
    rw [show -2-2*p.k = -p.k+(-2-p.k) by ring,Real.rpow_add hx,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_lt hh') (Real.rpow_nonneg hx.le _)
  linarith

end Frozen

structure Wide (p : Frozen) (b : ℝ) : Prop where
  room : 4096*p.μ ≤ b
  t : Tube p b
  deep : Tube p (b/4)
  stock : p.μ/2 < p.mass b
  small : ∀ r ≥ b/4, r*p.density r ≤ p.μ/1000
  half : ∀ r ≥ b/4, p.a/2*r^(-2-p.k) ≤ p.slope r
  continuous : ContinuousOn p.slope (Ioi (b/4))
  integrable : IntegrableOn p.slope (Ioi (b/4))
  pos : ∀ r ≥ b/4, 0 < p.slope r

theorem Frozen.wide (p : Frozen) : ∀ᶠ b in atTop, Wide p b := by
  have hv : Tendsto (fun b : ℝ => b/4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (p.small_density.and p.half_slope)
  filter_upwards [eventually_ge_atTop (4096*p.μ),p.tubes,hv.eventually p.tubes,
    hv.eventually p.slope_integral,hv.eventually_ge_atTop B,
    p.mass_jet.value.eventually (lt_mem_nhds (show p.μ/2 < p.μ by linarith [p.μ_pos]))]
    with b hb ht hd hi h hs
  exact ⟨hb,ht,hd,hs,fun _ hu => (hB _ (h.trans hu)).1,
    fun _ hu => (hB _ (h.trans hu)).2,hi.2.1,hi.2.2.1,hi.2.2.2⟩

#print axioms Frozen.small_density
#print axioms Frozen.half_slope
#print axioms Frozen.wide
end SixBirdsBH.Singularity.Retirement
