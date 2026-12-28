import SixBirdsBH.Singularity.RetirementSeedIdentity

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Frozen
variable (p : Frozen) {r : ℝ}
def coeff := p.M*p.q+1
def rem (r : ℝ) := p.M*p.q/(p.X r)^2+p.z r^2*p.poly r/(p.X r^2*p.X r)
theorem coeff_pos : 0 < p.coeff := add_pos (mul_pos p.pulse p.freeze) zero_lt_one

theorem rem_limit : Tendsto p.rem atTop (𝓝 (p.M*p.q)) := by
  have hh := p.X_jet.value
  have hv := (tendsto_const_nhds (x:=p.M*p.q) (f:=atTop (α:=ℝ))).div (hh.pow 2) (by norm_num)
  have he := ((p.z_jet.value.pow 2).mul p.poly_jet.value).div
    ((hh.pow 2).mul hh) (by norm_num)
  simpa [rem] using hv.add he
theorem combined (hr : 0 < r) : p.x r+p.y r = p.rem r * r^(-1-2*p.k) := by
  rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_neg_one,← p.z_sq hr]
  unfold x y HA HD A D H rem
  ring

theorem relative : ∀ᶠ r in atTop, 0 ≤ p.x r ∧ 0 ≤ p.y r ∧
    p.x r+p.y r ≤ 1/2 ∧ p.x r+p.y r ≤ p.coeff*r^(-1-2*p.k) := by
  have h : Tendsto (fun r => p.x r+p.y r) atTop (𝓝 0) := by
    simpa using p.x_jet.value.add p.y_jet.value
  filter_upwards [p.both,p.branch,eventually_gt_atTop (0:ℝ),
    h.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    p.rem_limit.eventually (gt_mem_nhds (show p.M*p.q < p.coeff by unfold coeff; linarith))]
    with r hh hb hr hs he
  have hx := zero_lt_one.trans_le hb.1
  refine ⟨div_nonneg hh.1.le (sq_nonneg _),div_nonneg hh.2.le (by positivity),le_of_lt hs,?_⟩
  rw [p.combined hr]
  exact mul_le_mul_of_nonneg_right (le_of_lt he) (Real.rpow_nonneg hr.le _)

end Frozen

#print axioms Frozen.coeff_pos
#print axioms Frozen.rem_limit
#print axioms Frozen.combined
#print axioms Frozen.relative
end SixBirdsBH.Singularity.Retirement
