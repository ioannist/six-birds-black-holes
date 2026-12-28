import SixBirdsBH.Singularity.RetirementSlopeIntegral
import SixBirdsBH.Singularity.RetirementSaturation

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
namespace Frozen
variable (p : Frozen) {r : ℝ}
def lapseAt := frozenStockLapse p.slope
def shield (R : ℝ) (χ loss : ℝ → ℝ) :=
  shieldedCollarLapse p.lapseAt (fun z => Real.smoothTransition (z/R-1))
    (fun _ => 0) χ loss

theorem protected_value {R : ℝ} (hR : 0 < R) (hr : r ≤ R)
    (χ loss : ℝ → ℝ) : p.shield R χ loss r = p.lapseAt r := by
  have he := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hR).mpr hr))
  simp [shield,shieldedCollarLapse,he]

theorem lapse_rate : ∀ᶠ r in atTop, HasDerivAt p.lapseAt (p.lapseAt r*p.slope r) r := by
  obtain ⟨R,_,hc,hi,_⟩ := p.slope_integral.exists
  filter_upwards [eventually_gt_atTop R] with r hr
  exact (frozen_lapse_radial_ftc_and_shielded_collar_jets R r hr p.slope hi hc
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    0 0 0 zero_lt_one (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) rfl rfl (hasDerivAt_const _ _) (hasDerivAt_const _ _)).1

theorem shared : ∀ᶠ r in atTop, ∀ R > r, ∀ χ loss : ℝ → ℝ,
    let N := p.shield R χ loss
    0 < r ∧ 0 < N r ∧ HasDerivAt N (N r*p.slope r) r ∧ deriv N r / N r = p.slope r := by
  filter_upwards [p.lapse_rate,eventually_gt_atTop (0:ℝ)] with r hr hp
  intro R hR χ loss N
  have hf : N =ᶠ[𝓝 r] p.lapseAt := by
    filter_upwards [gt_mem_nhds hR] with x hx
    exact p.protected_value (hp.trans hR) hx.le χ loss
  have hh : 0 < N r := hf.self_of_nhds.symm ▸ (Real.exp_pos _ : 0 < p.lapseAt r)
  have he : HasDerivAt N (N r*p.slope r) r := by
    rw [hf.self_of_nhds]
    exact hr.congr_of_eventuallyEq hf
  exact ⟨hp,hh,he,by rw [he.deriv,mul_div_cancel_left₀ _ hh.ne']⟩
end Frozen

#print axioms Frozen.protected_value
#print axioms Frozen.lapse_rate
#print axioms Frozen.shared
end SixBirdsBH.Singularity.Retirement
