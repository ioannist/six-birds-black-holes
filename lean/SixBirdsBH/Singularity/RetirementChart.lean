import SixBirdsBH.Singularity.RetirementClamp

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open MatchedHistoryCoframeAndStock
namespace Frozen
open Real
variable (p : Frozen) {r v b τ : ℝ}
variable {Q V X : ℝ → ℝ} {v₀ : ℝ}

/-- Coordinate differentials on the actual 4D metric in (1950).
The old lapse equals B₊ times the advanced Jacobian. -/
def Joined (Q V : ℝ → ℝ) (v₀ : ℝ) :=
  Monotone V ∧ ∀ᶠ b in atTop, ∀ᶠ v in atTop,
    HasDerivAt V (p.oldB Q b (v-v₀)/p.lapseAt b) v
def Optical (X : ℝ → ℝ) :=
  ∀ᶠ r in atTop, HasDerivAt X ((p.lapseAt r*(1-2*p.mass r/r))⁻¹) r

theorem advance (hQ : Clamps Q p.q) (hv : p.Joined Q V v₀) :
    ∃ c A : ℝ, 0 < c ∧ ∀ᶠ v in atTop, V v ≤ A+c*v := by
  obtain ⟨b,hb,hd⟩ := ((p.old_bound hQ).and hv.2).exists
  have hu : Tendsto (fun v => v-v₀) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z+v₀)] with v h using by linarith
  have ht := hu.eventually hb
  have he : ∀ᶠ x in atTop, HasDerivAt V (p.oldB Q b (x-v₀)/p.lapseAt b) x ∧
      p.oldB Q b (x-v₀) ≤ 1 := by
    exact hd.and ht
  obtain ⟨R,hR⟩ := eventually_atTop.mp he
  have hp : 0 < p.lapseAt b := exp_pos _
  refine ⟨1/p.lapseAt b,V R-(1/p.lapseAt b)*R,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop R] with v hr
  obtain ⟨d,hx,heq⟩ := exists_deriv_eq_slope V hr
    (fun x hx => (hR x hx.1).1.continuousAt.continuousWithinAt)
    (fun x hx => (hR x hx.1.le).1.differentiableAt.differentiableWithinAt)
  have hc := hR d hx.1.le
  have hu := div_le_div_of_nonneg_right hc.2 hp.le
  rw [← hc.1.deriv,heq,div_le_iff₀ (sub_pos.mpr hr)] at hu
  linarith

theorem optical_rate (hx : p.Optical X) :
    ∀ᶠ r in atTop, DifferentiableAt ℝ X r ∧ 1 ≤ deriv X r := by
  filter_upwards [p.tubes,p.slope_integral,hx] with r ht hs he
  have hp := ht.pos
  have hh : 0 < p.lapseAt r := exp_pos _
  have hb : p.lapseAt r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr
    (setIntegral_nonneg measurableSet_Ioi (fun _ hx => (hs.2.2.2 _ hx.le).le)))
  have hc : 0 < 1-2*p.mass r/r :=
    sub_pos.mpr ((div_lt_one hp).mpr (by linarith [ht.weak,(ht.value _ le_rfl).2,p.μ_pos]))
  have h₁ : 1-2*p.mass r/r ≤ 1 := sub_le_self _
    (div_nonneg (mul_nonneg (by norm_num) ht.stocked.le) hp.le)
  refine ⟨he.differentiableAt,?_⟩
  rw [he.deriv,← one_div,one_le_div (mul_pos hh hc)]
  exact (mul_le_of_le_one_right hh.le h₁).trans hb
end Frozen

#print axioms Frozen.advance
#print axioms Frozen.optical_rate
end SixBirdsBH.Singularity.Retirement
