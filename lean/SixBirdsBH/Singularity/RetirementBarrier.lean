import SixBirdsBH.Singularity.RetirementChart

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

def Rising (X : ℝ → ℝ) (R : ℝ) := ∀ y ≥ R, ∀ x ≥ y, x-y ≤ X x-X y

theorem rising (hx : p.Optical X) : ∀ᶠ R in atTop, Rising X R := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (p.optical_rate hx)
  filter_upwards [eventually_ge_atTop B] with R hr
  intro y hy x hxy
  rcases hxy.eq_or_lt with he|he
  · simp [he]
  have hy₀ := hr.trans hy
  obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope X he
    (fun z hz => (hB _ (hy₀.trans hz.1)).1.continuousAt.continuousWithinAt)
    (fun z hz => (hB _ (hy₀.trans hz.1.le)).1.differentiableWithinAt)
  exact (one_le_div (sub_pos.mpr he)).mp ((hB _ (hy₀.trans hz.1.le)).2.trans_eq h)

theorem sublinear (c : ℝ) : ∀ᶠ r in atTop, 3*c*r^p.α ≤ r/2 := by
  have he := (tendsto_rpow_neg_atTop (sub_pos.mpr p.α_range.2)).const_mul (3*c)
  rw [mul_zero] at he
  filter_upwards [eventually_gt_atTop (0:ℝ),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with r hr hs
  have hh := mul_le_mul_of_nonneg_right (le_of_lt hs) hr.le
  rwa [mul_assoc,← Real.rpow_add_one hr.ne',show -(1-p.α)+1 = p.α by ring,
    one_div,mul_comm (2:ℝ)⁻¹,← div_eq_mul_inv] at hh

theorem far (hQ : Clamps Q p.q) (hv : p.Joined Q V v₀) (hx : p.Optical X) (t₀ : ℝ) :
    ∀ᶠ r in atTop, ∀ v, t₀ ≤ V v-X r → 3 < (v-v₀)/r^p.α := by
  obtain ⟨c,A,_,hc⟩ := p.advance hQ hv
  obtain ⟨d,hd⟩ := (p.rising hx).exists
  have hs : Tendsto (fun r : ℝ => v₀+3*r^p.α) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [(tendsto_rpow_atTop p.α_range.1).eventually_ge_atTop ((z-v₀)/3)]
      with r hr using by linarith
  filter_upwards [hs.eventually hc,p.sublinear c,eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop d,eventually_gt_atTop (2*(A+c*v₀+d-X d-t₀))] with r he h₀ hr h₁ h₂
  intro v ht
  apply (lt_div_iff₀ (rpow_pos_of_pos hr _)).mpr
  by_contra! h
  have hh := hv.1 (by linarith : v ≤ v₀+3*r^p.α)
  linarith only [hd d le_rfl r h₁,he,h₀,h₂,ht,hh]
end Frozen

#print axioms Frozen.rising
#print axioms Frozen.sublinear
#print axioms Frozen.far
end SixBirdsBH.Singularity.Retirement
