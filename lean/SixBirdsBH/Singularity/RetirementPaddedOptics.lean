import SixBirdsBH.Singularity.RetirementBarrier
import SixBirdsBH.Closure.Smoothness.RetimedCommonRate

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
open MatchedHistoryCoframeAndStock Real
namespace Frozen
variable (p : Frozen) {Q V X : ℝ → ℝ} {v₀ : ℝ}

/-- The right inverse is used only through its graph V(v)=u+2X(r).
    The forward chart can have a nontrivial asymptotic affine scale. -/
theorem inverse_margin (hQ : Clamps Q p.q) (hv : p.Joined Q V v₀) (hx : p.Optical X)
    (umin : ℝ) :
    ∀ᶠ r in atTop, ∀ v, umin+2*X r ≤ V v → 4 ≤ (v-v₀)/r^p.α := by
  obtain ⟨c,A,_,hc⟩ := p.advance hQ hv
  obtain ⟨d,hd⟩ := (p.rising hx).exists
  have hs : Tendsto (fun r : ℝ => v₀+4*r^p.α) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [(tendsto_rpow_atTop p.α_range.1).eventually_ge_atTop ((z-v₀)/4)]
      with r hr using by linarith
  filter_upwards [hs.eventually hc,p.sublinear (4*c/3),eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop d,eventually_gt_atTop (A+c*v₀+2*d-2*X d-umin)]
    with r he h₀ hr h₁ h₂
  intro v ht
  apply (le_div_iff₀ (rpow_pos_of_pos hr _)).mpr
  by_contra! h
  have hh := hv.1 (by linarith : v ≤ v₀+4*r^p.α)
  linarith only [hd d le_rfl r h₁,he,h₀,h₂,ht,hh,hr]

theorem padded (hQ : Clamps Q p.q) (hv : p.Joined Q V v₀) (hx : p.Optical X)
    (umin vmax L : ℝ) :
    ∀ᶠ R in atTop, L < R ∧ 0 < R ∧ vmax+1 < v₀+2*R^p.α ∧
      (∀ r v, v ≤ vmax → Shield.ζ R r * cut ((v-v₀)/r^p.α) = 0) ∧
      (∀ r ≥ R, ∀ u ≥ umin, ∀ v, V v = u+2*X r →
        4 ≤ (v-v₀)/r^p.α ∧ cut ((v-v₀)/r^p.α) = 1) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (p.inverse_margin hQ hv hx umin)
  filter_upwards [eventually_gt_atTop L,eventually_gt_atTop 0,eventually_ge_atTop B,
    (tendsto_rpow_atTop p.α_range.1).eventually_gt_atTop (vmax-v₀+1)] with R hL hR hb hg
  have ha := p.α_range.1
  have hs : vmax+1 < v₀+2*R^p.α := by linarith [Real.rpow_pos_of_pos hR p.α]
  refine ⟨hL,hR,hs,Shield.stationary hR ha hs,?_⟩
  intro r hr u hu v he
  have hi := hB r (hb.trans hr) v (by linarith)
  exact ⟨hi,high (by linarith)⟩

end Frozen

#print axioms Frozen.inverse_margin
#print axioms Frozen.padded
end SixBirdsBH.Singularity.Retirement
