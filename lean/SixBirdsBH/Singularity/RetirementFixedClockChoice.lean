import SixBirdsBH.Singularity.RetirementProfileActual
import SixBirdsBH.Singularity.RetirementPaddedOptics

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Frozen
variable (p : Frozen)

/-- Keep the measured amplitude fixed. First intersect all large-radius
    predicates. At each such radius the remaining price is met by every
    sufficiently large U without changing that amplitude. -/
theorem fixed_loss (h : p.Room) {rel ε L σ : ℝ} (he : 0 < ε) (hl : 0 < L)
    (hs : 0 < σ) :
    ∀ᶠ R in atTop, ∃ c : ℝ, 0 < c ∧ ∀ᶠ U : ℝ in atTop, ∃ hu : 0 < U,
      let w : Clock := ⟨rel,ε,U,L,σ,he,hu,hl,hs⟩
      w.Fits ∧ (∀ r ∈ Icc R (2*R), ∀ u, c/2 ≤ Shield.shifted r (p.mass r)
         (p.density r) (deriv p.density r) (p.slope r) (deriv p.slope r)
         (Shield.ζ R r) (deriv (Shield.ζ R) r) (deriv (deriv (Shield.ζ R)) r)
         (Shield.ready w u) (1-w.lam u)) ∧
      (∀ u ≤ w.early, 1-w.lam u = ε/(-u)) ∧
      (∀ u ≤ w.u₁, 0 < w.price u ∧ HasDerivAt (fun x => 1-w.lam x) (w.price u) u) := by
  filter_upwards [p.profile h] with R hx
  obtain ⟨hr,q,c,hc,hm,hn,hl',hf,hg,hmargin⟩ := hx
  obtain ⟨D,hD,hbound⟩ := q.allowance hr hc hmargin
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (-8*rel),
    eventually_ge_atTop (rel+3),eventually_gt_atTop (336*ε),eventually_gt_atTop (84*ε/D)]
    with U hu h₁ h₂ h₃ h₄
  let w : Clock := ⟨rel,ε,U,L,σ,he,hu,hl,hs⟩
  have hw := w.fits h₁ h₂ h₃
  have hd := w.choose hD.1 h₂ h₄
  refine ⟨hu,hw,?_,fun u h => ?_,fun u h => ?_⟩
  · intro r h u
    have hh := Shield.loss_bound w hw u
    have hb := hbound r h _ (Shield.temporal w u).1 (1-w.lam u) ⟨hh.1.le,hh.2.trans hd.le⟩
    simpa only [Shield.Profile.actual,hm,hn,hl',hf,hg] using hb
  · exact (congrArg (fun x => 1-x) (w.exact_past hw h)).trans (sub_sub_cancel _ _)
  · exact ⟨by rw [w.live h]; exact w.g_pos _,by simpa using (w.lam_rate u).const_sub 1⟩
end Frozen

#print axioms Frozen.fixed_loss
end SixBirdsBH.Singularity.Retirement
