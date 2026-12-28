import SixBirdsBH.Singularity.RetirementRelative
import SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
namespace Frozen
variable (p : Frozen) {r : ℝ}
def slope (r : ℝ) := weylFixedLabelSlope p.a p.k (p.s r) (p.x r) (p.y r)
def charge := (5*p.a+18)*p.coeff

theorem charge_pos : 0 < p.charge :=
  mul_pos (by linarith [p.lapse]) p.coeff_pos

theorem slope_bound : ∀ᶠ r in atTop,
    0 < p.slope r ∧ |p.slope r - p.a*r^(-2-p.k)| ≤ p.charge*r^(-2-2*p.k) ∧
    p.a*r^(-2-p.k) - p.charge*r^(-2-2*p.k) ≤ p.slope r ∧
    (p.charge/p.a)^(1/(2*p.k-p.k)) < r := by
  filter_upwards [p.relative,p.branch,eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop ((p.charge/p.a)^(1/(2*p.k-p.k)))] with r hh hb hr ht
  obtain ⟨hs,_,_,he⟩ := p.location (zero_lt_one.trans_le hr) hb
  obtain ⟨hx,hy,hz,hq⟩ := hh
  have hd := (weyl_seed_and_fixed_label_slope p.a p.k (p.s r) (p.x r) (p.y r)
    p.lapse p.small.1 hs hx hy (by linarith)).2.2
  have hw := weyl_frozen_slope_uniform_remainder_bound p.a p.k (2*p.k)
    (p.s r) (p.x r) (p.y r) p.coeff p.lapse p.small.1 (by linarith [p.small.2])
    (by linarith [p.small.1]) hs hx hy hz (he.symm ▸ hr)
    (by rwa [he])
  dsimp only at hw
  rw [he] at hw
  exact ⟨hd.2.2.2.2,hw.2.2.2.2.1,hw.2.2.2.2.2.1,ht⟩

end Frozen

#print axioms Frozen.charge_pos
#print axioms Frozen.slope_bound
end SixBirdsBH.Singularity.Retirement
