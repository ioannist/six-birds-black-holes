import SixBirdsBH.Singularity.FormationBalls

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
open MeasureTheory Ball

structure Blend (p : Plant) where
  A : Measure ℝ
  B : Measure ℝ
  first : IsProbabilityMeasure A
  second : IsProbabilityMeasure B
  inner : Shell A (9/5)
  outer : Shell B (17/5)
  profile : ∀ r ≥ 0, p.Q r = 7/10*mass A r + 3/10*mass B r

namespace Blend
variable {p : Plant} {r : ℝ} (f : Blend p)
include f

theorem limits (hr : 0 ≤ r) :
    0 ≤ p.Q r ∧ p.Q r ≤ 1 ∧ 2*p.Q r ≤ 24*r/25 ∧ p.Q r ≤ r^3/4 := by
  letI := f.first
  letI := f.second
  rw [f.profile _ hr]
  obtain ⟨hl,hh,hs,hc⟩ := f.inner.prices hr
  obtain ⟨hl',hh',hs',hc'⟩ := f.outer.prices hr
  ring_nf at hs hs' hc hc'
  refine ⟨by linarith,by linarith,?_,?_⟩
  · linarith only [hs,hs',hr]
  · linarith only [hc,hc',pow_nonneg hr 3]

theorem collar (hr : r ∈ window) : ∀ᶠ z in 𝓝 r,
    p.Q z = 7/10 + 3/10*moment f.B*z^3 := by
  letI := f.first
  letI := f.second
  have hl : (9:ℝ)/5*(1+1/1000) < r := by linarith [hr.1]
  have hh : r < (17:ℝ)/5*(1-1/1000) := by linarith [hr.2]
  filter_upwards [Ioo_mem_nhds hl hh] with z hz
  rw [f.profile z (by linarith [hz.1]),f.inner.full hz.1.le,f.outer.below hz.2.le]
  ring

end Blend
end Plant

#print axioms Plant.Blend.limits
#print axioms Plant.Blend.collar
end SixBirdsBH.Singularity.Formation
