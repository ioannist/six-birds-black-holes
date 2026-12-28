import SixBirdsBH.Singularity.RetirementAngularInequality

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Frozen
variable (p : Frozen)

/-- The profile here is the original pressure, with both derivatives
    evaluated after substitution of the freeze date. -/
theorem profile (h : p.Room) : ∀ᶠ R in atTop, 0 < R ∧
    ∃ (q : Shield.Profile R) (c : ℝ), 0 < c ∧
      q.m=p.mass ∧ q.n=p.density ∧ q.l=deriv p.density ∧ q.f=p.slope ∧ q.g=deriv p.slope ∧
      ∀ r ∈ Icc R (2*R), c ≤ q.original (r,0) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((p.reserves h).and
    (p.mass_jet.smooth.and (p.density_rate.1.and p.slope_rate.1)))
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop (0:ℝ)] with R hR hr
  have hh (r : ℝ) (hx : r ∈ Icc R (2*R)) := hB r (hR.trans hx.1)
  let q : Shield.Profile R :=
    ⟨p.mass,p.density,deriv p.density,p.slope,deriv p.slope,
     fun r hx => (hh r hx).2.1.hasDerivAt,fun r hx => (hh r hx).2.2.1.1.hasDerivAt,
     fun r hx => (hh r hx).2.2.2.1.hasDerivAt,fun r hx =>
       (hh r hx).2.2.1.2.continuousWithinAt,fun r hx => (hh r hx).2.2.2.2.continuousWithinAt⟩
  have hc : ContinuousOn (fun r => p.density r/(2*r^2)) (Icc R (2*R)) := by
    refine ContinuousOn.div (fun r hx =>
      (hh r hx).2.2.1.1.continuousAt.continuousWithinAt) (by fun_prop) ?_
    intro r hx
    have := (hh r hx).1.1
    positivity
  obtain ⟨x,hx,he⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show R ≤ 2*R by linarith)) hc
  have hpx := (hh x hx).1.1
  have hnx := (hh x hx).1.2.2.2.1
  refine ⟨hr,q,p.density x/(2*x^2),by positivity,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r ht
  obtain ⟨hp,hm,hc,hn,hf,hf',hl,hg⟩ := (hh r ht).1
  have hs := angular_strip (v:=1) (z:=1) (dz:=0) hp hm.le hc hn.le hf.le hf' hl hg
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  exact (he ht).trans (by simpa only [one_mul,zero_mul,zero_add,add_zero] using hs)

theorem reserve (h : p.Room) {rel U L σ : ℝ} (hu : 0 < U) (hl : 0 < L)
    (hs : 0 < σ) (hu' : -8*rel ≤ U) (ht : rel+3 ≤ U) :
    ∀ᶠ R in atTop, ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ he : 0 < ε,
      let w : Clock := ⟨rel,ε,U,L,σ,he,hu,hl,hs⟩
      w.Fits ∧ (∀ r ∈ Icc R (2*R), ∀ u, c/2 ≤ Shield.shifted r (p.mass r)
         (p.density r) (deriv p.density r) (p.slope r) (deriv p.slope r)
         (Shield.ζ R r) (deriv (Shield.ζ R) r) (deriv (deriv (Shield.ζ R)) r)
         (Shield.ready w u) (1-w.lam u)) ∧
      (∀ u ≤ w.early, 1-w.lam u = ε/(-u)) ∧
      (∀ u ≤ w.u₁, 0 < w.price u ∧ HasDerivAt (fun x => 1-w.lam x) (w.price u) u) := by
  filter_upwards [p.profile h] with R hx
  obtain ⟨hr,q,c,hc,hm,hn,hl',hf,hg,hmargin⟩ := hx
  refine ⟨c,hc,?_⟩
  simpa only [Shield.Profile.actual,hm,hn,hl',hf,hg] using
    (Shield.reserve q hr hc hmargin hu hl hs hu' ht)
end Frozen

#print axioms Frozen.profile
#print axioms Frozen.reserve
end SixBirdsBH.Singularity.Retirement
