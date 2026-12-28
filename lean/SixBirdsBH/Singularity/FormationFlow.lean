import SixBirdsBH.Singularity.FormationExtension
import SixBirdsBH.Singularity.FormationZones

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
/-- Smooth geometric data for the regular null chart, extended in
the two chart coordinates beyond the compact comparison region. -/
structure Chart (p : Plant) where
  B : Continuous p.B
  C : ∀ d, Continuous (p.C d)
  radial : ℝ → ℝ → ℝ → ℝ
  regular : Continuous (fun q : ℝ × ℝ × ℝ => radial q.1 q.2.1 q.2.2)
  derivative : ∀ d t r, HasDerivAt (p.G d t) (radial d t r) r

namespace Chart
variable {p : Plant} {c K t r d : ℝ} (f : Chart p)
include f

theorem speedContinuous (d : ℝ) : Continuous (Function.uncurry (p.G d)) :=
  (f.B.mul (f.C d)).div_const _

theorem uniform (c K : ℝ) : ∃ J : ℝ≥0, ∀ d ∈ p.trials c K,
    ∀ t ∈ p.calendar, LipschitzOnWith J (p.G d t) p.tube := by
  have h : IsCompact (p.trials c K ×ˢ (p.calendar ×ˢ p.tube)) :=
    (isCompact_Icc.union isCompact_singleton).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨J,hJ⟩ := h.bddAbove_image f.regular.nnnorm.continuousOn
  refine ⟨J,fun d hd t ht => ?_⟩
  refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun r _ => (f.derivative d t r).hasDerivWithinAt) ?_
  intro r hr
  exact hJ (mem_image_of_mem _ (show (d,t,r) ∈ p.trials c K ×ˢ (p.calendar ×ˢ p.tube)
    from ⟨hd,ht,hr⟩))

theorem launch (s : Setting p c K) :
    ∃ ray : ℝ → ℝ → ℝ, ∀ d ∈ p.trials c K, p.Track d (ray d) := by
  classical
  have htime := p.clocks.1.le.trans p.clocks.2.1.le
  obtain ⟨J,hJ⟩ := f.uniform c K
  have ha : Continuous p.slope := (f.speedContinuous 1).sub (f.speedContinuous 0)
  have hc : IsCompact (p.calendar ×ˢ p.tube) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨L,hL⟩ := hc.bddAbove_image ha.norm.continuousOn
  have param (d : ℝ) (_ : d ∈ p.trials c K) (e : ℝ) (_ : e ∈ p.trials c K)
      (t : ℝ) (ht : t ∈ p.calendar) (r : ℝ) (hr : r ∈ p.tube) :
      dist (p.G d t r) (p.G e t r) ≤ L*dist d e := by
    rw [p.affine d,p.affine e,Real.dist_eq,Real.dist_eq,show
      p.G 0 t r+d*p.slope (t,r)-(p.G 0 t r+e*p.slope (t,r)) = (d-e)*p.slope (t,r) by ring,
      abs_mul,mul_comm |d-e|]
    exact mul_le_mul_of_nonneg_right
      (hL (mem_image_of_mem _ (show (t,r) ∈ p.calendar ×ˢ p.tube from ⟨ht,hr⟩))) (abs_nonneg _)
  obtain ⟨ray,h,_⟩ := forming_joint_ray_family (parameters:=p.trials c K) (speed:=p.b)
    (G:=p.G) htime (fun d _ => (f.speedContinuous d).continuousOn) hJ
    (fun d hd t ht r hr => ⟨(s.range_G hd ht hr).1.le,
      (s.range_G hd ht hr).2.trans (half_le_self p.b.coe_nonneg)⟩) param
  have h' (d : ℝ) (hd : d ∈ p.trials c K) : ∃ u, p.Track d u := by
    obtain ⟨hi,hm,ho⟩ := h d hd
    have hu : ContinuousOn (ray d) p.calendar := fun t ht =>
      (ho t ht).2.continuousAt.continuousWithinAt
    have hv : ContinuousOn (fun t => p.G d t (ray d t)) p.calendar :=
      (f.speedContinuous d).comp_continuousOn (continuousOn_id.prodMk hu)
    obtain ⟨u,hdiff,he,he'⟩ := extend_speed htime (fun t ht => (ho t ht).2) hv
    refine ⟨u,(he (left_mem_Icc.mpr htime)).trans hi,hdiff,?_,?_⟩
    · intro x hx y hy hxy
      rw [he hx,he hy]
      exact hm hx hy hxy
    · intro t ht
      rw [he ht]
      exact ⟨(ho t ht).1,he' _ ht⟩
  exact ⟨fun d => if hd : d ∈ p.trials c K then (h' d hd).choose else 0,
    fun d hd => by simpa only [dif_pos hd] using (h' d hd).choose_spec⟩

end Chart
end Plant

#print axioms Plant.Chart.speedContinuous
#print axioms Plant.Chart.uniform
#print axioms Plant.Chart.launch
end SixBirdsBH.Singularity.Formation
