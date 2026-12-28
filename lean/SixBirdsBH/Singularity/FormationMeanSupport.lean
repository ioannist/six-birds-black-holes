import SixBirdsBH.Singularity.FormationRealMean

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Mean
variable {f : FrontData} {μ w a t r d c K l η : ℝ} {e : Held f μ} {u : ℝ → ℝ}
variable (m : Mean e a d u η)

theorem installed : (e.plant a).Installed d u m.F := by
  obtain ⟨w,h⟩ := m.admissible
  obtain ⟨c,K,hh⟩ := m.tuned
  have he : m.F =ᶠ[𝓝 (f.S+8)] e.central a d u := by
    filter_upwards [Metric.ball_mem_nhds (f.S+8) m.pos] with t ht
    exact m.center (Metric.mem_ball.mp ht).le
  refine ⟨he.self_of_nhds.trans (e.initial a d u),?_⟩
  change ∀ᶠ v in 𝓝 (f.S+8), HasDerivAt m.F (m.F v*
    (e.B (v,u v)*(e.plant a).C d (v,u v)/u v)) v
  filter_upwards [he,he.eventuallyEq_nhds,
    Metric.ball_mem_nhds (f.S+8) m.pos] with t h₁ h₂ ht
  rw [h₁]
  exact (h.whole hh ((Metric.mem_ball.mp ht).le.trans
    (by linarith [m.small]))).congr_of_eventuallyEq h₂

include m in
theorem paid (hk : f.s.k ≤ 1/2) (ht : dist t (f.S+8) ≤ 2*η) (hr : r ∈ window) :
    f.H.rate t = 0 ∧ μ/(2048*η) ≤ deriv (fun v => (e.plant a).M d v r) t := by
  obtain ⟨w,h⟩ := m.admissible
  exact e.paid_rate m.toWidth h.stock hk h.radius h.trial hr m.rate m.early ht

theorem consumed (hk : f.s.k ≤ 1/2) {κ : ℝ} (hd : m.scalar κ t r ≠ 0) :
    r ∈ window ∧ dist t (f.S+8) < 2*η ∧ f.H.rate t = 0 ∧
      μ/(2048*η) ≤ deriv (fun v => (e.plant a).M d v r) t := by
  have hr := shoulder_support (r:=r) (by intro h; exact hd (by simp [scalar,h]))
  have ht : dist t (f.S+8) < 2*η := lt_of_not_ge (fun h => hd (by simp [scalar,(m.off h).1]))
  exact ⟨hr,ht,m.paid hk ht.le hr⟩

theorem restored (ht : f.S+8+2*η < t) (r : ℝ) :
    m.F t = 1 ∧ m.actual t r = 1 := by
  have he : 2*η ≤ dist t (f.S+8) := by
    rw [Real.dist_eq]
    exact (by linarith : 2*η ≤ t-(f.S+8)).trans (le_abs_self _)
  exact ⟨(m.off he).2.1,(m.off he).2.2 r⟩

end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.installed
#print axioms Plant.Source.Mean.paid
#print axioms Plant.Source.Mean.consumed
#print axioms Plant.Source.Mean.restored
end SixBirdsBH.Singularity.Formation
