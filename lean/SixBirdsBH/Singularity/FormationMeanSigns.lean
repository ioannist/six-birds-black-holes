import SixBirdsBH.Singularity.FormationMeanSupport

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

theorem signs :
    jordanArealRadius (u (f.S+8)) (m.actual (f.S+8) (u (f.S+8))) = 2 ∧
    ∀ᶠ v in 𝓝 (f.S+8), dist v (f.S+8) < η ∧
      u v ∈ Ioo (199/100:ℝ) (201/100) ∧ (e.plant a).Strip d u m.F v ∧
      ∀ r ∈ Ioo (199/100:ℝ) (201/100), m.actual v r = m.F v := by
  obtain ⟨w,h⟩ := m.admissible
  obtain ⟨c,K,hh⟩ := m.tuned
  obtain ⟨j⟩ := e.chart (a:=a) h.radius
  have hx := h.behind (t:=f.S+8) ⟨by linarith,by linarith⟩ hh (by norm_num)
  have he := hh.track.2.1.continuous.continuousAt (x:=f.S+8)
  have ht := he.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)
  rw [m.plateau _ hx]
  refine ⟨(hh.initial m.installed).2,?_⟩
  have hs : ∀ᶠ v in 𝓝 (f.S+8), (e.plant a).Strip d u m.F v := hh.signs j m.installed
  filter_upwards [Metric.ball_mem_nhds (f.S+8) m.pos,ht,hs] with v hv h₁ h₂
  exact ⟨Metric.mem_ball.mp hv,h₁,h₂,fun _ hr => m.plateau v hr⟩

theorem after (ht : t ∈ Ioc (f.S+8+2*η) (f.S+9)) (hr : r ∈ window) :
    m.actual t r = 1 ∧ 1/50 < (e.plant a).C d (t,r) ∧
      jordanIngoingAreaRate m.F t r < 0 ∧
      0 < jordanOutgoingAreaRate m.F t r (e.B (t,r)) ((e.plant a).C d (t,r)) := by
  obtain ⟨w,h⟩ := m.admissible
  let g := e.ground a h.width h.stock
  let b : Blend (e.plant a) := blend rfl
  let s := g.controls h.radius h.safe
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  let l := e.family a h.stock hu hv
  have hz : t ∈ Icc (f.S-4) (f.S+9) := ⟨by linarith [ht.1,m.pos],ht.2⟩
  have hh := collar s b l (g.front b l) h.radius h.trial hz hr
  refine ⟨(m.restored ht.1 r).2,hh.1,release (p:=e.plant a) (d:=d) ?_ hr hh.2⟩
  filter_upwards [lt_mem_nhds ht.1] with v hv
  exact (m.restored hv r).1

include m in
theorem clearance : f.S+8+2*η < f.S+9 := by linarith [m.small]
end Mean

end Source
end Plant

#print axioms Plant.Source.Mean.signs
#print axioms Plant.Source.Mean.after
#print axioms Plant.Source.Mean.clearance
end SixBirdsBH.Singularity.Formation
