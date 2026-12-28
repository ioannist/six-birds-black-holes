import SixBirdsBH.Singularity.FormationHit

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
def Installed (p : Plant) (d : ℝ) (u F : ℝ → ℝ) : Prop :=
  F p.mark = (p.B (p.mark,u p.mark))^2 ∧
  ∀ᶠ v in 𝓝 p.mark, HasDerivAt F (F v*(p.B (v,u v)*p.C d (v,u v)/u v)) v

namespace Hit
variable {p : Plant} {c K d : ℝ} {u F : ℝ → ℝ}
variable (w : p.Hit c K d u)
include w

theorem exists_mean (j : Chart p) : ∃ F, p.Installed d u F := by
  obtain ⟨hc,he⟩ := j.on_ray w.track (Ioo_subset_Icc_self w.band)
  obtain ⟨F,z,hz,h₁,h₂⟩ := forming_plateau_factor_exists (vH:=p.mark) w.deficit hc
  refine ⟨F,h₁,?_⟩
  filter_upwards [he,Metric.ball_mem_nhds p.mark hz] with v hv h
  exact hv ▸ (h₂ v h).2

theorem initial (h : p.Installed d u F) :
    F p.mark ∈ Ioo (0:ℝ) 1 ∧ jordanArealRadius (u p.mark) (F p.mark) = 2 := by
  have hp := w.deficit.1
  rw [h.1,jordanArealRadius,Real.sqrt_sq hp.le]
  refine ⟨⟨by positivity,by nlinarith [w.deficit.2]⟩,(div_eq_iff hp.ne').mpr w.matched⟩

theorem signs (j : Chart p) (h : p.Installed d u F) :
    ∀ᶠ v in 𝓝 p.mark, p.Strip d u F v := by
  have hi := h.2.self_of_nhds.continuousAt
  filter_upwards [w.clear j,hi.preimage_mem_nhds (isOpen_Ioo.mem_nhds (w.initial h).1),h.2]
    with v hv hf he
  have hm : StrictMonoOn (fun r => p.B (v,r)*p.C d (v,r)/r) window := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (j.derivative_D d v hr).continuousAt.continuousWithinAt) ?_
    intro r hr
    rw [(j.derivative_D d v (interior_subset hr)).deriv]
    exact lt_trans (by norm_num) (hv.2 r (interior_subset hr)).2.2
  exact ⟨hf,hv.1,fun r hr => jordan_formed_trapping_band
    (Ioo_subset_Icc_self hv.1) hr (by norm_num) (hv.2 r hr).1 (hv.2 r hr).2.1 hf.1 hm he⟩

theorem realized (j : Chart p) (h : p.Installed d u F) {κ : ℝ} (hk : 0 < κ) :
    ∃ pad > 0, ∀ v, dist v p.mark < pad → p.Strip d u F v ∧
      1-κ*(Real.sqrt (6*(1-F v)/κ))^2/6 = F v := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (w.signs j h)
  refine ⟨ε,hε,fun v hv => ⟨he hv,?_⟩⟩
  have hz : 0 < 1-F v := sub_pos.mpr (he hv).1.2
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring

end Hit
end Plant

#print axioms Plant.Hit.exists_mean
#print axioms Plant.Hit.initial
#print axioms Plant.Hit.signs
#print axioms Plant.Hit.realized
end SixBirdsBH.Singularity.Formation
