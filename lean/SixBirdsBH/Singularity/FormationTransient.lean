import SixBirdsBH.Singularity.FormationRelease

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
/-- The same μ, c, K and held plant as in installed. Only shrink the
two eventual neighborhoods, before choosing the held lapse and d. -/
theorem FrontData.transience (f : FrontData) : ∀ᶠ μ in 𝓝[>] (0:ℝ),
    ∀ c K : ℝ, 0 < c → c < K → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∀ e : Held f μ, ∀ d ∈ Ioo (c*a) (K*a),
    ∀ t ∈ Icc (f.S-4) (f.S+9), ∀ r ∈ window,
      1/50 < (e.plant a).C d (t,r) ∧ 0 < (e.plant a).G d t r ∧
        ∀ F : ℝ → ℝ, ∀ τ < t, (∀ v > τ, F v = 1) →
          jordanIngoingAreaRate F t r < 0 ∧
          0 < jordanOutgoingAreaRate F t r (e.B (t,r)) ((e.plant a).C d (t,r)) := by
  obtain ⟨w,hw⟩ := f.width_ok
  filter_upwards [f.weak hw] with μ h
  intro c K hc ho
  have hh := hc.trans ho
  have hf := mul_pos h.1 (f.s.nonzero (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨U,hu⟩ := stock_stable f.s μ
  obtain ⟨V,hv⟩ := stable (u:=two) two_diff
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos zero_lt_one hh)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<μ*f.s.mass (1/4)/5 by positivity))]
      with a ha hu' h₀
  intro e d hd t ht r hr
  have ha' : 0 < a := ha
  have hn := (lt_div_iff₀ hh).mp hu'
  have hg : d ∈ Icc (0:ℝ) 1 :=
    ⟨(mul_pos hc ha').le.trans hd.1.le,hd.2.le.trans (by linarith)⟩
  let g := e.ground a hw h
  let b : Blend (e.plant a) := blend rfl
  let z := e.family a h hu hv
  have he : 5*a ≤ μ*f.s.mass (1/4) := by linarith
  have hc' := collar (g.controls ha' he) b z (g.front b z) ha' hg ht hr
  refine ⟨hc'.1,hc'.2,fun F τ hτ hF => release (p:=e.plant a) (d:=d) ?_ hr hc'.2⟩
  filter_upwards [lt_mem_nhds hτ] with v hv'
  exact hF v hv'

end Source
end Plant

#print axioms Plant.Source.FrontData.transience
end SixBirdsBH.Singularity.Formation
