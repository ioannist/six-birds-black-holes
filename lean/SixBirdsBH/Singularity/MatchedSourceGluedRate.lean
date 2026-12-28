import SixBirdsBH.Singularity.MatchedSourceGerm

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Calendar
variable (p : Calendar)
theorem cont_t : Continuous p.t :=
  continuous_iff_continuousAt.mpr fun x => (p.dt x).continuousAt

theorem on_right {v : ℝ} (h : p.v₀ < v) :
    p.first v = velocity p.D p.ℓ (p.t v) := by
  have ht := lt_of_not_ge (mt (p.origin v).mp h.not_ge)
  have he : p.flat =ᶠ[𝓝 v] (fun z => ramp p.D (p.t z)) :=
    (eventually_gt_nhds h).mono fun _ hz => p.opened hz
  exact (p.dflat v).unique ((acceleration (d:=p.D) p.hl ht).1.congr_of_eventuallyEq he)

theorem decreasing {v : ℝ} (h : p.v₀ < v) (hx : p.t v ≤ 1/8) : p.second v < 0 := by
  have ht := lt_of_not_ge (mt (p.origin v).mp h.not_ge)
  have he : p.first =ᶠ[𝓝 v] (fun z => velocity p.D p.ℓ (p.t z)) :=
    (eventually_gt_nhds h).mono fun _ hz => p.on_right hz
  rw [(p.dfirst v).unique ((acceleration (d:=p.D) p.hl ht).2.congr_of_eventuallyEq he)]
  exact neg_lt_zero.mpr (slow_germ p.hd p.hl ⟨ht,hx⟩).1

def mix (v : ℝ) := Real.smoothTransition (p.t v/p.ε-1)
def ν (v : ℝ) := (1-p.mix v)*(-p.second v) + p.mix v

theorem cont_second : Continuous p.second := by
  unfold second
  exact continuous_const.mul (((p.regular _).mul continuous_const).mul continuous_const)

theorem cont_rate : Continuous p.ν := by
  have hc : Continuous p.mix := Real.smoothTransition.continuous.comp
    ((p.cont_t.div_const p.ε).sub continuous_const)
  exact ((continuous_const.sub hc).mul p.cont_second.neg).add hc

theorem start {v : ℝ} (h : v ≤ p.edge) : p.ν v = -p.second v := by
  have hx : p.t v/p.ε-1 ≤ 0 := sub_nonpos.mpr ((div_le_one p.he).mpr ((p.order v).mpr h))
  simp [ν,mix,Real.smoothTransition.zero_of_nonpos hx]

theorem left {v : ℝ} (h : v ≤ p.v₀) : p.ν v = 0 := by
  rw [p.start (h.trans (p.times.1.trans p.times.2.1).le),(p.fixed h).2.2,neg_zero]

theorem positive {v : ℝ} (h : p.v₀ < v) : 0 < p.ν v := by
  rcases le_total (2*p.ε) (p.t v) with hx|hx
  · have hy : 1 ≤ p.t v/p.ε-1 := by
      have := (le_div_iff₀ p.he).mpr hx
      linarith
    simp [ν,mix,Real.smoothTransition.one_of_one_le hy]
  have hs := p.decreasing h (hx.trans p.small)
  have hm : 0 ≤ p.mix v := Real.smoothTransition.nonneg _
  have hn : p.mix v ≤ 1 := Real.smoothTransition.le_one _
  rcases hn.eq_or_lt with he|he
  · simp [ν,he]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he) (neg_pos.mpr hs)) hm

theorem minimum : ∃ δ > 0, ∀ v ∈ Icc p.mid p.v₁, δ ≤ p.ν v :=
  late (p.times.2.1.le.trans p.wide) p.cont_rate.continuousOn
    (fun _ hv => p.positive (p.times.1.trans_le hv.1))

end Calendar
end Weyl

#print axioms Weyl.Calendar.cont_t
#print axioms Weyl.Calendar.on_right
#print axioms Weyl.Calendar.decreasing
#print axioms Weyl.Calendar.cont_second
#print axioms Weyl.Calendar.cont_rate
#print axioms Weyl.Calendar.start
#print axioms Weyl.Calendar.left
#print axioms Weyl.Calendar.positive
#print axioms Weyl.Calendar.minimum
end SixBirdsBH.Singularity.MatchedSource
