import SixBirdsBH.Singularity.MatchedSourceWeylRelative
import SixBirdsBH.Singularity.MatchedSourceWeylRamp

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Motion
variable (p : Motion)

def Begins (ℓ : ℝ) : Prop :=
  p.a p.v = 0 ∧ ∃ v₀ d : ℝ, 0 < d ∧ phase v₀ ℓ p.v ∈ Ioc (0:ℝ) (1/8) ∧
    ∀ᶠ z in 𝓝 p.v, p.d z = ramp d (phase v₀ ℓ z) ∧ HasDerivAt p.d (p.b z) z

theorem at_start {ℓ : ℝ} (hl : 0 < ℓ) (h : p.Begins ℓ) :
    0 < p.ν ∧ |p.b p.v| ≤ ℓ * p.ν := by
  obtain ⟨ha,v₀,d,hd,ht,hb⟩ := h
  have he : Continuous (phase v₀ ℓ) := by unfold phase; fun_prop
  have hi : p.b =ᶠ[𝓝 p.v] (fun z => velocity d ℓ (phase v₀ ℓ z)) := by
    filter_upwards [eventually_eventually_nhds.mpr hb, he.continuousAt.eventually
      (lt_mem_nhds ht.1)] with z hz hp
    have hu := (acceleration (d:=d) hl hp).1.congr_of_eventuallyEq
      (show p.d =ᶠ[𝓝 z] _ from hz.mono fun _ hy => hy.1)
    exact hz.self_of_nhds.2.unique hu
  have hs := p.db.unique ((acceleration (d:=d) hl ht.1).2.congr_of_eventuallyEq hi)
  have hc : p.ν = slope d ℓ (phase v₀ ℓ p.v) := by linarith
  rw [hc,hi.self_of_nhds]
  exact slow_germ hd hl ht

/-- Cases on the fixed calendar. The lower bound δ only applies
on the compact window separated from the flat endpoint. -/
def OnCalendar (ℓ δ : ℝ) : Prop :=
  (p.a p.v = 0 ∧ p.b p.v = 0 ∧ p.ν = 0) ∨ p.Begins ℓ ∨ δ ≤ p.ν

def scale (N ℓ δ : ℝ) := max 1 (max ℓ (N / δ))

theorem domination {N ℓ δ : ℝ} (hl : 0 < ℓ) (hd : 0 < δ)
    (h : p.Primitive N) (hc : p.OnCalendar ℓ δ) :
    let r := scale N ℓ δ * p.ν
    0 ≤ p.ν ∧ |p.a p.v| ≤ r ∧ |p.b p.v| ≤ r ∧ |p.ν| ≤ r := by
  intro r
  have hn : 1 ≤ scale N ℓ δ := le_max_left _ _
  have hs := zero_lt_one.trans_le hn
  have hν : 0 ≤ p.ν := by
    rcases hc with hw|hw|hw
    · exact le_of_eq hw.2.2.symm
    · exact (p.at_start hl hw).1.le
    · exact hd.le.trans hw
  refine ⟨hν,?_,?_,(abs_of_nonneg hν).trans_le (le_mul_of_one_le_left hν hn)⟩
  · rcases hc with hw|hw|hw
    · simp [r,hw.1,hw.2.2]
    · rw [hw.1,abs_zero]
      exact mul_nonneg hs.le hν
    · exact h.a.trans (((div_le_iff₀ hd).mp
        ((le_max_right ℓ (N/δ)).trans (le_max_right 1 _))).trans
        (mul_le_mul_of_nonneg_left hw hs.le))
  · rcases hc with hw|hw|hw
    · simp [r,hw.2.1,hw.2.2]
    · exact (p.at_start hl hw).2.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hν)
    · exact h.b.trans (((div_le_iff₀ hd).mp
        ((le_max_right ℓ (N/δ)).trans (le_max_right 1 _))).trans
        (mul_le_mul_of_nonneg_left hw hs.le))

end Motion
end Weyl

#print axioms Weyl.Motion.at_start
#print axioms Weyl.Motion.domination
end SixBirdsBH.Singularity.MatchedSource
