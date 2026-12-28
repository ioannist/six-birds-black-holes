import SixBirdsBH.Singularity.MatchedSourcePowers

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
namespace Size
variable {s : Size} {ρ B H u i o m χ M T : ℝ}
theorem tail (h : s.Ready ρ) (hs : s.Scale T M) (hT : 0 ≤ T)
    (hu : |u| ≤ T*(1+Real.log (M*ρ))/(M*ρ)^4) :
    |u| ≤ (s.c/128)*s.W ρ/(s.κ*M^2) := by
  have hp : 0 < ρ := by linarith [h.1]
  have hM : 0 < M := by linarith [hs.1]
  have hk := Real.rpow_pos_of_pos hp s.k
  have hc := s.coupling
  have h₁ := hs.2.2 (M*ρ) (le_mul_of_one_le_right hM.le h.1)
  have he := Real.rpow_le_rpow_of_exponent_le hs.1 (show 1-s.k ≤ 1 by linarith [s.pos])
  rw [Real.rpow_one] at he
  rw [Real.mul_rpow hM.le hp.le,Real.rpow_sub hp,Real.rpow_one] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right he (div_nonneg hp.le hk.le))
  refine hu.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hT)
    (by positivity)).trans ?_)
  unfold W
  field_simp
  linarith only [hs.2.1]

/-- On the fixed transition, normalized mixed sources can have
different powers. The full compact estimate is uniform on the
chosen strip. The scale threshold follows for any vanishing bound. -/
theorem compact (s : Size) {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ M in atTop, ∀ ρ u, w ≤ s.W ρ → s.κ*M^2*|u| ≤ g M →
      |u| ≤ (s.c/128)*s.W ρ/(s.κ*M^2) := by
  have h := s.share
  have hc := s.coupling
  filter_upwards [eventually_gt_atTop (0:ℝ),
    hg.eventually (gt_mem_nhds (show 0 < (s.c/128)*w by positivity))]
    with M hM h₀
  intro ρ z hρ hz
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hz.trans (h₀.le.trans (mul_le_mul_of_nonneg_left hρ (by positivity)))

end Size
end Ingress

#print axioms Ingress.Size.tail
#print axioms Ingress.Size.compact
end SixBirdsBH.Singularity.MatchedSource
