import SixBirdsBH.Singularity.MatchedSourceAdvance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Ingress
/-- Uniform pre-splice constants on the bounded incoming calendar. -/
structure Size where
  k : ℝ
  c : ℝ
  κ : ℝ
  σ : ℝ
  ν : ℝ
  L : ℝ
  Q : ℝ
  pos : 0 < k
  slow : k < 1
  share : 0 < c
  coupling : 0 < κ
  inner : 0 < σ
  outer : 0 < ν
  bound : 0 < L
  cap : 0 < Q

namespace Size
variable (s : Size)
def W (ρ : ℝ) := 1/(ρ^3*ρ^s.k)
def Ready (ρ : ℝ) : Prop :=
  1 ≤ ρ ∧ s.L ≤ s.σ*ρ ∧ 2*s.L ≤ s.ν*ρ ∧ 2*s.L*s.Q ≤ s.ν*ρ^s.k ∧
  s.L ≤ 8*s.c*ρ^(2-s.k)

def Scale (T M : ℝ) : Prop :=
  1 ≤ M ∧ 128*s.κ*T ≤ s.c*M ∧ ∀ x ≥ M, 1 + Real.log x ≤ x^(1-s.k)


theorem large : ∀ᶠ ρ in atTop, s.Ready ρ := by
  have h₁ := tendsto_id.atTop_mul_const s.inner
  have h₂ := tendsto_id.atTop_mul_const s.outer
  have h₃ := (tendsto_rpow_atTop s.pos).atTop_mul_const s.outer
  have h₄ := (tendsto_rpow_atTop (show 0 < 2-s.k by linarith [s.slow])).atTop_mul_const
    (show 0 < 8*s.c by exact mul_pos (by norm_num) s.share)
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁.eventually (eventually_ge_atTop s.L),
    h₂.eventually (eventually_ge_atTop (2*s.L)),h₃.eventually (eventually_ge_atTop (2*s.L*s.Q)),
    h₄.eventually (eventually_ge_atTop s.L)] with ρ h h₁ h₂ h₃ h₄
  exact ⟨h,by simpa [mul_comm] using h₁,by simpa [mul_comm] using h₂,
    by simpa [mul_comm] using h₃,by simpa [mul_comm] using h₄⟩

theorem scales (T : ℝ) : ∀ᶠ M in atTop, s.Scale T M := by
  have hp := sub_pos.mpr s.slow
  have hlog := (isLittleO_log_rpow_atTop hp).bound (show (0:ℝ) < 1/2 by norm_num)
  have he : ∀ᶠ x in atTop, 1 + Real.log x ≤ x^(1-s.k) := by
    filter_upwards [hlog,(tendsto_rpow_atTop hp).eventually (eventually_ge_atTop 2)]
      with x hx hy
    simp only [Real.norm_eq_abs,abs_of_pos (show 0 < x^(1-s.k) by linarith)] at hx
    linarith only [hx,hy,le_abs_self (Real.log x)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop N,
    eventually_ge_atTop (128*s.κ*T/s.c)] with M h hm hM
  exact ⟨h,by rw [mul_comm s.c]; exact (div_le_iff₀ s.share).mp hM,fun _ hx => hN _ (hm.trans hx)⟩

theorem remainder {ρ z : ℝ} (h : s.Ready ρ) (hr : |z| ≤ s.L/ρ^4) :
    |z| ≤ 8*s.c*ρ*s.W ρ := by
  have hp : 0 < ρ := by linarith [h.1]
  have hx := h.2.2.2.2
  rw [Real.rpow_sub hp,Real.rpow_two] at hx
  refine hr.trans ?_
  unfold W
  have hk := Real.rpow_pos_of_pos hp s.k
  field_simp at hx ⊢
  linarith

end Size
end Ingress

#print axioms Ingress.Size.large
#print axioms Ingress.Size.scales
#print axioms Ingress.Size.remainder
end SixBirdsBH.Singularity.MatchedSource
