import SixBirdsBH.Singularity.RetirementMultiplier
import SixBirdsBH.Singularity.RetirementPower

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Clock
variable (p : Clock)
open Real
variable {u : ℝ}

theorem choose {D : ℝ} (hd : 0 < D)
    (ht : p.u₂ ≤ p.U) (h : 84*p.ε/D < p.U) : p.bill < D := by
  have he : p.u₂-p.early ≤ 5*p.U/4 := by unfold early; linarith
  have ho := mul_le_mul_of_nonneg_left he (show 0 ≤ 64*p.c by linarith [p.c_pos])
  have hi : p.bill ≤ 84*p.ε/p.U := by
    refine le_trans (add_le_add_right ho _) (le_of_eq ?_)
    unfold c
    have hu := p.start
    field_simp
    <;> ring
  exact hi.trans_lt ((div_lt_iff₀ p.start).mpr (by linarith [(div_lt_iff₀ hd).mp h]))

theorem fits (hw : -8*p.rel ≤ p.U) (ht : p.u₂ ≤ p.U) (h : 336*p.ε < p.U) : p.Fits :=
  ⟨by linarith, p.choose (by norm_num) ht (by linarith)⟩

theorem large (σ : ℝ) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ (1+1/L)^(-σ) ≥ (1:ℝ)/2 := by
  have h : Tendsto (fun L : ℝ => 1+1/L) atTop (𝓝 1) := by
    simpa only [one_div,add_zero] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_add (1:ℝ)
  have he : Tendsto (fun L : ℝ => (1+1/L)^(-σ)) atTop (𝓝 1) := by
    simpa using h.rpow_const (p:=-σ) (Or.inl one_ne_zero)
  filter_upwards [eventually_gt_atTop 0,he.eventually (lt_mem_nhds
    (by norm_num : (1:ℝ)/2 < 1))] with L hl hL
  exact ⟨hl,le_of_lt hL⟩

theorem exact_past (h : p.Fits) (hu : u ≤ p.early) :
    p.lam u = 1-p.ε/(-u) := by
  have he : p.early < 0 := by unfold early; linarith [p.start]
  have hg (x : ℝ) (hx : x ∈ uIcc p.early u) :
      HasDerivAt (fun t => p.ε/(-t)) (p.price x) x := by
    rw [uIcc_of_ge hu] at hx
    have hh := p.ordered h
    have hn := hx.2.trans_lt he
    rw [p.live (hx.2.trans (hh.1.trans hh.2.1.le)),p.exact_rate hx.2]
    refine ((hasDerivAt_const x p.ε).div (hasDerivAt_id' x).neg (neg_ne_zero.mpr hn.ne)).congr_deriv ?_
    simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (p.price_cont.intervalIntegrable _ _)
  have hx : p.ε/(-p.early) = 4*p.ε/p.U := by
    unfold early
    have hp := p.start
    field_simp
    <;> ring
  unfold lam
  rw [hi,hx]
  ring
end Clock

#print axioms Clock.choose
#print axioms Clock.fits
#print axioms Clock.large
#print axioms Clock.exact_past
end SixBirdsBH.Singularity.Retirement
