import SixBirdsBH.Singularity.RetirementMovingPressure

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Frozen
open Real
variable (p : Frozen)

def margin := min (p.d*p.k/4) (p.a/16)

theorem margin_pos : 0 < p.margin := lt_min (by have := p.deficit; have := p.small.1; positivity)
  (by have := p.lapse; positivity)

/-- The three physical rows use the very same fading multiplier S.
    In the NN row the positive outgoing flux has its own normalization. -/
theorem weights : ∀ᶠ r in atTop, ∀ S C B J : ℝ, 0 ≤ S → 1/2 ≤ C →
    B ∈ Ioc (0:ℝ) 2 → 0 ≤ J →
    let W := S*r^(-3-p.k)
    p.margin*W ≤ S*p.density r/(2*r^2) ∧
    p.margin*W ≤ 2*(S*p.slope r)/r ∧
    p.margin*W + J/r^2 ≤ C^2*(S*p.slope r)/(2*r) + 2*J/(B*r^2) := by
  have hd := p.density_limit.eventually (lt_mem_nhds (half_lt_self (mul_pos p.deficit p.small.1)))
  have hs := p.slope_limit.eventually (lt_mem_nhds (half_lt_self p.lapse))
  filter_upwards [hd,hs,eventually_gt_atTop (0:ℝ)] with r h₁ h₂ hr
  intro S C B J hS hC hB hJ W
  have hw : 0 ≤ W := by unfold W; positivity
  have hm := mul_le_mul_of_nonneg_right (min_le_left (p.d*p.k/4) (p.a/16)) hw
  have hf := mul_le_mul_of_nonneg_right (min_le_right (p.d*p.k/4) (p.a/16)) hw
  have hd' : p.d*p.k/4*W ≤ S*p.density r/(2*r^2) := by
    refine le_trans (b:=((r^(1+p.k)*p.density r)/2)*W)
      (mul_le_mul_of_nonneg_right (by linarith) hw) ?_
    unfold W
    rw [show r^(1+p.k)*p.density r/2*(S*r^(-3-p.k)) =
      S*p.density r/2*(r^(1+p.k)*r^(-3-p.k)) by ring,← Real.rpow_add hr,
      show 1+p.k+(-3-p.k) = -(2:ℝ) by ring,Real.rpow_neg hr.le,Real.rpow_two]
    exact le_of_eq (by field_simp)
  have hf' : p.a/16*W ≤ S*p.slope r/(8*r) := by
    refine le_trans (b:=((r^(2+p.k)*p.slope r)/8)*W)
      (mul_le_mul_of_nonneg_right (by linarith) hw) ?_
    unfold W
    rw [show r^(2+p.k)*p.slope r/8*(S*r^(-3-p.k)) =
      S*p.slope r/8*(r^(2+p.k)*r^(-3-p.k)) by ring,← Real.rpow_add hr,
      show 2+p.k+(-3-p.k) = -(1:ℝ) by ring,Real.rpow_neg hr.le,Real.rpow_one]
    exact le_of_eq (by field_simp)
  have h₀ : 0 ≤ S*p.slope r := mul_nonneg hS (le_of_lt (pos_of_mul_pos_right
    ((half_pos p.lapse).trans h₂) (by positivity)))
  have hb := hB.1
  refine ⟨hm.trans hd', (hf.trans hf').trans ?_,add_le_add ((hf.trans hf').trans ?_) ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hr]
    linarith [mul_nonneg h₀ hr.le]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)/4 ≤ C^2 by nlinarith)
      (mul_nonneg h₀ hr.le)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hB.2 (show 0 ≤ J*r^2 by positivity)]
end Frozen

#print axioms Frozen.margin
#print axioms Frozen.margin_pos
#print axioms Frozen.weights
end SixBirdsBH.Singularity.Retirement
