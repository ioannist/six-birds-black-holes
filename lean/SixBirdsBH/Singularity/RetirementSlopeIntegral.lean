import SixBirdsBH.Singularity.RetirementStockSlope
import SixBirdsBH.Singularity.BondiRetirement

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

open SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
namespace Frozen
variable (p : Frozen) {r : ℝ}
theorem slope_cont : ∀ᶠ r in atTop, ContinuousAt p.slope r := by
  filter_upwards [p.x_jet.smooth,p.y_jet.smooth,p.X_jet.smooth,p.relative,
    p.branch,eventually_gt_atTop (0:ℝ)] with r hu hv hw hh hb hr
  have hx := hu.continuousAt
  have hy := hv.continuousAt
  have hs : ContinuousAt p.s r := continuousAt_id.mul hw.continuousAt
  have h₀ := (p.location hr hb).1
  have h₁ : 0 < 1-(p.x r+p.y r) := by linarith [hh.2.2.1]
  have h₂ : 0 < 1+p.x r+2*p.y r := by linarith [hh.1,hh.2.1]
  have hJ : ContinuousAt p.J r := (continuousAt_const.add hx).add (continuousAt_const.mul hy)
  exact ((((continuousAt_const.mul (hs.rpow_const (Or.inl h₀.ne'))).add
    (((continuousAt_const.mul hx).add (continuousAt_const.mul hy)).div
      (hs.mul (continuousAt_const.sub (hx.add hy))) (mul_pos h₀ h₁).ne')).add
    (((continuousAt_const.mul hx).add (continuousAt_const.mul hy)).div
      (hs.mul hJ) (mul_pos h₀ h₂).ne')).div hJ h₂.ne')

theorem slope_integral : ∀ᶠ R in atTop, 0 < R ∧
    ContinuousOn p.slope (Ioi R) ∧ IntegrableOn p.slope (Ioi R) ∧
    ∀ r ≥ R, 0 < p.slope r := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (p.slope_cont.and p.slope_bound)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop B] with R hr ht
  have he : ContinuousOn p.slope (Ioi R) :=
    fun r h => (hB _ (ht.trans h.le)).1.continuousWithinAt
  refine ⟨hr,he,?_,fun _ h => (hB _ (ht.trans h)).2.1⟩
  have hk := p.small.1
  have h₁ := (integrableOn_Ioi_rpow_of_lt (by linarith : -2-p.k < -1) hr).const_mul p.a
  have h₂ := (integrableOn_Ioi_rpow_of_lt (by linarith : -2-2*p.k < -1) hr).const_mul p.charge
  refine (h₁.add h₂).mono' (he.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hx
  obtain ⟨hh,hv,_⟩ := (hB _ (ht.trans hx.le)).2
  rw [Real.norm_eq_abs,abs_of_pos hh]
  exact sub_le_iff_le_add'.mp (abs_le.mp hv).2
end Frozen

#print axioms Frozen.slope_cont
#print axioms Frozen.slope_integral
end SixBirdsBH.Singularity.Retirement
