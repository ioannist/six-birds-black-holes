import SixBirdsBH.Singularity.RetirementFrozenSecond
import SixBirdsBH.Singularity.RetirementStockSlope

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open MatchedHistoryCoframeAndStock
namespace Frozen
variable (p : Frozen)
def scaledSlope (r : ℝ) := r^2*p.slope r

theorem clean_slope : (fun r =>
    (p.a*p.z r*p.X r^(-2-p.k)+(4*(p.A r/p.X r^2)+6*(p.D r/(p.X r^2*p.X r))) /
      (p.X r*(1-(p.x r+p.y r)))+
    (2*(p.A r/p.X r^2)+6*(p.D r/(p.X r^2*p.X r))) / (p.X r*p.J r)) / p.J r)
    =ᶠ[atTop] p.scaledSlope := by
  filter_upwards [p.branch,eventually_gt_atTop (0:ℝ)] with r h hr
  have hx : 0 < p.X r := zero_lt_one.trans_le h.1
  have ax : r*p.x r = p.A r/p.X r^2 := by
    rw [x,HA,H,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have dy : r*p.y r = p.D r/(p.X r^2*p.X r) := by
    rw [y,HD,H,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have zz : r^2 * r^(-2-p.k) = p.z r := by
    rw [← Real.rpow_two,← Real.rpow_add hr,show (2:ℝ)+(-2-p.k) = -p.k by ring,z]
  have split (a b : ℝ) : r^2*(a/(r*p.X r*b)) = (r*a)/(p.X r*b) := by
    rw [mul_assoc r,mul_comm r (p.X r*b),← div_div,← mul_div_assoc]
    field_simp
  rw [← ax,← dy,scaledSlope,slope,weylFixedLabelSlope,s,Real.mul_rpow hr.le hx.le,
    ← mul_div_assoc,mul_add,mul_add,split,split]
  rw [J,← zz]
  ring

theorem slope_first : CJet p.k p.scaledSlope 0 (-p.k*p.a) := by
  have h := p.X_second.one
  have t := p.J_second.one
  have a := p.A_second.one.div h.square (by norm_num)
  have b := p.D_second.one.div (h.square.mul h) (by norm_num)
  have c := ((CJet.const p.a).mul p.z_second.one).mul (h.rpow zero_lt_one (-2-p.k))
  have d := (((CJet.const 4).mul a).add ((CJet.const 6).mul b)).div (h.mul
    ((CJet.const 1).sub (p.x_second.one.add p.y_second.one))) (by norm_num)
  have e := (((CJet.const 2).mul a).add ((CJet.const 6).mul b)).div (h.mul t) (by norm_num)
  have m := (((c.add d).add e).div t zero_lt_one).swap p.clean_slope
  exact m.rule (by simp) (by simp; ring)

end Frozen

#print axioms Frozen.clean_slope
#print axioms Frozen.slope_first
end SixBirdsBH.Singularity.Retirement
