import SixBirdsBH.Singularity.FormationLiteralAverages

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
variable (L : ℝ) (hl : 16 ≤ L) {x : ℝ}

/-- Divide by the physical radius *before* taking the log convolution. -/
theorem front_pos (hx : 0 < x) :
    ContDiffAt ℝ 1 (fun y => shoulder L hl y / y) x := by
  let g := fun t => written L (Real.exp t)/Real.exp t
  have hc : Continuous g := ((written_cont L).comp Real.continuous_exp).div
    Real.continuous_exp (fun t => (Real.exp_pos t).ne')
  refine (regular_log hc hx).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [shoulder_eq,← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [g]
  rw [Real.exp_sub,Real.exp_log hy]
  have := Real.exp_pos z
  field_simp

theorem ball_pos {a : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (fun y => Ball.mass (radii a) y / y) x := by
  let g := fun t => Ball.cap (Real.exp t) a
  have hc : Continuous g := by unfold g Ball.cap; fun_prop
  refine ((regular_log hc hx).div contDiffAt_id hx.ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [cap_eq]
  refine congrArg (fun z => z/y) (integral_congr_ae ?_)
  refine ae_of_all _ fun z => ?_
  dsimp only [g,Ball.cap]
  rw [Real.exp_sub,Real.exp_log hy,show y / Real.exp z / a = y / (a * Real.exp z) by ring]

theorem ball_diff {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (fun y => Ball.mass (radii a) y / y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases le_or_gt y 0 with hy|hy
  · have hh := shell ha
    refine (show ContDiffAt ℝ 1 (fun z : ℝ => Ball.moment (radii a) * z^2) y
      by fun_prop).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (hy.trans_lt hh.lo)] with z hz
    rw [hh.below hz.le]
    by_cases h : z = 0
    · simp [h]
    field_simp
  · exact ball_pos hy

theorem two_diff : ContDiff ℝ 1 (fun y => two y / y) := by
  have h := ((contDiff_const (c:=(7/10:ℝ))).mul (ball_diff (a:=9/5) (by norm_num))).add
    ((contDiff_const (c:=(3/10:ℝ))).mul (ball_diff (a:=17/5) (by norm_num)))
  convert h using 1
  funext y
  simp only [two,Pi.add_apply,Pi.mul_apply,div_eq_mul_inv]
  ring

end Source
end Plant

#print axioms Plant.Source.front_pos
#print axioms Plant.Source.ball_pos
#print axioms Plant.Source.ball_diff
#print axioms Plant.Source.two_diff
end SixBirdsBH.Singularity.Formation
