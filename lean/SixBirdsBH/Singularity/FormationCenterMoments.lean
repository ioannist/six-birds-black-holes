import SixBirdsBH.Singularity.FormationLiteralAverages

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def moment (j : ℕ) := ∫ r : ℝ, 1/r^j ∂radii 1

theorem inverse (j : ℕ) :
    Integrable (fun r : ℝ => 1/r^j) (radii 1) := by
  refine (integrable_const (1/(3/4:ℝ)^j)).mono'
    (measurable_const.div (measurable_id.pow_const j)).aestronglyMeasurable ?_
  filter_upwards [(shell (a:=1) zero_lt_one).span] with r hr
  have hh : 3/4 ≤ r := by linarith [hr.1]
  have hp : 0 < r := by linarith
  rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hh j)

theorem origin (L : ℝ) (hl : 16 ≤ L) {x : ℝ} (hx : x ≤ 3/4) :
    shoulder L hl x = 2*x^3*moment 2 - x^5*moment 4 := by
  unfold moment
  rw [← integral_const_mul,← integral_const_mul,← integral_sub
    ((inverse 2).const_mul _) ((inverse 4).const_mul _)]
  change (∫ r, r*written L (x/r) ∂radii 1) = _
  apply integral_congr_ae
  filter_upwards [(shell (a:=1) zero_lt_one).span] with r hr
  have hp : 0 < r := by linarith [hr.1]
  rw [written,if_pos ((div_le_one hp).mpr (by linarith [hr.1]))]
  field_simp

theorem center (L : ℝ) (hl : 16 ≤ L) {x : ℝ} (hx : x ≤ 0) :
    ContDiffAt ℝ 1 (fun y => shoulder L hl y / y) x := by
  refine (show ContDiffAt ℝ 1 (fun y : ℝ => 2*y^2*moment 2 - y^4*moment 4) x by
    fun_prop).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds (show x < 3/4 by linarith)] with z hz
  rw [origin L hl hz.le]
  by_cases h : z = 0
  · simp [h]
  field_simp

end Source
end Plant

#print axioms Plant.Source.inverse
#print axioms Plant.Source.origin
#print axioms Plant.Source.center
end SixBirdsBH.Singularity.Formation
