import SixBirdsBH.Singularity.FormationCenterMoments
import SixBirdsBH.Singularity.FormationLogRadius

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def cut (r : ℝ) := Real.smoothTransition (4*r-1)

theorem cut_bounds (r : ℝ) : cut r ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem cut_small {r : ℝ} (h : r ≤ 1/4) : cut r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_full {r : ℝ} (h : 1 ≤ r) : cut r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_diff : ContDiff ℝ 1 (fun r => cut r / r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x = 0
  · subst x
    refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)] with z hz
    rw [cut_small hz.le,zero_div]
  · have hc : ContDiff ℝ 1 cut := Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact hc.contDiffAt.div contDiffAt_id h

theorem shoulder_diff (L : ℝ) (hl : 16 ≤ L) :
    ContDiff ℝ 1 (fun y => shoulder L hl y / y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases le_or_gt x 0 with hx|hx
  · exact center L hl hx
  · exact front_pos L hl hx

theorem scaled_diff (L : ℝ) (hl : 16 ≤ L) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ 1 (fun r => a * shoulder L hl (r/a) / r) := by
  have hc := (shoulder_diff L hl).comp (contDiff_id.div_const a)
  convert hc using 1
  funext r
  simp only [Function.comp_apply,id_eq,div_div_eq_mul_div]
  ring

end Source
end Plant

#print axioms Plant.Source.cut_bounds
#print axioms Plant.Source.cut_small
#print axioms Plant.Source.cut_full
#print axioms Plant.Source.cut_diff
#print axioms Plant.Source.shoulder_diff
#print axioms Plant.Source.scaled_diff
end SixBirdsBH.Singularity.Formation
