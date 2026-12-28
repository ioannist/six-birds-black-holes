import Mathlib.MeasureTheory.Measure.Haar.Unique
import SixBirdsBH.Singularity.FormationLiteralKernel
import SixBirdsBH.Singularity.FormationLiteralShoulder

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
variable (L : ℝ) (hl : 16 ≤ L)
def average : (repaired L hl).Smoothing where
  μ := radii 1
  law := prob 1
  span := by
    filter_upwards [(shell (a:=1) zero_lt_one).span] with r hr
    constructor <;> linarith [hr.1,hr.2]
  measure x _ := (measurable_id.mul ((written_cont L).measurable.comp
    (measurable_const.div measurable_id))).aestronglyMeasurable

def shoulder := (average L hl).P
def two (x : ℝ) :=
  7/10*Ball.mass (radii (9/5)) x + 3/10*Ball.mass (radii (17/5)) x

def blend {p : Plant} (hp : p.Q = two) : Blend p where
  A := radii (9/5)
  B := radii (17/5)
  first := prob _
  second := prob _
  inner := shell (by norm_num)
  outer := shell (by norm_num)
  profile r _ := by rw [hp]; rfl

theorem shoulder_eq (x : ℝ) : shoulder L hl x =
    ∫ t, φ t * (Real.exp t * written L (x/Real.exp t)) := by
  have hh : Measurable (fun y => y * written L (x/y)) :=
    measurable_id.mul ((written_cont L).measurable.comp (measurable_const.div measurable_id))
  simpa only [one_mul] using evaluate (a:=1) hh

theorem cap_eq (a x : ℝ) : Ball.mass (radii a) x =
    ∫ t, φ t * Ball.cap x (a*Real.exp t) := by
  apply evaluate
  unfold Ball.cap
  fun_prop

open scoped Convolution

theorem regular_log {g : ℝ → ℝ} (h : Continuous g) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (fun y => ∫ z, φ z * g (Real.log y - z)) x := by
  have hf : ContDiff ℝ 1 φ := bump.contDiff_normed (n:=1)
  have hc : HasCompactSupport φ := bump.hasCompactSupport_normed
  have hh : ContDiff ℝ 1 (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) :=
    hc.contDiff_convolution_left (n:=1) _ hf (h.locallyIntegrable (μ:=volume))
  exact hh.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')

end Source
end Plant

#print axioms Plant.Source.average
#print axioms Plant.Source.blend
#print axioms Plant.Source.shoulder_eq
#print axioms Plant.Source.cap_eq
#print axioms Plant.Source.regular_log
end SixBirdsBH.Singularity.Formation
