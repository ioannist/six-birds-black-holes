import SixBirdsBH.Singularity.FormationAveraging
import SixBirdsBH.Singularity.FormationBlend
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
open scoped ENNReal

def bump : ContDiffBump (0:ℝ) := ⟨1/8000,1/4000,by norm_num,by norm_num⟩
def φ := bump.normed volume
def law : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (φ x)
def radii (a : ℝ) := law.map (fun x => a * Real.exp x)

theorem density_cont : Continuous φ := bump.continuous_normed
theorem density_pos (x : ℝ) : 0 ≤ φ x := bump.nonneg_normed x

instance unit : IsProbabilityMeasure law := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,φ,
    ← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed
      (ae_of_all _ density_pos),bump.integral_normed,ENNReal.ofReal_one]

instance prob (a : ℝ) : IsProbabilityMeasure (radii a) :=
  Measure.isProbabilityMeasure_map (continuous_const.mul Real.continuous_exp).aemeasurable

theorem support : ∀ᵐ z ∂law, |z| < 1/4000 := by
  rw [law,ae_withDensity_iff density_cont.measurable.ennreal_ofReal]
  refine ae_of_all _ fun z hz => ?_
  have h : z ∈ Function.support (bump.normed volume) :=
    fun h => hz (by rw [φ,h,ENNReal.ofReal_zero])
  rw [bump.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at h
  exact h

theorem shell {a : ℝ} (ha : 0 < a) : Ball.Shell (radii a) a := by
  refine ⟨ha,?_⟩
  apply (ae_map_iff (f:=fun x => a * Real.exp x)
    (continuous_const.mul Real.continuous_exp).aemeasurable (p:=fun y => y ∈
      Icc (a*(1-1/1000)) (a*(1+1/1000))) measurableSet_Icc).mpr
  filter_upwards [support] with z hz
  obtain ⟨hl,hu⟩ := abs_lt.mp hz
  refine ⟨mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp z]) ha.le,
    mul_le_mul_of_nonneg_left ?_ ha.le⟩
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  linarith [mul_lt_mul_of_pos_right hu (Real.exp_pos z),Real.exp_pos z]

theorem evaluate {a : ℝ} {F : ℝ → ℝ} (h : Measurable F) :
    (∫ y, F y ∂radii a) = ∫ z, φ z * F (a * Real.exp z) := by
  rw [radii,integral_map (φ:=fun x => a * Real.exp x) (continuous_const.mul Real.continuous_exp).aemeasurable
    h.aestronglyMeasurable,law,integral_withDensity_eq_integral_toReal_smul
      density_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _),smul_eq_mul]

end Source
end Plant

#print axioms Plant.Source.density_cont
#print axioms Plant.Source.density_pos
#print axioms Plant.Source.unit
#print axioms Plant.Source.prob
#print axioms Plant.Source.support
#print axioms Plant.Source.shell
#print axioms Plant.Source.evaluate
end SixBirdsBH.Singularity.Formation
