import SixBirdsBH.Singularity.FormationDiffuseBounds

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
namespace Profile
variable (s : Profile)

def axial (r : ℝ) := s.mass r / r
def small (r : ℝ) := s.mass r / r^2

theorem small_control (r : ℝ) : |s.small r| ≤ |r| := by
  by_cases h : r = 0
  · simp [small,h]
  rw [small,abs_div,abs_pow,div_le_iff₀ (by positivity)]
  exact (s.abs_mass r).trans (by ring_nf; exact le_rfl)

theorem at_axis : HasDerivAt s.axial 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto (fun r : ℝ => |r|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousWithinAt (x:=(0:ℝ)) (s:={0}ᶜ)).tendsto
  refine squeeze_zero_norm' (Eventually.of_forall fun x => ?_) h
  simp only [axial,zero_add,div_zero,sub_zero,smul_eq_mul,Real.norm_eq_abs]
  convert s.small_control x using 2
  unfold small
  ring

theorem center_derivative (x : ℝ) :
    HasDerivAt s.axial (x*s.shape x - s.small x) x := by
  by_cases h : x = 0
  · subst x
    simpa [small] using s.at_axis
  · refine ((s.dm x).div (hasDerivAt_id' x) h).congr_deriv ?_
    unfold small
    field_simp

theorem small_cont : Continuous s.small := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt,show s.small 0 = 0 by simp [small]]
    refine squeeze_zero_norm' (a:=fun r : ℝ => |r|) (Eventually.of_forall fun r => ?_) ?_
    · exact (Real.norm_eq_abs _).trans_le (s.small_control r)
    · simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto
  · exact s.mass_cont.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ h)

theorem axial_diff : ContDiff ℝ 1 s.axial := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (s.center_derivative x).differentiableAt,?_⟩
  rw [show deriv s.axial = fun x => x*s.shape x - s.small x from
    funext fun x => (s.center_derivative x).deriv]
  exact (continuous_id'.mul s.shape_cont).sub s.small_cont

end Profile

end Source
end Plant

#print axioms Plant.Source.Profile.small_control
#print axioms Plant.Source.Profile.at_axis
#print axioms Plant.Source.Profile.center_derivative
#print axioms Plant.Source.Profile.small_cont
#print axioms Plant.Source.Profile.axial_diff
end SixBirdsBH.Singularity.Formation
