import SixBirdsBH.Singularity.FormationRegularizedProfiles

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Source
open MeasureTheory
def switchBump : ContDiffBump (3:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def ψ := switchBump.normed volume
def θ (x : ℝ) := 1-∫ y in (2:ℝ)..x, ψ y

theorem ψ_cont : Continuous ψ := switchBump.continuous_normed
theorem ψ_bounds (x : ℝ) : ψ x ∈ Icc (0:ℝ) 1 := by
  refine ⟨switchBump.nonneg_normed _,?_⟩
  have he := switchBump.normed_le_div_measure_closedBall_rIn volume x
  norm_num [Measure.real,Real.volume_closedBall,switchBump] at he
  exact he

theorem ψ_support : Function.support ψ ⊆ Ioo (2:ℝ) 4 := by
  rw [ψ,switchBump.support_normed_eq]
  intro y hy
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
  change -1 < y-3 ∧ y-3 < 1 at hy
  constructor <;> linarith

theorem θ_deriv (x : ℝ) : HasDerivAt θ (-ψ x) x :=
  (primitive ψ_cont 2 x).const_sub 1

theorem θ_cont : Continuous θ :=
  continuous_iff_continuousAt.mpr fun x => (θ_deriv x).continuousAt

theorem θ_early {x : ℝ} (h : x ≤ 2) : θ x = 1 := by
  have he : EqOn ψ (fun _ => 0) (uIcc 2 x) := by
    rw [uIcc_of_ge h]
    intro z hz
    exact by_contra fun hh => (ψ_support hh).1.not_ge hz.2
  rw [θ,intervalIntegral.integral_congr he]
  simp

theorem θ_late {x : ℝ} (h : 4 ≤ x) : θ x = 0 := by
  have he : Function.support ψ ⊆ Ioc (2:ℝ) x :=
    fun z hz => ⟨(ψ_support hz).1,(ψ_support hz).2.le.trans h⟩
  rw [θ,intervalIntegral.integral_of_le (by linarith),setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by_contra fun hh => hz (he hh)),ψ,switchBump.integral_normed,sub_self]

theorem θ_anti : Antitone θ := by
  apply antitone_of_deriv_nonpos (fun x => (θ_deriv x).differentiableAt)
  intro x
  rw [(θ_deriv x).deriv]
  exact neg_nonpos.mpr (ψ_bounds x).1

theorem θ_bounds (x : ℝ) : θ x ∈ Icc (0:ℝ) 1 := by
  rcases le_total x 2 with h|h
  · rw [θ_early h]; exact right_mem_Icc.mpr zero_le_one
  rcases le_total x 4 with g|g
  · exact ⟨(θ_late le_rfl).symm.le.trans (θ_anti g),(θ_anti h).trans (θ_early le_rfl).le⟩
  · rw [θ_late g]; exact left_mem_Icc.mpr zero_le_one

theorem θ_slope {x : ℝ} (h : 2 ≤ x) : 0 < 2*x + deriv θ x := by
  rw [(θ_deriv x).deriv]
  linarith [(ψ_bounds x).2]

end Source
end Plant

#print axioms Plant.Source.ψ_cont
#print axioms Plant.Source.ψ_bounds
#print axioms Plant.Source.ψ_support
#print axioms Plant.Source.θ_deriv
#print axioms Plant.Source.θ_cont
#print axioms Plant.Source.θ_early
#print axioms Plant.Source.θ_late
#print axioms Plant.Source.θ_anti
#print axioms Plant.Source.θ_bounds
#print axioms Plant.Source.θ_slope
end SixBirdsBH.Singularity.Formation
