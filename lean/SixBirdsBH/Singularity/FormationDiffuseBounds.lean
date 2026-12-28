import SixBirdsBH.Singularity.FormationDiffuseStock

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

theorem mass_mono : Monotone s.mass := by
  apply monotone_of_deriv_nonneg (fun x => (s.dm x).differentiableAt)
  intro x
  rw [(s.dm x).deriv]
  exact mul_nonneg (sq_nonneg _) (s.shape_bounds _).1.le

theorem nonzero {x : ℝ} (hx : 0 < x) : 0 < s.mass x := by
  have hh : StrictMonoOn s.mass (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) s.mass_cont.continuousOn ?_
    intro z hz
    rw [interior_Ici] at hz
    rw [(s.dm z).deriv]
    exact mul_pos (pow_pos hz 2) (s.shape_bounds z).1
  simpa only [mass,intervalIntegral.integral_same] using hh
    (show (0:ℝ) ∈ Ici 0 by simp) (show x ∈ Ici (0:ℝ) from hx.le) hx

theorem mass_zero : s.mass 0 = 0 := by simp [mass]
theorem loss_zero : s.loss 0 = 0 := by simp [loss]

theorem cubic : Monotone (fun x => x^3/3-s.mass x) := by
  have hh (x : ℝ) : HasDerivAt (fun y => y^3/3-s.mass y) (x^2-x^2*s.shape x) x := by
    refine ((((hasDerivAt_id' x).pow 3).div_const 3).sub (s.dm x)).congr_deriv ?_
    norm_num
  apply monotone_of_deriv_nonneg (fun x => (hh x).differentiableAt)
  intro x
  rw [(hh x).deriv]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (sq_nonneg _) (s.shape_bounds x).2)

theorem abs_mass (x : ℝ) : |s.mass x| ≤ |x|^3 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg ((s.mass_zero).symm.le.trans (s.mass_mono h)),abs_of_nonneg h]
    have he := s.cubic h
    simp only [s.mass_zero] at he
    linarith [pow_nonneg h 3]
  · rw [abs_of_nonpos ((s.mass_mono h).trans s.mass_zero.le),abs_of_nonpos h]
    have he := s.cubic h
    simp only [s.mass_zero] at he
    linarith [pow_nonneg (neg_nonneg.mpr h) 3]

theorem loss_mono : MonotoneOn s.loss (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) s.loss_cont.continuousOn
    (fun z _ => (s.dl z).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  rw [(s.dl z).deriv]
  exact mul_nonneg (interior_subset hz) (s.shape_bounds _).1.le

theorem stock_pos : 0 < s.amount := by
  have h := s.nonzero (show (0:ℝ)<16 by norm_num)
  have := s.slow.1
  unfold amount tailMass
  positivity

theorem beyond : 0 < s.tailLoss := by
  have := s.slow.1
  unfold tailLoss
  positivity

theorem charge {x : ℝ} (hx : x ∈ Icc (0:ℝ) 16) :
    s.due x ∈ Icc s.tailLoss s.debit := by
  have hl := s.loss_mono (show (0:ℝ) ∈ Ici 0 by simp) hx.1 hx.1
  have hu := s.loss_mono hx.1 (show (16:ℝ) ∈ Ici 0 by norm_num) hx.2
  rw [s.loss_zero] at hl
  unfold due debit
  constructor <;> linarith

end Profile

end Source
end Plant

#print axioms Plant.Source.Profile.mass_mono
#print axioms Plant.Source.Profile.nonzero
#print axioms Plant.Source.Profile.mass_zero
#print axioms Plant.Source.Profile.loss_zero
#print axioms Plant.Source.Profile.cubic
#print axioms Plant.Source.Profile.abs_mass
#print axioms Plant.Source.Profile.loss_mono
#print axioms Plant.Source.Profile.stock_pos
#print axioms Plant.Source.Profile.beyond
#print axioms Plant.Source.Profile.charge
end SixBirdsBH.Singularity.Formation
