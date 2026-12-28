import SixBirdsBH.Singularity.FormationShoulder

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant
namespace Core
open MeasureTheory

structure Smoothing (a : Core) where
  μ : Measure ℝ
  law : IsProbabilityMeasure μ
  span : ∀ᵐ r ∂μ, r ∈ Icc (3/4:ℝ) (5/4)
  measure : ∀ x ≥ 0, AEStronglyMeasurable (fun r => r*a.f (x/r)) μ

namespace Smoothing
variable {a : Core} (s : Smoothing a)

def P (x : ℝ) := ∫ r, r*a.f (x/r) ∂s.μ
def total := s.P (3*a.L)

theorem prices {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ s.P x ∧ s.P x ≤ x ∧ s.P x ≤ s.total ∧ s.P x ≤ 10 := by
  letI := s.law
  have hp : ∀ᵐ r ∂s.μ, 0 ≤ r*a.f (x/r) ∧ r*a.f (x/r) ≤ x ∧
      r*a.f (x/r) ≤ r*a.f (3*a.L/r) ∧ r*a.f (x/r) ≤ 10 := by
    filter_upwards [s.span] with r hr
    have hr' : 0 < r := by linarith [hr.1]
    have hi : 2*a.L ≤ 3*a.L/r := by
      rw [le_div_iff₀ hr']
      nlinarith only [hr.2,a.large]
    obtain ⟨hl,hu,hh,hq⟩ := a.bounds (div_nonneg hx hr'.le)
    rw [a.constant hi]
    refine ⟨mul_nonneg hr'.le hl,?_,mul_le_mul_of_nonneg_left hh hr'.le,?_⟩
    · simpa only [mul_div_cancel₀ _ hr'.ne'] using mul_le_mul_of_nonneg_left hu hr'.le
    · linarith only [mul_le_mul_of_nonneg_left hq hr'.le,hr.2]
  have hi (z : ℝ) (hz : 0 ≤ z) : Integrable (fun r => r*a.f (z/r)) s.μ := by
    refine (integrable_const (10:ℝ)).mono' (s.measure z hz) ?_
    filter_upwards [s.span] with r hr
    have hr' : 0 < r := by linarith [hr.1]
    have h := a.bounds (div_nonneg hz hr'.le)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr'.le h.1)]
    linarith only [mul_le_mul_of_nonneg_left h.2.2.2 hr'.le,hr.2]
  refine ⟨integral_nonneg_of_ae (hp.mono fun _ h => h.1),?_,?_,?_⟩
  · simpa [P] using integral_mono_ae (hi x hx) (integrable_const x) (hp.mono fun _ h => h.2.1)
  · exact integral_mono_ae (hi x hx) (hi _ (by linarith [a.large]))
      (hp.mono fun _ h => h.2.2.1)
  · simpa [P] using integral_mono_ae (hi x hx) (integrable_const 10) (hp.mono fun _ h => h.2.2.2)

theorem linear {x : ℝ} (hx : x ∈ Icc (2:ℝ) 3) : s.P x = x := by
  letI := s.law
  have he : (fun r => r*a.f (x/r)) =ᵐ[s.μ] (fun _ => x) := by
    filter_upwards [s.span] with r hr
    have hr' : 0 < r := by linarith [hr.1]
    have hy : x/r ∈ Icc (1:ℝ) 4 :=
      ⟨(le_div_iff₀ hr').mpr (by linarith [hr.2,hx.1]),
       (div_le_iff₀ hr').mpr (by linarith [hr.1,hx.2])⟩
    rw [a.center _ hy,mul_div_cancel₀ _ hr'.ne']
  simp [P,integral_congr_ae he]

theorem constant {x : ℝ} (hx : 3*a.L ≤ x) : s.P x = s.total := by
  unfold total P
  apply integral_congr_ae
  filter_upwards [s.span] with r hr
  have hr' : 0 < r := by linarith [hr.1]
  have hi : 2*a.L ≤ 3*a.L/r := by
    rw [le_div_iff₀ hr']
    nlinarith only [hr.2,a.large]
  rw [a.constant (hi.trans (div_le_div_of_nonneg_right hx hr'.le)),a.constant hi]

theorem reserve : 4*s.total < 3*a.L := by
  have h := (s.prices (x:=3*a.L) (by linarith [a.large])).2.2.2
  unfold total
  linarith [a.large]

end Smoothing
end Core
end Plant

#print axioms Plant.Core.Smoothing.prices
#print axioms Plant.Core.Smoothing.linear
#print axioms Plant.Core.Smoothing.constant
#print axioms Plant.Core.Smoothing.reserve
end SixBirdsBH.Singularity.Formation
