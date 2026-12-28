import SixBirdsBH.Singularity.RetirementInside
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
def weighted (g : ℝ → ℝ) (r : ℝ) := r^2*g r
def ball (g : ℝ → ℝ) (r : ℝ) := ∫ x in (0:ℝ)..r, weighted g x

theorem finite {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g)
    (ht : ∀ s, g s ∈ Icc (0:ℝ) C) (r : ℝ) : IntervalIntegrable (weighted g) volume 0 r := by
  rw [intervalIntegrable_iff]
  have hi : Continuous (fun x : ℝ => x^2*C) := (continuous_id'.pow _).mul continuous_const
  refine hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self |>.mono'
    (((measurable_id.pow_const 2).mul hg).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,weighted,abs_of_nonneg (mul_nonneg (sq_nonneg _) (ht _).1)]
  exact mul_le_mul_of_nonneg_left (ht _).2 (sq_nonneg _)

theorem ball_bounds {g : ℝ → ℝ} {C : ℝ} (hg : Measurable g)
    (ht : ∀ s, g s ∈ Icc (0:ℝ) C) (hr : 0 ≤ r) :
    ball g r ∈ Icc (0:ℝ) (r^3/3*C) := by
  have hc : Continuous (fun x : ℝ => x^2*C) := (continuous_id'.pow _).mul continuous_const
  have he := intervalIntegral.integral_mono_on (μ:=volume) hr (finite hg ht r)
    (hc.intervalIntegrable _ _) (fun x _ => mul_le_mul_of_nonneg_left (ht x).2 (sq_nonneg x))
  rw [intervalIntegral.integral_mul_const,integral_pow] at he
  refine ⟨intervalIntegral.integral_nonneg_of_forall hr (fun x =>
    mul_nonneg (sq_nonneg _) (ht x).1),?_⟩
  norm_num [ball] at he ⊢
  exact he

theorem cap_size (hb : 0 < b) : b^3/192 ≤ ball (cap b) b := by
  have hf := finite (cap_cont b).measurable (cap_range b) b
  have hs : b/4 ≤ b := by linarith
  have hz : 0 ≤ b/4 := by linarith
  have hh : ∀ x, 0 ≤ weighted (cap b) x := fun x => mul_nonneg (sq_nonneg _) (cap_range _ _).1
  have he := intervalIntegral.integral_mono_interval (le_refl 0) hz hs
    (Eventually.of_forall hh) hf
  have ha : EqOn (weighted (cap b)) (fun x => x^2) (uIcc 0 (b/4)) := by
    rw [uIcc_of_le hz]
    intro x hx
    simp [weighted,(inside hb hx.2).2.1]
  rw [intervalIntegral.integral_congr ha,integral_pow] at he
  refine le_trans (le_of_eq ?_) he
  norm_num
  <;> ring
end Wide

#print axioms Wide.finite
#print axioms Wide.ball_bounds
#print axioms Wide.cap_size
end SixBirdsBH.Singularity.Retirement
