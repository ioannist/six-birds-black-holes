import SixBirdsBH.Singularity.MatchedSourceFronts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Replay
variable {a b k : ℝ} {u u₁ : ℝ → ℝ}
def scale : ℝ := Real.sqrt (4/(151/630))/2
def q (u : ℝ → ℝ) := wave (fun _ => scale) u
def r (u : ℝ → ℝ) (k : ℝ) := wave (fun x => (u x+k)*scale) u
def momentumQ (u u₁ : ℝ → ℝ) := fun y => -one (fun _ => scale) (fun _ => 0) u u₁ y
def momentumR (u u₁ : ℝ → ℝ) (k : ℝ) :=
  fun y => -one (fun x => (u x+k)*scale) (fun x => u₁ x*scale) u u₁ y

theorem skew (u u₁ : ℝ → ℝ) (k y : ℝ) :
    q u y * momentumR u u₁ k y - r u k y * momentumQ u u₁ y =
    -scale^2 * ((cubic (u y))^2*u₁ y) := by
  unfold q r wave momentumQ momentumR one
  ring

/-- hraw is exactly the first integral of check_matched_source_rows.spline. -/
theorem oriented (hraw : (∫ x in (-1:ℝ)..1, cubic x ^ 2) = 151/630)
    (hab : a ≤ b) (ha : u a = 1) (hb : u b = -1)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u₁ x) x)
    (h₁ : ContinuousOn u₁ (Icc a b)) (k : ℝ) :
    (∫ y in a..b, q u y * momentumR u u₁ k y - r u k y * momentumQ u u₁ y) = 1 := by
  have hc : Continuous cubic := continuous_iff_continuousAt.mpr fun x =>
    (cubic_deriv x).continuousAt
  have h := intervalIntegral.integral_comp_mul_deriv (f:=u) (f':=u₁) (a:=a) (b:=b)
    (g:=fun x => cubic x ^ 2) (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]) (hc.pow 2)
  rw [ha,hb] at h
  rw [intervalIntegral.integral_symm] at hraw
  rw [show (∫ x in (1:ℝ)..-1, cubic x ^ 2) = -(151/630) by linarith] at h
  simp only [skew,intervalIntegral.integral_const_mul]
  change -scale^2 * (∫ x in a..b, ((fun z => cubic z ^ 2) ∘ u) x * u₁ x) = 1
  rw [h,scale,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4/(151/630))]
  norm_num
end Replay

#print axioms Replay.skew
#print axioms Replay.oriented
end SixBirdsBH.Singularity.MatchedSource
