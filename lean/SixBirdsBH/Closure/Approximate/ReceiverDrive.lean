import SixBirdsBH.Closure.Approximate.ReceiverNumericCap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open ReceiverNumericCap MeasureTheory
def area := ∫ z in Ioo (0:ℝ) 1, receiverBump z
def drive (t d u : ℝ) := receiverBump ((u-t)/d)/area/d
def rate (N : ℝ → ℝ) (t d u : ℝ) := drive t d u / N u

theorem area_pos : 0 < area :=
  smooth_bump_drive_and_early_reservation.2.2.2.2.2.1

theorem glued (x : ℝ) : receiverBump x = expNegInvGlue (x*(1-x)) := by
  by_cases hx : 0 < x ∧ x < 1
  · have hh : 0 < x*(1-x) := mul_pos hx.1 (sub_pos.mpr hx.2)
    simp [receiverBump,hx,expNegInvGlue,not_le.mpr hh,div_eq_mul_inv]
  have hh : x*(1-x) ≤ 0 := by
    rcases le_or_gt x 0 with h|h
    · nlinarith
    · have h₁ : 1 ≤ x := le_of_not_gt (fun h₂ => hx ⟨h,h₂⟩)
      nlinarith
  rw [receiverBump,if_neg hx,expNegInvGlue.zero_of_nonpos hh]

theorem smooth (t d : ℝ) : ContDiff ℝ ∞ (drive t d) := by
  simp only [show drive t d = fun y => expNegInvGlue (((y-t)/d)*(1-(y-t)/d))/area/d from
    funext fun _ => by rw [drive,glued]]
  exact ((expNegInvGlue.contDiff.comp
    (show ContDiff ℝ ∞ (fun y : ℝ => ((y-t)/d)*(1-(y-t)/d)) from by fun_prop)).div_const _).div_const _

theorem endpoints (t d : ℝ) (hd : 0 < d) :
    drive t d t = 0 ∧ drive t d (t+d) = 0 := by
  simp [drive,receiverBump,hd.ne']

theorem normalized (t : ℝ) (hd : 0 < d) :
    (∫ x in t..t+d, drive t d x) = 1 := by
  simp only [drive,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_sub_right (fun x => receiverBump (x/d)) t,
    sub_self,add_sub_cancel_left,intervalIntegral.integral_comp_div receiverBump hd.ne',
    zero_div,div_self hd.ne',intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,smul_eq_mul]
  change d*area/area/d = 1
  rw [mul_div_cancel_right₀ _ area_pos.ne',div_self hd.ne']

theorem capped (hd : 0 < d) (N : ℝ → ℝ) (hu : 0 < N u) (t a : ℝ)
    (ha : 0 ≤ a) (hc : a ≤ 2*π) :
    0 ≤ rate N t d u ∧ rate N t d u * N u = drive t d u ∧
      a * rate N t d u ≤ 16*π/(d*N u) := by
  have hh : 0 ≤ receiverBump ((u-t)/d) :=
    (smooth_bump_drive_and_early_reservation.2.1 _).1
  have hb : receiverBump ((u-t)/d) / area < 8 :=
    smooth_bump_drive_and_early_reservation.2.2.2.2.2.2.1 _
  have hp := area_pos
  unfold rate drive
  refine ⟨by positivity,div_mul_cancel₀ _ hu.ne',?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul hc hb.le (by positivity) (by positivity)).trans (by linarith)) (by positivity)

#print axioms area_pos
#print axioms glued
#print axioms smooth
#print axioms endpoints
#print axioms normalized
#print axioms capped
end SixBirdsBH.Closure.Approximate.ReceiverClock
