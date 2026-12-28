import SixBirdsBH.Closure.Smoothness.StoppedEndpoints

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource.Mail
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Closure.Approximate.ReceiverClock PhysicalRealizationGeometry
open CompletedFlaggedBell GroupedBellRecords ReadoutReplacements
open scoped Matrix
open Set
set_option maxHeartbeats 1300000
variable {M h w s t : ℝ}

/-- Parallel classical signals on the declared prescribed geometry.
u is the outgoing label s for A and advanced time v for B. The
second coordinate parametrizes the null ray in its own chart. -/
def sign (b : Qubit) : ℝ := if b = 0 then -1 else 1
def shape (w s : ℝ) := max 0 (1 - (s/w)^2)
def line (b : Qubit) (centre w u _v : ℝ) := sign b * (shape w (u-centre))^2

theorem finite_width (hw : 0 < w) (b : Qubit) (c u y : ℝ) (hu : w ≤ |u-c|) :
    line b c w u y = 0 := by
  have ha := (one_le_div hw).mpr hu
  rw [← abs_of_pos hw,← abs_div] at ha
  have hh : 1 - ((u-c)/w)^2 ≤ 0 := by nlinarith [sq_abs ((u-c)/w)]
  simp [line,shape,max_eq_left hh]

/-- Short pulse, finite slope. The factor 4/w also bounds
the difference quotient between two labels across an edge. -/
theorem slope (hw : 0 < w) (b : Qubit) (c u v x y : ℝ) :
    |line b c w u x - line b c w v y| ≤ (4/w)*|u-v| := by
  let f (z : ℝ) := max 0 (1 - (z/w)^2)
  have bd (z : ℝ) : 0 ≤ f z ∧ f z ≤ 1 := by
    exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [sq_nonneg (z/w)])⟩
  have one (a d : ℝ) : f a - f d ≤ (2/w)*|a-d| := by
    have hr : 0 ≤ (2/w)*|a-d| := by positivity
    rcases le_total (1-(a/w)^2) 0 with ha|ha
    · simpa only [f,max_eq_left ha,zero_sub] using
        (show -f d ≤ (2/w)*|a-d| by linarith [(bd d).1])
    have hp : |a/w| ≤ 1 := by nlinarith [sq_abs (a/w),abs_nonneg (a/w)]
    by_cases h : |d/w| ≤ 1
    · have hq : |a/w+d/w| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      have hd := le_max_right (0:ℝ) (1-(d/w)^2)
      have h₂ : (d/w)^2-(a/w)^2 ≤ 2*(|a-d|/w) := by
        rw [sq_sub_sq]
        have hi := le_abs_self ((d/w+a/w)*(d/w-a/w))
        rw [abs_mul, add_comm,abs_sub_comm,← sub_div a d,abs_div (a-d) w,abs_of_pos hw] at hi
        linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ |a-d|/w by positivity)]
      unfold f
      rw [max_eq_right ha]
      linarith [show 2/w*|a-d| = 2*(|a-d|/w) by ring]
    · have hu : 1 - |a/w| ≤ |a-d|/w := by
        have h₀ := abs_sub_abs_le_abs_sub (d/w) (a/w)
        rw [abs_sub_comm,← sub_div a d,abs_div (a-d) w,abs_of_pos hw] at h₀
        linarith
      have hx := (bd d).1
      change max 0 (1-(a/w)^2) - f d ≤ _
      rw [max_eq_right ha]
      have he : 2/w*|a-d| = 2*(|a-d|/w) := by ring
      rw [he]
      nlinarith [sq_abs (a/w),sq_nonneg (1-|a/w|)]
  have he := one (u-c) (v-c)
  have hf := one (v-c) (u-c)
  rw [sub_sub_sub_cancel_right] at he hf
  rw [abs_sub_comm] at hf
  have dx : |f (u-c)-f (v-c)| ≤ 2/w*|u-v| := abs_le.mpr ⟨by linarith,he⟩
  have dy : |f (u-c)+f (v-c)| ≤ 2 :=
    abs_le.mpr (by constructor <;> linarith [(bd (u-c)).1,(bd (u-c)).2,(bd (v-c)).1,(bd (v-c)).2])
  change |sign b * f (u-c)^2 - sign b * f (v-c)^2| ≤ _
  rw [← mul_sub,sq_sub_sq,abs_mul,show |sign b| = 1 by unfold sign; split <;> norm_num,
    one_mul,abs_mul]
  exact (mul_le_mul dy dx (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

theorem carries (b : Qubit) (c w u y : ℝ) :
    HasDerivAt (line b c w u) 0 y := hasDerivAt_const _ _

def sample (z : ℝ) : Qubit := if z ≤ 0 then 0 else 1

theorem band (hw : 0 < w) (b : Qubit) (c u y e : ℝ) (hu : |u-c| ≤ w/4) (he : |e| ≤ 1/4) :
    sample (line b c w u y + e) = b := by
  have hh : |(u-c)/w| ≤ 1/4 := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    linarith
  have h₁ : 15/16 ≤ shape w (u-c) := le_max_of_le_right (by
    nlinarith [sq_abs ((u-c)/w),abs_nonneg ((u-c)/w)])
  have h₂ : 1/2 < (shape w (u-c))^2 := by nlinarith
  obtain ⟨hl,hr⟩ := abs_le.mp he
  fin_cases b <;> norm_num [sample,line,sign] <;> linarith

#print axioms sign
#print axioms shape
#print axioms line
#print axioms finite_width
#print axioms slope
#print axioms carries
#print axioms sample
#print axioms band
end SixBirdsBH.Closure.Smoothness.StoppedSource.Mail
