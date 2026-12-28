import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
open Real
set_option maxHeartbeats 850000
variable {x t : ℝ}

/-- Frequency is measured in units of πν. The formula at zero
is its removable value, with no deletion of a band. -/
def occupation (x : ℝ) :=
  if x = 0 then (1:ℝ)/2 else x * (5*cosh x - 3)/(4*sinh x)

theorem centre : 1 < log 3 ∧ cosh (log 3) = 5/3 ∧ sinh (log 3) = 4/3 := by
  refine ⟨(lt_log_iff_exp_lt (by norm_num)).2 exp_one_lt_three,?_⟩
  norm_num [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log]

theorem sinh_tangent (ht : 0 ≤ t) : sinh t ≤ t * cosh t := by
  have hd (x : ℝ) : HasDerivAt (fun z => z * cosh z - sinh z) (x*sinh x) x := by
    convert ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
    (f:=fun z => z*cosh z - sinh z) (f':=fun z => z*sinh z)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).hasDerivWithinAt) (fun z hz =>
      mul_nonneg (Set.mem_Ici.mp (interior_subset hz))
        (sinh_nonneg_iff.mpr (interior_subset hz)))
  simpa [sub_nonneg] using hm (Set.self_mem_Ici) ht ht

theorem cosine_remainder (ht : 0 ≤ t) :
    2*(cosh t - 1) ≤ t*sinh t := by
  have hp := mul_le_mul_of_nonneg_right (sinh_tangent (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)))
    (sinh_nonneg_iff.mpr (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)))
  calc
    _ = 2*(cosh (2*(t/2)) - 1) := by ring_nf
    _ ≤ t*sinh (2*(t/2)) := by
      rw [cosh_two_mul,sinh_two_mul,cosh_sq]
      linarith
    _ = _ := by ring_nf

theorem scale (ht : 0 ≤ t) (hx : t ≤ x) : x * sinh t ≤ t*sinh x := by
  have hd := sub_nonneg.mpr hx
  have h₁ := mul_le_mul_of_nonneg_left (one_le_cosh (x-t)) (sinh_nonneg_iff.mpr ht)
  have h₂ := mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hd) (cosh_pos t).le
  have h₃ : sinh t + cosh t * (x-t) ≤ sinh x := by
    have H := sinh_add t (x-t)
    rw [show t+(x-t) = x by ring] at H
    linarith
  linarith [mul_le_mul_of_nonneg_left h₃ ht,
    mul_le_mul_of_nonneg_left (sinh_tangent ht) hd]

theorem both_sides (hx : 0 ≤ x) :
    x * sinh |x-log 3| ≤ (5/3)*|x-log 3| * sinh x := by
  have ha := centre.1
  rcases le_total (log 3) x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have he := scale (sub_nonneg.mpr h) (show x-log 3 ≤ x by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr h) (sinh_nonneg_iff.mpr hx)]
  · have hb : |x - log 3| ≤ log 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc := cosh_le_cosh.mpr (show |(|x-log 3|)| ≤ |log 3| by
      rw [abs_abs,abs_of_pos (show 0 < log 3 by linarith)]
      exact hb)
    rw [centre.2.1] at hc
    have hs := (sinh_tangent (abs_nonneg (x-log 3))).trans
      (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hs hx).trans
      (by linarith [mul_le_mul_of_nonneg_left (self_le_sinh_iff.mpr hx) (abs_nonneg (x-log 3))])

theorem one_side (hx : 0 ≤ x) :
    occupation x ≤ x + 5/8 * (x-log 3)^2 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [occupation,if_pos rfl]
    nlinarith [centre.1]
  rw [occupation,if_neg h.ne',div_le_iff₀ (by exact mul_pos (by norm_num) (sinh_pos_iff.mpr h))]
  have hc := cosine_remainder (abs_nonneg (x-log 3))
  rw [cosh_abs,cosh_sub,centre.2.1,centre.2.2] at hc
  have hb := mul_le_mul_of_nonneg_right (both_sides hx) (abs_nonneg (x-log 3))
  have hs : (|x - log 3| * sinh x * |x - log 3|) = (x-log 3)^2*sinh x := by
    rw [mul_right_comm, ← sq, sq_abs]
  linarith [mul_le_mul_of_nonneg_left hc hx]

theorem every_frequency (x : ℝ) : occupation x ≤ x + 5/8 * (x-log 3)^2 := by
  rcases le_total 0 x with hx|hx
  · exact one_side hx
  · have he : occupation (-x) = occupation x := by simp [occupation,cosh_neg,sinh_neg]
    rw [← he]
    exact (one_side (neg_nonneg.mpr hx)).trans (by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr centre.1.le)])

#print axioms occupation
#print axioms centre
#print axioms sinh_tangent
#print axioms cosine_remainder
#print axioms scale
#print axioms both_sides
#print axioms one_side
#print axioms every_frequency
end SixBirdsBH.Closure.Smoothness.StoppedSource
