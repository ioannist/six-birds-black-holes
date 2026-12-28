import SixBirdsBH.Replica.Gravitational.SoftClockLeg
import SixBirdsBH.Replica.Gravitational.SoftClockDeterminant

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000

open Real
variable {a b : ℝ}

theorem cotan_antitone (ha : 0 < a) (hb : a ≤ b) : cotan (b/2) ≤ cotan (a/2) := by
  rw [cotan,cotan,div_le_div_iff₀ (sinh_pos_iff.mpr (half_pos (ha.trans_le hb)))
    (sinh_pos_iff.mpr (half_pos ha))]
  have hh := sinh_nonneg_iff.mpr (by linarith : 0 ≤ b/2 - a/2)
  rw [sinh_sub] at hh
  linarith

def window (a b : ℝ) :=
  (Ici a).indicator (fun z => √(bohrEmptyScalarPartition z)) b

theorem window_meas (ha : 0 < a) : Measurable (window a) := by
  have he : window a = (Ici a).indicator (fun b => √(bohrEmptyScalarPartition (max a b))) := by
    funext b
    by_cases h : a ≤ b
    · simp [window,h]
    · simp [window,h]
  rw [he]
  exact (det_meas ha).sqrt.indicator measurableSet_Ici

def neckCost (a : ℝ) :=
  partitionCost a * amplitude^2 * (2 * cotan (a/2)^2)

theorem neckCost_nn (a : ℝ) : 0 ≤ neckCost a := by
  unfold neckCost
  have := partition_nn a
  positivity

theorem neck_price (ha : 0 < a) (b : ℝ) (x y : ℂ) :
    (window a b * amplitude * (cotan (b/2) * (-x.im) - y.re))^2 ≤
      neckCost a * (‖x‖^2 + ‖y‖^2) := by
  have hw : 0 ≤ neckCost a * (‖x‖^2 + ‖y‖^2) :=
    mul_nonneg (neckCost_nn a) (by positivity)
  by_cases hb : a ≤ b
  · have hp := ha.trans_le hb
    have hc : 0 ≤ cotan (b/2) := zero_le_one.trans (cotan_ge (half_pos hp))
    have hj := pow_le_pow_left₀ hc (cotan_antitone ha hb) 2
    have hd := one_le_pow₀ (cotan_ge (half_pos ha)) (n := 2)
    have hx := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm x) 2
    have hy := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm y) 2
    rw [sq_abs] at hx hy
    have hu : (cotan (b/2)*(-x.im) - y.re)^2 ≤
        2*cotan (a/2)^2 * (‖x‖^2+‖y‖^2) := by
      have ht := mul_le_mul hj hx (sq_nonneg _) (sq_nonneg _)
      have hd' := le_mul_of_one_le_left (sq_nonneg ‖y‖) hd
      nlinarith only [ht,hy,hd',sq_nonneg (cotan (b/2)*(-x.im) + y.re)]
    have hv : window a b ^ 2 ≤ partitionCost a := by
      rw [window,indicator_of_mem (mem_Ici.mpr hb),
        sq_sqrt (zero_le_one.trans (bohr_empty_scalar_partition_bound ha hb).1)]
      exact partition_le ha hb
    rw [mul_pow,mul_pow,neckCost,mul_assoc (partitionCost a * amplitude ^ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) hu
      (sq_nonneg _) (mul_nonneg (partition_nn _) (sq_nonneg _))
  · simpa [window,hb] using hw

#print axioms cotan_antitone
#print axioms window_meas
#print axioms neckCost_nn
#print axioms neck_price
end SixBirdsBH.Replica.Gravitational.SoftClock
