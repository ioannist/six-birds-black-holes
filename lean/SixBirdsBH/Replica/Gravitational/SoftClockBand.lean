import SixBirdsBH.Replica.Gravitational.SoftClockReciprocal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open Real

variable {l : ℝ}

def clipAt (l : ℝ) := bohrScalarModeClip (bohrRawRadius l)
def effective (l x : ℝ) := √(2*(1-x/bohrRawRadius l))/l

theorem radius_pos (h : 0 < l) : 0 < bohrRawRadius l :=
  div_pos (by norm_num) (Real.sqrt_pos.mpr
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))

theorem band (h : 0 < l) (x : ℝ) : clipAt l x ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) :=
  ⟨le_max_left _ _,max_le (by linarith [radius_pos h]) (min_le_left _ _)⟩

theorem clip_unit (h : 0 < l) (x : ℝ) :
    |clipAt l x / bohrRawRadius l| ≤ 1 := by
  rw [abs_div,abs_of_pos (radius_pos h),div_le_one (radius_pos h)]
  exact abs_le.mpr (band h x)

theorem clip_eq (h : 0 < l) {x : ℝ} (hx : |x / bohrRawRadius l| ≤ 1) :
    clipAt l x = x := by
  rw [abs_div,abs_of_pos (radius_pos h),div_le_one (radius_pos h),abs_le] at hx
  rw [clipAt,bohrScalarModeClip,min_eq_right hx.2,max_eq_right hx.1]

theorem reciprocal_meas (h : 0 < l) :
    Measurable (fun p : ℝ × ℝ => reciprocal l (clipAt l p.1) (clipAt l p.2)) := by
  let R (p : ℝ × ℝ) := bohrMehlerRatio l (clipAt l p.1) (clipAt l p.2) 0 0
  have hc : Continuous R :=
    (bohr_mehler_ratio_continuousOn h (at_zero _) (at_zero _)).comp_continuous
      (show Continuous (fun p : ℝ × ℝ => (clipAt l p.1,clipAt l p.2)) by
        unfold clipAt bohrScalarModeClip
        fun_prop) (fun p => ⟨band h p.1, band h p.2⟩)
  have he (p : ℝ × ℝ) :
      reciprocal l (clipAt l p.1) (clipAt l p.2) = reciprocal l 0 0 / (R p)^2 := by
    have hu := bohr_mehler_kernel_pos h (at_zero l) (at_zero l)
    have hv := bohr_mehler_kernel_pos h (clip_unit h p.1) (clip_unit h p.2)
    unfold reciprocal R bohrMehlerRatio
    rw [sq_sqrt (div_pos hv hu).le]
    have := unit_pos h
    field_simp
  simp_rw [he]
  exact measurable_const.div (hc.measurable.pow_const 2)

/-- Test the matrix estimate on an off-diagonal unit. Its norm cancels. -/
theorem inverse_point (h : 0 < l) {x y : ℝ} (hx : |x / bohrRawRadius l| ≤ 1)
    (hy : |y / bohrRawRadius l| ≤ 1) :
    |reciprocal l x y| ≤ inverseCost l := by
  let z (i : Fin 2) := if i=0 then x else y
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have ha : A ≠ 0 := by
    intro he
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) he
    simp [A] at h01
  have hz (i) : |z i / bohrRawRadius l| ≤ 1 := by unfold z; split <;> assumption
  have he : bohrWindingSchur (fun i j => reciprocal l (z i) (z j)) A =
      (reciprocal l x y : ℂ) • A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [bohrWindingSchur,z,A,Matrix.single_apply]
  have hb := inverse_schur h z hz A
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr ha)

#print axioms radius_pos
#print axioms band
#print axioms clip_unit
#print axioms clip_eq
#print axioms reciprocal_meas
#print axioms inverse_point
end SixBirdsBH.Replica.Gravitational.SoftClock
