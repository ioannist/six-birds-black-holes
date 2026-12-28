import SixBirdsBH.Replica.Gravitational.SourceLimitReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

theorem col_sum (B : Coupling D) (i : Fin D) :
    (∑ j, ‖B j i‖ ^ 2) ≤ ‖B‖ ^ 2 := by
  let b : EuclideanSpace ℂ (Fin D) := EuclideanSpace.basisFun (Fin D) ℂ i
  have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun (Fin D) ℂ).orthonormal.norm_eq_one i
  have h := Matrix.l2_opNorm_mulVec B b
  have he : (b : Fin D → ℂ) = Pi.single i 1 := by
    ext k
    simp [b,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply,Pi.single_apply]
  rw [hb,mul_one,he,mulVec_single_one] at h
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at ht
  simpa [EuclideanSpace.equiv] using ht

theorem col_prod (B A : Coupling D) (i : Fin D) :
    (∑ j, ‖B j i‖ * ‖A j i‖) ≤ ‖B‖ * ‖A‖ := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    mul_le_mul (Real.sqrt_le_sqrt (col_sum B i)) (Real.sqrt_le_sqrt (col_sum A i))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem col_change (B A : Coupling D) (i : Fin D) :
    (∑ j, |‖B j i‖^2 - ‖A j i‖^2|) ≤ ‖B-A‖ * (‖B‖+‖A‖) := by
  rw [mul_add]
  refine le_trans ?_ (add_le_add (col_prod (B-A) B i) (col_prod (B-A) A i))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    Matrix.sub_apply,← mul_add]
  first
  | exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  | rw [mul_comm]; exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

/-- Physical column i supplies the outgoing rates from i. -/
def weighted (B : Coupling D) (f : Fin D → ℝ) (i : Fin D) :=
  ∑ j, ‖B j i‖ ^ 2 * f j

theorem weight_change (B A : Coupling D) (f k : Fin D → ℝ) (i : Fin D)
    (hf : ∀ j, |f j| ≤ M) (hfk : ∀ j, |f j-k j| ≤ L) :
    |weighted B f i - weighted A k i| ≤
      ‖B-A‖ * (‖B‖+‖A‖) * M + ‖A‖^2 * L := by
  have m := (abs_nonneg _).trans (hf i)
  have l₀ := (abs_nonneg _).trans (hfk i)
  refine (abs_sub_le (weighted B f i) (weighted A f i) (weighted A k i)).trans
    (add_le_add ?_ ?_)
  · unfold weighted
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (col_change B A i) m))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
  · unfold weighted
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right (col_sum A i) l₀))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hfk j) (sq_nonneg _)

#print axioms col_sum
#print axioms col_prod
#print axioms col_change
#print axioms weight_change
end SixBirdsBH.Replica.Gravitational.SourceLimit
