import SixBirdsBH.Replica.Gravitational.MarkedDraws

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
def countMean (v : Fin D → ℝ) : ℝ := (D : ℝ)⁻¹ * ∑ i, v i

theorem mono {u v : Fin D → ℝ} (h : ∀ i, u i ≤ v i) :
    countMean u ≤ countMean v :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

theorem const_avg (hd : 0 < D) (v : ℝ) :
    countMean (fun _ : Fin D => v) = v := by
  simp only [countMean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity : (D : ℝ) ≠ 0) _

theorem add_avg (v u : Fin D → ℝ) :
    countMean (fun i => v i + u i) = countMean v + countMean u := by
  simp only [countMean, Finset.sum_add_distrib, mul_add]

theorem mul_avg (v : Fin D → ℝ) (c : ℝ) :
    countMean (fun i => c * v i) = c * countMean v := by
  simp only [countMean, ← Finset.mul_sum,mul_left_comm]

theorem abs_avg (v : Fin D → ℝ) :
    |countMean v| ≤ countMean (fun i => |v i|) := by
  rw [countMean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_change (u v : Fin D → ℝ) :
    |countMean u - countMean v| ≤ countMean (fun i => |u i-v i|) := by
  simpa only [countMean, Finset.sum_sub_distrib, mul_sub] using abs_avg (fun i => u i-v i)

theorem avg_sum {I : Type*} (U : Finset I) (v : I → Fin D → ℝ) :
    countMean (fun i => ∑ y ∈ U, v y i) = ∑ y ∈ U, countMean (v y) := by
  simp only [countMean,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem square_abs (v : Fin D → ℝ) :
    countMean (fun i => |v i|) ≤ Real.sqrt (squaredAverage v) := by
  by_cases hd : 0 < D
  · have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin D => (1:ℝ))
      (fun i => |v i|)
    simp only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at h
    refine Real.le_sqrt_of_sq_le ?_
    unfold countMean squaredAverage
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg ((D:ℝ)⁻¹))).trans_eq ?_
    field_simp
  · have he : D = 0 := by omega
    subst D
    simp [countMean,squaredAverage]

/-- Passing through a column with a bounded incoming mass is continuous
in normalized counting measure. -/
theorem avg_column (u : Fin D → Fin D → ℝ) {v : Fin D → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hu : ∀ j, (∑ i, u i j) ≤ M) :
    countMean (fun i => ∑ j, u i j * v j) ≤ M * countMean v := by
  rw [← mul_avg,countMean,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hu j) (hv j)

#print axioms const_avg
#print axioms avg_change
#print axioms avg_sum
#print axioms square_abs
#print axioms avg_column
end SixBirdsBH.Replica.Gravitational.MarkedLimit
