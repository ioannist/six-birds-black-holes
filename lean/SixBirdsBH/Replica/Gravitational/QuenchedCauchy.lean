import SixBirdsBH.Replica.Gravitational.QuenchedBasis

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


variable {X Y Z : Coupling D} {u v : ListOf D}

theorem squared (X : Coupling D) : avg (X * Xᴴ) = squaredHS X := by
  simp only [avg,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    squaredHS,div_eq_inv_mul]

theorem cost_nn (X : Coupling D) : 0 ≤ squaredHS X := by unfold squaredHS;positivity

theorem flip_hs (X : Coupling D) : squaredHS Xᴴ = squaredHS X := by
  rw [←squared,conjTranspose_conjTranspose,←squared,avg,avg,trace_mul_comm]

theorem cost_prod (X Y : Coupling D) : squaredHS (X*Y) ≤ ‖X‖^2 * squaredHS Y := by
  rw [squaredHS,squaredHS,mul_left_comm,Finset.sum_comm,Finset.sum_comm (f:=fun i j => ‖Y i j‖^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let z : EuclideanSpace ℂ (Fin D) := (EuclideanSpace.equiv (Fin D) ℂ).symm (fun j => Y j i)
  have he := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec X z) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at he
  simpa [z,EuclideanSpace.equiv,Matrix.mul_apply,Matrix.mulVec,dotProduct] using he

theorem cauchy (X Y : Coupling D) :
    |avg (X*Y)|^2 ≤ squaredHS X * squaredHS Y := by
  have hh : |(X*Y).trace.re| ≤ ∑ i, ∑ j, ‖X i j‖*‖Y j i‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [diag_apply,Matrix.mul_apply]
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => X i j * Y j i)
  have ht := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D × Fin D))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.2 p.1‖)
  simp only [Fintype.sum_prod_type] at ht
  rw [Finset.sum_comm (f:=fun i j => ‖Y j i‖^2)] at ht
  have hz := pow_le_pow_left₀ (abs_nonneg _) (hh.trans ht) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hz
  rw [avg,abs_div,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D),div_eq_inv_mul,mul_pow,
    squaredHS,squaredHS,mul_mul_mul_comm,←sq]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

#print axioms squared
#print axioms cost_prod
#print axioms cauchy
end SixBirdsBH.Replica.Gravitational.Quenched
