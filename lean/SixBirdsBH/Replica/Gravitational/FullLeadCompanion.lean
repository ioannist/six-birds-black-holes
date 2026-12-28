import SixBirdsBH.Replica.Gravitational.FullLeadCode

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

abbrev Copies (R E : Type) := PiLp 2 (fun _ : R => E)

def column (x : Code (R × I)) (r : R) : Code I :=
  WithLp.toLp 2 fun i => x (r,i)

theorem column_sum (x : Code (R × I)) : ∑ r, ‖column x r‖^2 = ‖x‖^2 := by
  simp_rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

def copied (R : Type) [Fintype R] [DecidableEq R] (A : Code I →L[ℂ] E) :
    Code (R × I) →ₗ[ℂ] Copies R E where
  toFun x := WithLp.toLp 2 fun r => A (column x r)
  map_add' x y := by
    ext r
    change A (column x r + column y r) = A (column x r) + A (column y r)
    rw [map_add]
  map_smul' c x := by
    ext r
    change A (c • column x r) = c • A (column x r)
    rw [map_smul]

omit [CompleteSpace E] in
theorem rows_bound (A : Code I →L[ℂ] E) (x : Code (R × I)) :
    ‖copied R A x‖ ≤ ‖A‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,← column_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (column x r)) 2).trans_eq
      (mul_pow _ _ 2)

/-- A reference can be arbitrarily large, with no change in
the estimate. The output register is still the whole E. -/
def amp (R : Type) [Fintype R] [DecidableEq R] (A : Code I →L[ℂ] E) :
    Code (R × I) →L[ℂ] Copies R E :=
  (copied R A).mkContinuous ‖A‖ (rows_bound A)

omit [CompleteSpace E] in
theorem amp_bound (R : Type) [Fintype R] [DecidableEq R] (A : Code I →L[ℂ] E) :
    ‖amp R A‖ ≤ ‖A‖ :=
  (amp R A).opNorm_le_bound (norm_nonneg _) (rows_bound A)

omit [CompleteSpace E] in
theorem amp_sub (R : Type) [Fintype R] [DecidableEq R] (A B : Code I →L[ℂ] E) :
    amp R A - amp R B = amp R (A-B) := by
  ext x r
  rfl

#print axioms Copies
#print axioms column
#print axioms column_sum
#print axioms copied
#print axioms rows_bound
#print axioms amp
#print axioms amp_bound
#print axioms amp_sub
end SixBirdsBH.Replica.Gravitational.FullLead
