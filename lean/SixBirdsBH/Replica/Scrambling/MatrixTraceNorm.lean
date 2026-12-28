import SixBirdsBH.Replica.Scrambling.FullGram
import SixBirdsQGGR.Foundation.Negativity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Maps.Proper.Basic

/-! Schatten-one duality and the ideal bounds for the existing matrix trace
norm. The polar witness is proved for singular as well as invertible inputs. -/
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance traceMatrixCStar : CStarAlgebra (CMatrix I I) := {}

private theorem invertible_dense : Dense {A : CMatrix I I | IsUnit A} := by
  intro A
  let shift (z : ℂ) : CMatrix I I := A + Matrix.scalar I z
  have hshift : Continuous shift := by
    apply continuous_const.add
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · simpa [Matrix.scalar_apply, Matrix.diagonal, h] using (continuous_id : Continuous (id : ℂ → ℂ))
    · simpa [Matrix.scalar_apply, Matrix.diagonal, h] using (continuous_const : Continuous (fun _ : ℂ => (0 : ℂ)))
  have hd : Dense {z : ℂ | (-A).charpoly.IsRoot z}ᶜ :=
    (Polynomial.finite_setOf_isRoot (Matrix.charpoly_monic (-A)).ne_zero).countable.dense_compl ℂ
  have hmap : shift '' {z : ℂ | (-A).charpoly.IsRoot z}ᶜ ⊆ {M | IsUnit M} := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.mem_setOf_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simpa [shift, Polynomial.IsRoot, Matrix.eval_charpoly, add_comm A] using hz
  have h := closure_mono hmap (mem_closure_image (hshift.continuousAt (x := 0)) (hd 0))
  simpa [shift] using h

private theorem polarFrame_mul_abs (X : CMatrix I I) (hX : IsUnit X) :
    polarFrame X * CFC.abs X = X := by
  have hg : (Xᴴ * X).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self X (Matrix.mulVec_injective_iff_isUnit.mpr hX)
  have hs : IsUnit (CFC.sqrt (Xᴴ * X)) := (IsStrictlyPositive.sqrt hg.isStrictlyPositive).2
  change (X * (CFC.sqrt (Xᴴ * X))⁻¹) * CFC.sqrt (Xᴴ * X) = X
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hs), Matrix.mul_one]

theorem matrix_polar_exists (X : CMatrix I I) :
    ∃ U : Matrix.unitaryGroup I ℂ, U.val * CFC.abs X = X := by
  letI : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
  let paired := {p : CMatrix I I × Matrix.unitaryGroup I ℂ | p.2.val * CFC.abs p.1 = p.1}
  have hpair : IsClosed paired :=
    isClosed_eq ((continuous_subtype_val.comp continuous_snd).mul
      (CFC.continuous_abs.comp continuous_fst)) continuous_fst
  have hclosed : IsClosed (Prod.fst '' paired) := isClosedMap_fst_of_compactSpace _ hpair
  have hsub : {A : CMatrix I I | IsUnit A} ⊆ Prod.fst '' paired := by
    intro A hA
    let U : Matrix.unitaryGroup I ℂ :=
      ⟨polarFrame A, Matrix.mem_unitaryGroup_iff'.mpr (polarFrame_encoding A hA)⟩
    exact ⟨(A, U), polarFrame_mul_abs A hA, rfl⟩
  obtain ⟨⟨A, U⟩, hU, hAX⟩ := hclosed.closure_subset_iff.mpr hsub (invertible_dense X)
  change A = X at hAX
  subst A
  exact ⟨U, hU⟩

private theorem matrix_entry_opNorm_le (A : CMatrix I I) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.single j (1 : ℂ)
  have h := (PiLp.norm_apply_le (p := 2) ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)) i).trans
    (A.l2_opNorm_mulVec e)
  simpa [e, EuclideanSpace.norm_single, EuclideanSpace.single_apply, Matrix.mulVec,
    dotProduct, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using h

private theorem trace_mul_pos_le (T P : CMatrix I I) (hP : P.PosSemidef) :
    (Matrix.trace (T * P)).re ≤ ‖T‖ * P.trace.re := by
  let Q := hP.1.eigenvectorUnitary
  let d : I → ℂ := fun i => (hP.1.eigenvalues i : ℂ)
  have hspec : P = Q.val * Matrix.diagonal d * Q.valᴴ := hP.1.spectral_theorem
  let A := Q.valᴴ * T * Q.val
  have hA : ‖A‖ ≤ ‖T‖ := by
    unfold A
    calc
      ‖Q.valᴴ * T * Q.val‖ ≤ ‖Q.valᴴ * T‖ * ‖Q.val‖ := norm_mul_le _ _
      _ ≤ ‖Q.valᴴ * T‖ := mul_le_of_le_one_right (norm_nonneg _) (matrix_unitary_norm_le_one Q)
      _ ≤ ‖Q.valᴴ‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ ‖T‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one Q)
  have hp : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hP.1.trace_eq_sum_eigenvalues
  have htrace : Matrix.trace (T * P) = Matrix.trace (A * Matrix.diagonal d) := by
    rw [hspec, ← Matrix.mul_assoc T, Matrix.trace_mul_comm _ Q.valᴴ]
    simp only [A, Matrix.mul_assoc]
  rw [htrace, hp, Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, d, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    ((Complex.re_le_norm _).trans ((matrix_entry_opNorm_le A i i).trans hA)) (hP.eigenvalues_nonneg i)

/-- Trace duality upper bound, using the existing Schatten-one norm. -/
theorem trace_pair_le_traceNorm (T X : CMatrix I I) :
    (Matrix.trace (T * X)).re ≤ ‖T‖ * traceNorm X := by
  obtain ⟨U, hU⟩ := matrix_polar_exists X
  have habs : (CFC.abs X).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)
  conv_lhs => rw [← hU, ← Matrix.mul_assoc]
  refine (trace_mul_pos_le _ _ habs).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (matrix_unitary_norm_le_one U))
  · exact RCLike.nonneg_iff.mp habs.trace_nonneg |>.1

/-- The trace-duality bound is attained by a contraction for every matrix. -/
theorem traceNorm_attained (X : CMatrix I I) :
    ∃ T : CMatrix I I, ‖T‖ ≤ 1 ∧ (Matrix.trace (T * X)).re = traceNorm X := by
  obtain ⟨U, hU⟩ := matrix_polar_exists X
  refine ⟨U.valᴴ, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_conjTranspose]
    exact matrix_unitary_norm_le_one U
  · conv_lhs => rw [← hU, ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]
    rfl

theorem traceNorm_nonneg_all (X : CMatrix I I) : 0 ≤ traceNorm X :=
  RCLike.nonneg_iff.mp (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg X)).trace_nonneg |>.1

theorem traceNorm_add_le (X Y : CMatrix I I) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (X + Y)
  rw [← ht, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  apply add_le_add
  · exact (trace_pair_le_traceNorm T X).trans (mul_le_of_le_one_left (traceNorm_nonneg_all X) hT)
  · exact (trace_pair_le_traceNorm T Y).trans (mul_le_of_le_one_left (traceNorm_nonneg_all Y) hT)

theorem traceNorm_mul_left (A X : CMatrix I I) : traceNorm (A * X) ≤ ‖A‖ * traceNorm X := by
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (A * X)
  rw [← ht, ← Matrix.mul_assoc]
  refine (trace_pair_le_traceNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg_all X))
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

theorem traceNorm_mul_right (X A : CMatrix I I) : traceNorm (X * A) ≤ traceNorm X * ‖A‖ := by
  obtain ⟨T, hT, ht⟩ := traceNorm_attained (X * A)
  rw [← ht, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ A, ← Matrix.mul_assoc, mul_comm]
  refine (trace_pair_le_traceNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg_all X))
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hT)

#print axioms matrix_polar_exists
#print axioms trace_pair_le_traceNorm
#print axioms traceNorm_attained
#print axioms traceNorm_add_le
#print axioms traceNorm_mul_left
#print axioms traceNorm_mul_right

end SixBirdsBH.Replica.Scrambling
