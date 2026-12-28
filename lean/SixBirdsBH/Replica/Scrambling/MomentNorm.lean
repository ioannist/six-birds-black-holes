import SixBirdsBH.Replica.Scrambling.FullGram
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

/-! Operator-norm control of tensor moment realizations, including an
arbitrary untouched reference. -/
noncomputable section
open scoped Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Scrambling
open SixBirdsQGGR

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem scalar_gram_sub_nonneg (A : CMatrix I I) :
    0 ≤ ‖A‖ ^ 2 • (1 : CMatrix I I) - Aᴴ * A := by
  letI : CStarAlgebra (CMatrix I I) := {}
  rw [sub_nonneg]
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := A))

/-- The operator norm of a Kronecker product is bounded by the product of
the factors' operator norms. The proof uses positive Gram deficits. -/
theorem matrix_kronecker_opNorm_le (A : CMatrix I I) (B : CMatrix J J) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  let a := ‖A‖ ^ 2 • (1 : CMatrix I I)
  let b := ‖B‖ ^ 2 • (1 : CMatrix J J)
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (scalar_gram_sub_nonneg A)).kronecker
    (Matrix.posSemidef_conjTranspose_mul_self B)
  have ha : 0 ≤ a := smul_nonneg (sq_nonneg ‖A‖) zero_le_one
  have h₂ := (Matrix.nonneg_iff_posSemidef.mp ha).kronecker
    (Matrix.nonneg_iff_posSemidef.mp (scalar_gram_sub_nonneg B))
  have hs : 0 ≤ a ⊗ₖ b - (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
    have h := (h₁.add h₂).nonneg
    change 0 ≤ (a - Aᴴ * A) ⊗ₖ (Bᴴ * B) + a ⊗ₖ (b - Bᴴ * B) at h
    have hadd : (a - Aᴴ * A) ⊗ₖ (Bᴴ * B) + a ⊗ₖ (b - Bᴴ * B) =
        a ⊗ₖ b - (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply]
      ring
    rwa [hadd] at h
  have hbound : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) ≤
      algebraMap ℝ (CMatrix (I × J) (I × J)) ((‖A‖ * ‖B‖) ^ 2) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← sub_nonneg]
    simpa only [a, b, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      Matrix.one_kronecker_one, Algebra.algebraMap_eq_smul_one, mul_pow,
      mul_comm (‖B‖ ^ 2) (‖A‖ ^ 2)] using hs
  letI : CStarAlgebra (CMatrix (I × J) (I × J)) := {}
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (by
    exact (Matrix.posSemidef_conjTranspose_mul_self (A ⊗ₖ B)).nonneg)).mpr hbound
  rw [show (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = star (A ⊗ₖ B) * (A ⊗ₖ B) from rfl,
    CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg (A ⊗ₖ B), mul_nonneg (norm_nonneg A) (norm_nonneg B)]

universe u

def MomentIndex (I : Type u) : ℕ → Type u
  | 0 => PUnit
  | ν + 1 => I × MomentIndex I ν

instance momentIndexFintype (ν : ℕ) : Fintype (MomentIndex I ν) := by
  induction ν with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ ν ih =>
    letI := ih
    exact inferInstanceAs (Fintype (I × MomentIndex I ν))

instance momentIndexDecidableEq (ν : ℕ) : DecidableEq (MomentIndex I ν) := by
  induction ν with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ ν ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (I × MomentIndex I ν))

/-- The actual ordered tensor powers. The empty tensor is scalar one. -/
def momentUnitary (U : Matrix.unitaryGroup I ℂ) : (ν : ℕ) → Matrix.unitaryGroup (MomentIndex I ν) ℂ
  | 0 => 1
  | ν + 1 => ⟨U.val ⊗ₖ (momentUnitary U ν).val,
      Matrix.kronecker_mem_unitary U.property (momentUnitary U ν).property⟩

set_option maxHeartbeats 800000 in
theorem momentUnitary_difference_bound (U V : Matrix.unitaryGroup I ℂ) (ν : ℕ) :
    ‖(momentUnitary U ν).val - (momentUnitary V ν).val‖ ≤ ν * ‖U.val - V.val‖ := by
  induction ν with
  | zero => simp [momentUnitary]
  | succ ν ih =>
    let M := (momentUnitary U ν).val
    let N := (momentUnitary V ν).val
    have htel : U.val ⊗ₖ M - V.val ⊗ₖ N = (U.val - V.val) ⊗ₖ M + V.val ⊗ₖ (M - N) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply]
      ring
    change ‖U.val ⊗ₖ M - V.val ⊗ₖ N‖ ≤ (↑(ν + 1) : ℝ) * ‖U.val - V.val‖
    rw [htel, Nat.cast_succ, add_mul, one_mul]
    have hM : ‖M‖ ≤ 1 := matrix_unitary_norm_le_one (momentUnitary U ν)
    have hV : ‖V.val‖ ≤ 1 := matrix_unitary_norm_le_one V
    have h₁ : ‖(U.val - V.val) ⊗ₖ M‖ ≤ ‖U.val - V.val‖ :=
      (matrix_kronecker_opNorm_le (U.val - V.val) M).trans
        (mul_le_of_le_one_right (norm_nonneg _) hM)
    have h₂ : ‖V.val ⊗ₖ (M - N)‖ ≤ ν * ‖U.val - V.val‖ :=
      ((matrix_kronecker_opNorm_le V.val (M - N)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hV)).trans ih
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by rw [add_comm]))

/-- The norm telescoping bound continues to hold on the entire tensor
power tensored with any finite external reference. -/
theorem momentUnitary_reference_difference_bound (U V : Matrix.unitaryGroup I ℂ) (ν : ℕ) :
    ‖(momentUnitary U ν).val ⊗ₖ (1 : CMatrix J J) -
      (momentUnitary V ν).val ⊗ₖ (1 : CMatrix J J)‖ ≤ ν * ‖U.val - V.val‖ := by
  let A := (momentUnitary U ν).val
  let B := (momentUnitary V ν).val
  have he : A ⊗ₖ (1 : CMatrix J J) - B ⊗ₖ (1 : CMatrix J J) = (A - B) ⊗ₖ (1 : CMatrix J J) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sub_apply, Matrix.kronecker_apply, sub_mul]
  change ‖A ⊗ₖ (1 : CMatrix J J) - B ⊗ₖ (1 : CMatrix J J)‖ ≤ _
  rw [he]
  have h₁ : ‖(A - B) ⊗ₖ (1 : CMatrix J J)‖ ≤ ‖A - B‖ * ‖(1 : CMatrix J J)‖ :=
    matrix_kronecker_opNorm_le (I := MomentIndex I ν) (A - B) (1 : CMatrix J J)
  have h₂ : ‖(1 : CMatrix J J)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup J ℂ)
  have h₃ : 0 ≤ ‖A - B‖ := by positivity
  exact (h₁.trans (mul_le_of_le_one_right h₃ h₂)).trans (momentUnitary_difference_bound U V ν)

#print axioms matrix_kronecker_opNorm_le
#print axioms momentUnitary_difference_bound
#print axioms momentUnitary_reference_difference_bound

end SixBirdsBH.Replica.Scrambling
