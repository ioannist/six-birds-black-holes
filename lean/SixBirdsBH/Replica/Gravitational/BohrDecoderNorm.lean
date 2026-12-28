import SixBirdsBH.Replica.Gravitational.BohrPolarDecoder
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import SixBirdsBH.Replica.Scrambling.MomentNorm

/-! Schatten-one control of the completed polar decoder, including the
failure branches and arbitrary finite reference systems. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Replica.Scrambling
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I K O : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype O] [DecidableEq O]

private def bohrKrausStack (A : K → Matrix O I ℂ) : Matrix (K × O) I ℂ := fun p i => A p.1 p.2 i

omit [DecidableEq I] [DecidableEq O] in
private theorem bohr_kraus_stack_adjoint_apply (A : K → Matrix O I ℂ) (T : Matrix O O ℂ) :
    (bohrKrausStack A)ᴴ * ((1 : Matrix K K ℂ) ⊗ₖ T) * bohrKrausStack A =
      ∑ k, (A k)ᴴ * T * A k := by
  have h (i : I) (k : K) (j : O) :
      ((bohrKrausStack A)ᴴ * ((1 : Matrix K K ℂ) ⊗ₖ T)) i (k, j) =
        ((A k)ᴴ * T) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      bohrKrausStack, Matrix.one_apply]
    simp [ite_mul, mul_ite, Finset.sum_ite_irrel]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [h, bohrKrausStack]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply]

/-- A rectangular completely positive map has induced trace norm at
most its positive Gram budget, even on non-Hermitian inputs. -/
theorem bohr_rectangular_kraus_trace_norm_bound (A : K → Matrix O I ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hA : (∑ k, (A k)ᴴ * A k) ≤ η • (1 : Matrix I I ℂ)) (X : Matrix I I ℂ) :
    traceNorm (krausMap A X) ≤ η * traceNorm X := by
  let V := bohrKrausStack A
  have hv : Vᴴ * V = ∑ k, (A k)ᴴ * A k := by
    simpa [V] using bohr_kraus_stack_adjoint_apply A (1 : Matrix O O ℂ)
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hV : ‖V‖ * ‖V‖ ≤ η := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ hη
      (Matrix.posSemidef_conjTranspose_mul_self V).nonneg).mpr
    rw [hv, Algebra.algebraMap_eq_smul_one]
    exact hA
  obtain ⟨T, hT, htr⟩ := traceNorm_attained (krausMap A X)
  let TL := (1 : Matrix K K ℂ) ⊗ₖ T
  have hT₁ : ‖TL‖ ≤ 1 := by
    have hI : ‖(1 : Matrix K K ℂ)‖ ≤ 1 :=
      matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup K ℂ)
    exact (matrix_kronecker_opNorm_le _ T).trans
      (mul_le_one₀ hI (norm_nonneg _) hT)
  have hn : ‖Vᴴ * TL * V‖ ≤ η := by
    calc
      _ ≤ ‖Vᴴ * TL‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Vᴴ‖ * ‖TL‖) * ‖V‖ := mul_le_mul_of_nonneg_right
        (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖V‖ * ‖V‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hT₁) (norm_nonneg _)
      _ ≤ _ := hV
  have he : Matrix.trace (T * krausMap A X) = Matrix.trace ((Vᴴ * TL * V) * X) := by
    rw [show Vᴴ * TL * V = ∑ k, (A k)ᴴ * T * A k from bohr_kraus_stack_adjoint_apply A T,
      krausMap, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact trace_encoded_pairing (A k) X T
  rw [← htr, he]
  exact (trace_pair_le_traceNorm _ _).trans (mul_le_mul_of_nonneg_right hn (traceNorm_nonneg_all X))

/-- The completely positive map formed by any collection of failure
operations has induced trace norm at most its positive Gram budget. -/
theorem bohr_kraus_trace_norm_bound (A : K → Matrix I I ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hA : (∑ k, (A k)ᴴ * A k) ≤ η • (1 : Matrix I I ℂ)) (X : Matrix I I ℂ) :
    traceNorm (krausMap A X) ≤ η * traceNorm X :=
  bohr_rectangular_kraus_trace_norm_bound A hη hA X

private theorem bohr_contracting_success_trace_bound (S X : Matrix I I ℂ) {d : ℝ}
    (hS : ‖S‖ ≤ 1) (hd : ‖1 - S‖ ≤ d) :
    traceNorm (S * X * S - X) ≤ 2 * d * traceNorm X := by
  have he : S * X * S - X = (S - 1) * X * S + X * (S - 1) := by noncomm_ring
  have hsd : ‖S - 1‖ ≤ d := by rwa [norm_sub_rev]
  have h₁ : traceNorm ((S - 1) * X * S) ≤ d * traceNorm X :=
    ((traceNorm_mul_right _ _).trans (mul_le_of_le_one_right (traceNorm_nonneg_all _) hS)).trans
      ((traceNorm_mul_left _ _).trans (mul_le_mul_of_nonneg_right hsd (traceNorm_nonneg_all X)))
  have h₂ : traceNorm (X * (S - 1)) ≤ d * traceNorm X := by
    rw [mul_comm d]
    exact (traceNorm_mul_right _ _).trans (mul_le_mul_of_nonneg_left hsd (traceNorm_nonneg_all X))
  rw [he]
  exact (traceNorm_add_le _ _).trans (by linarith)

/-- A Hermitian successful branch and the complete collection of failures
give the same error bound for arbitrary inputs with arbitrary reference.
This statement uses the full trace-norm unit ball, as required for diamond
distance. -/
theorem bohr_flagged_recovery_reference_bound {R : Type*} [Fintype R] [DecidableEq R]
    (S : Matrix I I ℂ) (F : K → Matrix I I ℂ) {d η : ℝ}
    (hSstar : Sᴴ = S) (hS : ‖S‖ ≤ 1) (hd : ‖1 - S‖ ≤ d)
    (hη : 0 ≤ η) (hF : (∑ k, (F k)ᴴ * F k) ≤ η • (1 : Matrix I I ℂ))
    (X : Matrix (R × I) (R × I) ℂ) :
    let L := (1 : Matrix R R ℂ) ⊗ₖ S
    let A k := (1 : Matrix R R ℂ) ⊗ₖ F k
    traceNorm (L * X * Lᴴ + krausMap A X - X) ≤ (2 * d + η) * traceNorm X := by
  let L := (1 : Matrix R R ℂ) ⊗ₖ S
  let A (k : K) := (1 : Matrix R R ℂ) ⊗ₖ F k
  let T : Matrix I I ℂ →ₗ[ℝ] Matrix (R × I) (R × I) ℂ :=
    Matrix.kroneckerBilinear (R := ℝ) (1 : Matrix R R ℂ)
  have hOne : T 1 = 1 := Matrix.one_kronecker_one
  have hone : ‖(1 : Matrix R R ℂ)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup R ℂ)
  have hL : ‖L‖ ≤ 1 := (matrix_kronecker_opNorm_le _ S).trans (mul_le_one₀ hone (norm_nonneg _) hS)
  have hLstar : Lᴴ = L := by simp [L, Matrix.conjTranspose_kronecker, hSstar]
  have hLd : ‖1 - L‖ ≤ d := by
    change ‖1 - T S‖ ≤ d
    rw [← hOne, ← map_sub]
    calc
      ‖T (1 - S)‖ ≤ ‖(1 : Matrix R R ℂ)‖ * ‖(1 : Matrix I I ℂ) - S‖ :=
        matrix_kronecker_opNorm_le _ _
      _ ≤ ‖(1 : Matrix I I ℂ) - S‖ := mul_le_of_le_one_left (norm_nonneg _) hone
      _ ≤ _ := hd
  have hA : (∑ k, (A k)ᴴ * A k) ≤ η • (1 : Matrix (R × I) (R × I) ℂ) := by
    simp only [A, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    change (∑ k, T ((F k)ᴴ * F k)) ≤ η • 1
    rw [← map_sum]
    apply Matrix.le_iff.mpr
    have h : (T (η • 1 - ∑ k, (F k)ᴴ * F k)).PosSemidef :=
      (Matrix.PosSemidef.one (n := R) (R := ℂ)).kronecker (Matrix.le_iff.mp hF)
    rwa [map_sub, map_smul, hOne] at h
  change traceNorm (L * X * Lᴴ + krausMap A X - X) ≤ _
  rw [hLstar, add_sub_right_comm]
  exact (traceNorm_add_le _ _).trans ((add_le_add (bohr_contracting_success_trace_bound L X hL hLd)
    (bohr_kraus_trace_norm_bound A hη hA X)).trans (by ring_nf; rfl))

#print axioms bohr_kraus_trace_norm_bound
#print axioms bohr_rectangular_kraus_trace_norm_bound
#print axioms bohr_flagged_recovery_reference_bound

end SixBirdsBH.Replica.Gravitational
