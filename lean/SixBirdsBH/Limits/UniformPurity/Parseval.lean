import SixBirdsBH.Access.PauliTomography
import SixBirdsBH.Recovery.MeasurePrepare
import SixBirdsBH.Evaporation.EntropyBounds
import SixBirdsBH.Evaporation.GeneratorFaithfulness.Products

/-! DRAFT ONLY: no compiler receipt yet. Direct algebraic Parseval from the
owned all-complex reconstruction, not a supplied purity moment. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Limits.UniformPurity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access
open SixBirdsBH.Evaporation.GeneratorFaithfulness
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- This bilinear identity holds for EVERY complex matrix, including the
empty wire family. Hermiticity is used only in the later real interpretation. -/
theorem complex_pauli_parseval (M : CMatrix (Basis W) (Basis W)) :
    (∑ s : W→Fin 4,Matrix.trace (pauliTensor s*M)^2)=
      (Fintype.card (Basis W) : ℂ)*Matrix.trace (M*M) := by
  have h := congrArg (fun A : CMatrix (Basis W) (Basis W)=>Matrix.trace (A*M))
    (pauli_matrix_reconstruction M)
  simpa only [Matrix.sum_mul,Matrix.trace_sum,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,pow_two] using h

theorem hermitian_trace_product_real (P M : CMatrix (Basis W) (Basis W))
    (hP:Pᴴ=P) (hM:Mᴴ=M) :
    ((Matrix.trace (P*M)).re : ℂ)=Matrix.trace (P*M) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact (SixBirdsBH.Recovery.trace_hermitian_product_real P M hP hM).symm

/-- Actual density purity, not an independent coefficient-energy assumption. -/
theorem density_pauli_parseval (ρ : Density (Basis W)) :
    (∑ s : W→Fin 4,(Matrix.trace (pauliTensor s*ρ.matrix)).re^2)=
      (Fintype.card (Basis W) : ℝ)*purity ρ := by
  have h := complex_pauli_parseval ρ.matrix
  have hc : ((∑ s : W→Fin 4,(Matrix.trace (pauliTensor s*ρ.matrix)).re^2 : ℝ) : ℂ)=
      ∑ s : W→Fin 4,Matrix.trace (pauliTensor s*ρ.matrix)^2 := by
    push_cast
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun z : ℂ=>z^2)
      (hermitian_trace_product_real _ _ (pauli_tensor_hermitian s) ρ.positive.isHermitian.eq)
  rw [← hc] at h
  change _=(Fintype.card (Basis W) : ℝ)*(Matrix.trace (ρ.matrix*ρ.matrix)).re
  simpa only [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] using congrArg Complex.re h

theorem trace_conjugate (U M : CMatrix (Basis W) (Basis W)) (hU:IsEncoding U) :
    Matrix.trace (conjugate U M)=Matrix.trace M := by
  unfold conjugate
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]

theorem trace_square_conjugate (U M : CMatrix (Basis W) (Basis W)) (hU:IsEncoding U) :
    Matrix.trace (conjugate U M*conjugate U M)=Matrix.trace (M*M) := by
  rw [← conjugate_mul U hU,trace_conjugate U _ hU]

#print axioms complex_pauli_parseval
#print axioms hermitian_trace_product_real
#print axioms density_pauli_parseval
#print axioms trace_conjugate
#print axioms trace_square_conjugate
end SixBirdsBH.Limits.UniformPurity
