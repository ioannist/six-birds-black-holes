import SixBirdsBH.Evaporation.PauliArithmetic
import SixBirdsBH.Instruments.Product

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

/-- Hermitian local I/X/Y/Z operators, with the standard complex Y sign. -/
def yMatrix : CMatrix Qubit Qubit := !![0,-Complex.I;Complex.I,0]
def localPauli (a : Fin 4) : CMatrix Qubit Qubit := ![1,xMatrix,yMatrix,zMatrix] a

theorem local_pauli_hermitian (a : Fin 4) : (localPauli a)ᴴ=localPauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [localPauli,yMatrix,xMatrix,zMatrix,Matrix.conjTranspose_apply,Matrix.one_apply]

theorem local_pauli_contraction (i j k l : Qubit) :
    (∑ a : Fin 4,localPauli a i j*localPauli a k l)=if i=l ∧ j=k then (2 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [localPauli,yMatrix,xMatrix,zMatrix,Fin.sum_univ_succ,Matrix.one_apply,Complex.I_sq]

variable {W : Type*} [Fintype W] [DecidableEq W]
def pauliTensor (s : W → Fin 4) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w => localPauli (s w))

theorem pauli_tensor_hermitian (s : W → Fin 4) : (pauliTensor s)ᴴ=pauliTensor s := by
  rw [pauliTensor,← FiniteTensor.matrix_conjTranspose]
  simp_rw [local_pauli_hermitian]

theorem pauli_tensor_contraction (a b c d : Basis W) :
    (∑ s : W → Fin 4,pauliTensor s a b*pauliTensor s c d)=
      if a=d ∧ b=c then (Fintype.card (Basis W) : ℂ) else 0 := by
  simp only [pauliTensor,FiniteTensor.matrix_apply,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun w i => localPauli i (a w) (b w)*localPauli i (c w) (d w))]
  simp_rw [local_pauli_contraction]
  by_cases h : a=d ∧ b=c
  · simp [h.1,h.2,Basis,Qubit]
  · rw [if_neg h]
    obtain ⟨w,hw⟩ : ∃ w,¬(a w=d w ∧ b w=c w) := by
      by_contra! he
      exact h ⟨funext (fun w => (he w).1),funext (fun w => (he w).2)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

/-- Full complex matrix reconstruction, including off-diagonal entries and
empty wire families. Positivity is not needed for this algebraic identity. -/
theorem pauli_matrix_reconstruction (P : CMatrix (Basis W) (Basis W)) :
    (∑ s : W → Fin 4,Matrix.trace (pauliTensor s*P) • pauliTensor s)=
      (Fintype.card (Basis W) : ℂ) • P := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,Matrix.mul_apply]
  calc
    _=∑ c,∑ d,(∑ s : W → Fin 4,pauliTensor s c d*pauliTensor s a b)*P d c := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _=_ := by simp [pauli_tensor_contraction,ite_and,ite_mul]

theorem density_eq_of_pauli_traces (ρ σ : Density (Basis W))
    (h : ∀ s : W → Fin 4,Matrix.trace (pauliTensor s*ρ.matrix)=Matrix.trace (pauliTensor s*σ.matrix)) : ρ=σ := by
  have he := congrArg (fun f : (W → Fin 4) → ℂ => ∑ s,f s • pauliTensor s) (funext h)
  dsimp only at he
  rw [pauli_matrix_reconstruction,pauli_matrix_reconstruction] at he
  apply density_ext
  have hn : (Fintype.card (Basis W) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact (smul_right_injective _ hn) he

end SixBirdsBH.Access
