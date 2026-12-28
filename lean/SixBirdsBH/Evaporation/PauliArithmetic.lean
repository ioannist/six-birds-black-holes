import SixBirdsBH.Evaporation.PauliTrace

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Signed i^r X^x Z^z multiplication, including the 2(z dot x') phase. -/
def Pauli.multiply (p q : Pauli W) : Pauli W where
  phaseIndex := ⟨(p.phaseIndex.val+q.phaseIndex.val+
    2*(Finset.univ.filter (fun w => p.z w && q.x w)).card)%4,by omega⟩
  x := fun w => p.x w ^^ q.x w
  z := fun w => p.z w ^^ q.z w

theorem Pauli.multiply_phase (p q : Pauli W) :
    phase (p.multiply q).phaseIndex = phase p.phaseIndex * phase q.phaseIndex *
      (-1 : ℂ)^((Finset.univ.filter (fun w => p.z w && q.x w)).card) := by
  unfold phase Pauli.multiply
  rw [← Complex.I_pow_eq_pow_mod,pow_add,pow_add,pow_mul,Complex.I_sq]

set_option maxHeartbeats 800000 in
theorem qubitPauli_mul (x z x' z' : Bool) :
    qubitPauli x z * qubitPauli x' z' =
      (if z && x' then (-1 : ℂ) else 1) • qubitPauli (x ^^ x') (z ^^ z') := by
  cases x <;> cases z <;> cases x' <;> cases z' <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [qubitPauli,xMatrix,zMatrix,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem tensor_matrix_smul {I : W → Type*} [∀ w,Fintype (I w)]
    (c : W → ℂ) (A : ∀ w,CMatrix (I w) (I w)) :
    FiniteTensor.matrix (fun w => c w • A w) = (∏ w,c w) • FiniteTensor.matrix A := by
  ext a b
  simp [FiniteTensor.matrix,Finset.prod_mul_distrib]

theorem Pauli.multiply_matrix (p q : Pauli W) :
    (p.multiply q).matrix = p.matrix*q.matrix := by
  have hp : (∏ w, if p.z w && q.x w then (-1 : ℂ) else 1) =
      (-1 : ℂ)^((Finset.univ.filter (fun w => p.z w && q.x w)).card) := by
    rw [Finset.prod_ite]
    simp
  unfold Pauli.matrix
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← FiniteTensor.matrix_mul]
  simp_rw [qubitPauli_mul]
  rw [tensor_matrix_smul,smul_smul,hp,← Pauli.multiply_phase]
  rfl

set_option maxHeartbeats 800000 in
theorem qubitPauli_hs_trace (x z x' z' : Bool) :
    Matrix.trace ((qubitPauli x z)ᴴ * qubitPauli x' z') =
      if x=x' ∧ z=z' then (2 : ℂ) else 0 := by
  cases x <;> cases z <;> cases x' <;> cases z' <;>
    norm_num [qubitPauli,xMatrix,zMatrix,Matrix.trace,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem Pauli.hs_trace (p q : Pauli W) :
    Matrix.trace (p.matrixᴴ*q.matrix) =
      (star (phase p.phaseIndex)*phase q.phaseIndex) *
        (if p.x=q.x ∧ p.z=q.z then (Fintype.card (Basis W) : ℂ) else 0) := by
  classical
  unfold Pauli.matrix
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    ← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul,FiniteTensor.trace_matrix]
  simp only [qubitPauli_hs_trace,smul_eq_mul]
  congr 1
  by_cases h : p.x=q.x ∧ p.z=q.z
  · simp [h.1,h.2,Basis,Qubit]
  · rw [if_neg h]
    obtain ⟨w,hw⟩ : ∃ w, ¬(p.x w=q.x w ∧ p.z w=q.z w) := by
      by_contra! he
      exact h ⟨funext (fun w => (he w).1),funext (fun w => (he w).2)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

/-- Equal actual matrices have equal binary labels; the phase is not erased
when asserting matrix equality. This is the bridge used for row linearity. -/
theorem Pauli.bits_of_matrix_eq (p q : Pauli W) (h : p.matrix=q.matrix) :
    p.x=q.x ∧ p.z=q.z := by
  have ht : Matrix.trace (p.matrixᴴ*q.matrix) = (Fintype.card (Basis W) : ℂ) := by
    rw [← h,p.isometry,Matrix.trace_one]
  by_contra hn
  rw [Pauli.hs_trace,if_neg hn,mul_zero] at ht
  have hd : (Fintype.card (Basis W) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact hd ht.symm

end SixBirdsBH.Evaporation
