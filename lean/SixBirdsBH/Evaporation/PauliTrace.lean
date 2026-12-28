import SixBirdsBH.Evaporation.FiniteBell

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def Pauli.TrivialBits {W : Type*} (p : Pauli W) : Prop :=
  (∀ w, p.x w = false) ∧ (∀ w, p.z w = false)

theorem qubitPauli_trace (x z : Bool) :
    Matrix.trace (qubitPauli x z) = if x=false ∧ z=false then (2 : ℂ) else 0 := by
  cases x <;> cases z <;>
    norm_num [qubitPauli,xMatrix,zMatrix,Matrix.trace,Fin.sum_univ_succ]

variable {W : Type*} [Fintype W] [DecidableEq W]

instance (p : Pauli W) : Decidable p.TrivialBits := by
  unfold Pauli.TrivialBits
  infer_instance

theorem Pauli.matrix_of_trivial (p : Pauli W) (hp : p.TrivialBits) :
    p.matrix = phase p.phaseIndex • (1 : CMatrix (Basis W) _) := by
  have hx : p.x = fun _ => false := funext hp.1
  have hz : p.z = fun _ => false := funext hp.2
  simp only [Pauli.matrix,hx,hz,qubitPauli,Bool.false_eq_true,↓reduceIte,Matrix.one_mul]
  rw [FiniteTensor.matrix_one]

theorem Pauli.trace (p : Pauli W) :
    Matrix.trace p.matrix = if p.TrivialBits then
      phase p.phaseIndex * Fintype.card (Basis W) else 0 := by
  classical
  rw [Pauli.matrix,Matrix.trace_smul,FiniteTensor.trace_matrix]
  simp only [qubitPauli_trace]
  by_cases hp : p.TrivialBits
  · simp [hp,hp.1,hp.2,Basis,Qubit]
  · rw [if_neg hp]
    obtain ⟨w,hw⟩ : ∃ w, ¬(p.x w=false ∧ p.z w=false) := by
      by_contra! h
      exact hp ⟨fun w => (h w).1,fun w => (h w).2⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])]
    simp

theorem relocate_trace {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M : CMatrix I I) : Matrix.trace (relocate e M) = Matrix.trace M :=
  Equiv.sum_comp e.symm (fun i => M i i)

def zPauli (z : W → Bool) : Pauli W := ⟨0,fun _ => false,z⟩

theorem zPauli_matrix (z : W → Bool) :
    (zPauli z).matrix = FiniteTensor.matrix (fun w => qubitPauli false (z w)) := by
  simp [Pauli.matrix,zPauli,phase]

theorem qubitZ_orthogonal (z z' : Bool) :
    Matrix.trace ((qubitPauli false z)ᴴ * qubitPauli false z') =
      if z=z' then (2 : ℂ) else 0 := by
  cases z <;> cases z' <;>
    norm_num [qubitPauli,zMatrix,Matrix.trace,Matrix.conjTranspose_apply,Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem zPauli_orthogonal (z z' : W → Bool) :
    Matrix.trace ((zPauli z).matrixᴴ * (zPauli z').matrix) =
      if z=z' then (Fintype.card (Basis W) : ℂ) else 0 := by
  rw [zPauli_matrix,zPauli_matrix,← FiniteTensor.matrix_conjTranspose,
    ← FiniteTensor.matrix_mul,FiniteTensor.trace_matrix]
  simp only [qubitZ_orthogonal]
  by_cases h : z=z'
  · subst z'
    simp [Basis,Qubit]
  · rw [if_neg h]
    obtain ⟨w,hw⟩ : ∃ w, z w≠z' w := by
      by_contra! he
      exact h (funext he)
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])

theorem qubitZ_sum (a b : Qubit) :
    (∑ z : Bool, qubitPauli false z a b) = if a=0 ∧ b=0 then (2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Fintype.sum_bool,qubitPauli,zMatrix]

/-- Complete Fourier expansion of the actual normalized zero density. -/
theorem zero_density_z_expansion :
    ∑ z : W → Bool, (zPauli z).matrix =
      (Fintype.card (Basis W) : ℂ) • (basisState (zeroWord W)).matrix := by
  ext a b
  simp only [Matrix.sum_apply,zPauli_matrix,FiniteTensor.matrix_apply]
  rw [← Fintype.prod_sum (fun w (z : Bool) => qubitPauli false z (a w) (b w))]
  simp only [qubitZ_sum]
  by_cases ha : a=zeroWord W
  · subst a
    by_cases hb : b=zeroWord W
    · subst b
      simp [zeroWord,basisState,Density.pure,Matrix.vecMulVec,Basis,Qubit]
    · have hex : ∃ w, b w≠0 := by
        by_contra! h
        exact hb (funext h)
      obtain ⟨w,hw⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [zeroWord,hw])]
      simp [basisState,Density.pure,Matrix.vecMulVec,hb]
  · have hex : ∃ w, a w≠0 := by
      by_contra! h
      exact ha (funext h)
    obtain ⟨w,hw⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ w) (by simp [hw])]
    simp [basisState,Density.pure,Matrix.vecMulVec,ha]

end SixBirdsBH.Evaporation
