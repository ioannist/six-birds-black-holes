import SixBirdsBH.Evaporation.PauliSpectral

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

def phaseAdd (r s : Fin 4) : Fin 4 := ⟨(r.val+s.val)%4, Nat.mod_lt _ (by omega)⟩

theorem phase_add (r s : Fin 4) : phase (phaseAdd r s) = phase r * phase s := by
  fin_cases r <;> fin_cases s <;> norm_num [phaseAdd, phase, pow_succ]

/-- Full basis relabeling; rows and columns use the same bijection. -/
def relocate {I J : Type*} (e : I ≃ J) (M : CMatrix I I) : CMatrix J J :=
  M.submatrix e.symm e.symm

theorem relocate_mul {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M N : CMatrix I I) : relocate e (M*N) = relocate e M * relocate e N := by
  exact (Matrix.submatrix_mul_equiv M N e.symm e.symm e.symm).symm

theorem relocate_adjoint {I J : Type*} (e : I ≃ J) (M : CMatrix I I) :
    relocate e Mᴴ = (relocate e M)ᴴ := (Matrix.conjTranspose_submatrix M _ _).symm

theorem relocate_one {I J : Type*} [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    relocate e (1 : CMatrix I I) = 1 := Matrix.submatrix_one_equiv e.symm

theorem relocate_isometry {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (M : CMatrix I I)
    (hM : IsEncoding M) : IsEncoding (relocate e M) := by
  change (relocate e M)ᴴ * relocate e M = 1
  rw [← relocate_adjoint, ← relocate_mul, hM, relocate_one]

theorem relocate_symm {I J : Type*} (e : I ≃ J) (M : CMatrix I I) :
    relocate e.symm (relocate e M) = M := by
  ext i j
  simp [relocate]

theorem relocate_inverse {I J : Type*} (e : I ≃ J) (M : CMatrix J J) :
    relocate e (relocate e.symm M) = M := by
  ext i j
  simp [relocate]

def wireBasisEquiv {W V : Type*} (e : W ≃ V) : Basis W ≃ Basis V where
  toFun a := a ∘ e.symm
  invFun a := a ∘ e
  left_inv a := by funext w; simp
  right_inv a := by funext w; simp

def sumBasisEquiv (W V : Type*) : Basis (W ⊕ V) ≃ (Basis W × Basis V) where
  toFun a := (fun w => a (.inl w), fun v => a (.inr v))
  invFun a := Sum.elim a.1 a.2
  left_inv a := by funext w; cases w <;> rfl
  right_inv a := rfl

namespace Pauli
def relabel {W V : Type*} (e : W ≃ V) (p : Pauli W) : Pauli V :=
  ⟨p.phaseIndex, p.x ∘ e.symm, p.z ∘ e.symm⟩

def join {W V : Type*} (p : Pauli W) (q : Pauli V) : Pauli (W ⊕ V) :=
  ⟨phaseAdd p.phaseIndex q.phaseIndex, Sum.elim p.x q.x, Sum.elim p.z q.z⟩

def leftPart {W V : Type*} (p : Pauli (W ⊕ V)) : Pauli W :=
  ⟨p.phaseIndex, fun w => p.x (.inl w), fun w => p.z (.inl w)⟩

def rightPart {W V : Type*} (p : Pauli (W ⊕ V)) : Pauli V :=
  ⟨0, fun v => p.x (.inr v), fun v => p.z (.inr v)⟩

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem relabel_matrix (e : W ≃ V) (p : Pauli W) :
    (p.relabel e).matrix = relocate (wireBasisEquiv e) p.matrix := by
  ext a b
  simp only [matrix, relabel, relocate, Matrix.submatrix_apply, Matrix.smul_apply,
    smul_eq_mul, FiniteTensor.matrix_apply, Function.comp_apply, wireBasisEquiv,
    Equiv.coe_fn_symm_mk]
  congr 1
  simpa only [e.apply_symm_apply] using
    (e.symm.prod_comp (fun w => qubitPauli (p.x w) (p.z w) (a (e w)) (b (e w))))

theorem join_matrix (p : Pauli W) (q : Pauli V) :
    relocate (sumBasisEquiv W V) (p.join q).matrix = p.matrix ⊗ₖ q.matrix := by
  ext a b
  simp [relocate, sumBasisEquiv, matrix, join, FiniteTensor.matrix,
    Fintype.prod_sum_type, Matrix.kronecker_apply, phase_add]
  ring

theorem split_matrix (p : Pauli (W ⊕ V)) :
    relocate (sumBasisEquiv W V) p.matrix = p.leftPart.matrix ⊗ₖ p.rightPart.matrix := by
  ext a b
  simp [relocate, sumBasisEquiv, matrix, leftPart, rightPart, FiniteTensor.matrix,
    Fintype.prod_sum_type, Matrix.kronecker_apply, phase]
  ring

end Pauli

/-- Matrix normalizer on the full finite labeled-wire function basis. -/
def IsWireClifford {W : Type*} [Fintype W] [DecidableEq W]
    (U : CMatrix (Basis W) (Basis W)) : Prop :=
  IsEncoding U ∧ ∀ p : Pauli W, ∃ q : Pauli W, U*p.matrix*Uᴴ=q.matrix

theorem identity_isWireClifford {W : Type*} [Fintype W] [DecidableEq W] :
    IsWireClifford (1 : CMatrix (Basis W) (Basis W)) := by
  exact ⟨by simp [IsEncoding], fun p => ⟨p, by simp⟩⟩

theorem isWireClifford_mul {W : Type*} [Fintype W] [DecidableEq W]
    (U V : CMatrix (Basis W) (Basis W)) (hU : IsWireClifford U) (hV : IsWireClifford V) :
    IsWireClifford (U*V) := by
  constructor
  · change (U*V)ᴴ*(U*V)=1
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU.1, Matrix.one_mul, hV.1]
  · intro p
    obtain ⟨q,hq⟩ := hV.2 p
    obtain ⟨r,hr⟩ := hU.2 q
    refine ⟨r, ?_⟩
    calc
      _ = U*(V*p.matrix*Vᴴ)*Uᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = r.matrix := by rw [hq,hr]

end SixBirdsBH.Evaporation
