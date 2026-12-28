import SixBirdsBH.Evaporation.CliffordCircuit
import SixBirdsBH.Evaporation.CatalogPreparation

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem density_reindex_encode (e : I ≃ J) (ρ : Density I)
    (U : CMatrix I I) (hU : IsEncoding U) :
    (ρ.encode U hU).reindex e = (ρ.reindex e).encode
      (relocate e U) (relocate_isometry e U hU) := by
  apply density_ext
  change relocate e (U*ρ.matrix*Uᴴ) = relocate e U * relocate e ρ.matrix * (relocate e U)ᴴ
  rw [relocate_mul, relocate_mul, relocate_adjoint]

theorem density_encode_comp (ρ : Density I) (U V : CMatrix I I)
    (hU : IsEncoding U) (hV : IsEncoding V) (hVU : IsEncoding (V*U)) :
    (ρ.encode U hU).encode V hV = ρ.encode (V*U) hVU := by
  apply density_ext
  simp only [Density.encode, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem density_reindex_trans (ρ : Density I) (e : I ≃ J) (f : J ≃ K) :
    (ρ.reindex e).reindex f = ρ.reindex (e.trans f) := by
  apply density_ext
  rfl

theorem density_reindex_symm (ρ : Density I) (e : I ≃ J) :
    (ρ.reindex e).reindex e.symm = ρ := by
  apply density_ext
  ext i j
  simp [Density.reindex]

theorem density_reindex_injective (e : I ≃ J) : Function.Injective (Density.reindex e) := by
  intro ρ σ h
  have hh := congrArg (Density.reindex e.symm) h
  simpa only [density_reindex_symm] using hh

theorem basisState_reindex (b : I) (e : I ≃ J) :
    (basisState b).reindex e = basisState (e b) := by
  apply density_ext
  ext a c
  simp [basisState, Density.reindex, Density.pure, Matrix.vecMulVec, Equiv.symm_apply_eq]

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

def wireTensor (ρ : Density (Basis W)) (σ : Density (Basis V)) : Density (Basis (W ⊕ V)) :=
  (ρ.tensor σ).reindex (sumBasisEquiv W V).symm

theorem wireTensor_encode (ρ : Density (Basis W)) (σ : Density (Basis V))
    (p : Pauli W) (q : Pauli V) :
    (wireTensor ρ σ).encode (p.join q).matrix (p.join q).isometry =
      wireTensor (ρ.encode p.matrix p.isometry) (σ.encode q.matrix q.isometry) := by
  apply density_reindex_injective (sumBasisEquiv W V)
  rw [density_reindex_encode]
  apply density_ext
  change relocate (sumBasisEquiv W V) (p.join q).matrix *
      relocate (sumBasisEquiv W V) (relocate (sumBasisEquiv W V).symm (ρ.matrix ⊗ₖ σ.matrix)) *
      (relocate (sumBasisEquiv W V) (p.join q).matrix)ᴴ =
    relocate (sumBasisEquiv W V) (relocate (sumBasisEquiv W V).symm
      ((p.matrix*ρ.matrix*p.matrixᴴ) ⊗ₖ (q.matrix*σ.matrix*q.matrixᴴ)))
  rw [Pauli.join_matrix, relocate_inverse, relocate_inverse, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

def identityPauli (W : Type*) : Pauli W := ⟨0, fun _ => false, fun _ => false⟩

theorem identityPauli_matrix : (identityPauli W).matrix = 1 := by
  simp only [Pauli.matrix, identityPauli, phase, Fin.val_zero, pow_zero, one_smul,
    qubitPauli, Bool.false_eq_true, ↓reduceIte, Matrix.one_mul]
  exact FiniteTensor.matrix_one

theorem density_encode_identity (ρ : Density I) (h : IsEncoding (1 : CMatrix I I)) :
    ρ.encode 1 h = ρ := by
  apply density_ext
  simp [Density.encode]

theorem wireTensor_basis_frame (ρ : Density (Basis W)) (flags : V → Bool) :
    (wireTensor ρ (basisState (zeroWord V))).encode
        ((identityPauli W).join (flipPauli flags)).matrix
        ((identityPauli W).join (flipPauli flags)).isometry =
      wireTensor ρ (basisState (flagWord flags)) := by
  rw [wireTensor_encode, flipPauli_prepares_basis]
  congr 1
  apply density_ext
  simp [Density.encode, identityPauli_matrix]

end SixBirdsBH.Evaporation
