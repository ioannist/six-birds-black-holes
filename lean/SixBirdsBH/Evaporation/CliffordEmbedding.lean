import SixBirdsBH.Evaporation.PauliTransport

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

theorem relocate_injective {I J : Type*} (e : I ≃ J) : Function.Injective (relocate e) := by
  intro M N h
  have hh := congrArg (relocate e.symm) h
  simpa only [relocate_symm] using hh

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem isWireClifford_relabel (e : W ≃ V) (U : CMatrix (Basis W) (Basis W))
    (hU : IsWireClifford U) : IsWireClifford (relocate (wireBasisEquiv e) U) := by
  refine ⟨relocate_isometry _ _ hU.1, ?_⟩
  intro p
  obtain ⟨q,hq⟩ := hU.2 (p.relabel e.symm)
  refine ⟨q.relabel e, ?_⟩
  have hp : relocate (wireBasisEquiv e) (p.relabel e.symm).matrix = p.matrix := by
    rw [Pauli.relabel_matrix]
    exact relocate_symm (wireBasisEquiv e).symm p.matrix
  have hh := congrArg (relocate (wireBasisEquiv e)) hq
  rw [relocate_mul, relocate_mul, relocate_adjoint, hp] at hh
  rw [Pauli.relabel_matrix]
  exact hh

def tensorOnSum (M : CMatrix (Basis W) (Basis W)) (N : CMatrix (Basis V) (Basis V)) :
    CMatrix (Basis (W ⊕ V)) (Basis (W ⊕ V)) :=
  relocate (sumBasisEquiv W V).symm (M ⊗ₖ N)

theorem isWireClifford_tensor (M : CMatrix (Basis W) (Basis W))
    (N : CMatrix (Basis V) (Basis V)) (hU : IsWireClifford M) (hV : IsWireClifford N) :
    IsWireClifford (tensorOnSum M N) := by
  refine ⟨relocate_isometry _ _ (local_product_isometry M N hU.1 hV.1), ?_⟩
  intro p
  obtain ⟨q,hq⟩ := hU.2 p.leftPart
  obtain ⟨r,hr⟩ := hV.2 p.rightPart
  refine ⟨q.join r, ?_⟩
  apply relocate_injective (sumBasisEquiv W V)
  rw [relocate_mul, relocate_mul, relocate_adjoint, Pauli.join_matrix, Pauli.split_matrix]
  simp only [tensorOnSum, relocate_inverse]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, hq, hr]

/-- Full labeled-wire normalizer recognition returns to the previously proved
spectral theorem on any declared radiation/complement split. -/
theorem isWireClifford_cut (U : CMatrix (Basis (W ⊕ V)) (Basis (W ⊕ V)))
    (hU : IsWireClifford U) : IsClifford (relocate (sumBasisEquiv W V) U) := by
  refine ⟨relocate_isometry _ _ hU.1, ?_⟩
  intro p
  obtain ⟨q,hq⟩ := hU.2 (p.radiation.join p.complement)
  refine ⟨⟨q.leftPart,q.rightPart⟩, ?_⟩
  have hh := congrArg (relocate (sumBasisEquiv W V)) hq
  rw [relocate_mul, relocate_mul, relocate_adjoint, Pauli.join_matrix,
    Pauli.split_matrix] at hh
  exact hh

end SixBirdsBH.Evaporation
