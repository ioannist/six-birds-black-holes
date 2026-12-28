import SixBirdsBH.Evaporation.ConditionedPreparation

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem wireTensor_clifford_right (ρ : Density (Basis W)) (σ : Density (Basis V))
    (word : List (CliffordGate V)) :
    (wireTensor ρ σ).encode
      (cliffordCircuitMatrix (word.map (CliffordGate.map (Function.Embedding.inr : V ↪ W ⊕ V))))
      (cliffordCircuit_isClifford _).1=
        wireTensor ρ (σ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _).1) := by
  apply density_reindex_injective (sumBasisEquiv W V)
  unfold wireTensor
  rw [density_reindex_encode,density_reindex_trans,density_reindex_trans]
  simp only [Equiv.symm_trans_self]
  apply density_ext
  change relocate (sumBasisEquiv W V) (cliffordCircuitMatrix _)*
      (ρ.matrix ⊗ₖ σ.matrix)*
      (relocate (sumBasisEquiv W V) (cliffordCircuitMatrix _))ᴴ= _
  rw [cliffordWord_map_inr]
  simp only [tensorOnSum,relocate_inverse,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  rfl

theorem density_clifford_relabel (e : W ≃ V) (ρ : Density (Basis W))
    (word : List (CliffordGate W)) :
    (ρ.encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford _).1).reindex (wireBasisEquiv e)=
      (ρ.reindex (wireBasisEquiv e)).encode
        (cliffordCircuitMatrix (word.map (CliffordGate.map e.toEmbedding)))
        (cliffordCircuit_isClifford _).1 := by
  rw [density_reindex_encode]
  apply density_ext
  simp only [Density.encode]
  rw [cliffordWord_map_equiv]

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- The only varying input flags are the diary. The common word below has
no dependence on those flags and acts on formation/purifier wires alone. -/
def classicalPurifiedFlags (d : D → Bool) : (ClassicalWires D F Z ⊕ F) → Bool :=
  Sum.elim (classicalFlags d (fun _ => false)) (fun _ => false)

def classicalFormationWord : List (CliffordGate (ClassicalWires D F Z ⊕ F)) :=
  ((bellPreparationWord F).map (CliffordGate.map
    (Function.Embedding.inr : (F ⊕ F) ↪ ((D ⊕ Z) ⊕ (F ⊕ F))))).map
      (CliffordGate.map (classicalPurificationRegroup D F Z).toEmbedding)

theorem classical_purified_common_word (d : D → Bool) :
    (basisState (flagWord (classicalPurifiedFlags (F:=F) (Z:=Z) d))).encode
      (cliffordCircuitMatrix (classicalFormationWord (D:=D) (F:=F) (Z:=Z)))
      (cliffordCircuit_isClifford _).1=
        (classicalFormationPurified (F:=F) (Z:=Z) d).reindex
          (sumBasisEquiv (ClassicalWires D F Z) F).symm := by
  let ρ := wireTensor (basisState (Sum.elim (flagWord d) (zeroWord Z)))
    (basisState (zeroWord (F ⊕ F)))
  have hs : ρ.reindex (wireBasisEquiv (classicalPurificationRegroup D F Z))=
      basisState (flagWord (classicalPurifiedFlags (F:=F) (Z:=Z) d)) := by
    dsimp only [ρ]
    rw [wireTensor_basis,basisState_reindex]
    apply congrArg basisState
    funext w
    rcases w with (q | f | z) | e <;> rfl
  have he := wireTensor_clifford_right
    (basisState (Sum.elim (flagWord d) (zeroWord Z)))
    (basisState (zeroWord (F ⊕ F))) (bellPreparationWord F)
  change ρ.encode _ _=_ at he
  have hb : (basisState (zeroWord (F ⊕ F))).encode (cliffordCircuitMatrix (bellPreparationWord F))
      (cliffordCircuit_isClifford _).1=bellWireDensity F := bellPreparationWord_density F
  rw [hb] at he
  have hr := congrArg (Density.reindex (wireBasisEquiv (classicalPurificationRegroup D F Z))) he
  rw [density_clifford_relabel,hs] at hr
  change (basisState _).encode _ _=_ at hr
  unfold classicalFormationWord
  rw [hr]
  unfold classicalFormationPurified formationPurified
  rw [← wireTensor_basis,← basisState_tensor]
  apply density_ext
  ext a b
  rfl

end SixBirdsBH.Evaporation
