import SixBirdsBH.Decoding.RuntimeOutput.Chart

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.MultiAncilla
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput
variable {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

theorem zero_Unit_Fin1 (a b : Basis (Fin 1)) :
    (basisState (zeroWord Unit)).matrix (fun _=>a 0) (fun _=>b 0)=
      (basisState (zeroWord (Fin 1))).matrix a b := by
  have h : (basisState (zeroWord Unit)).reindex (wireBasisEquiv unitFinOne)=
      basisState (zeroWord (Fin 1)) := by
    rw [basisState_reindex]
    rfl
  exact congrArg (fun ρ=>ρ.matrix a b) h

/-- Trace only inaccessible physical wires; E remains fully quantum. -/
theorem full_preparation (A : Finset P) (ρ : Density (Basis P × Basis E)) :
    ((freshSource ρ).reindex (fullAccessChart A)).marginalRight=
      namedPrepare (D:=Fin 1) (jointAccess A ρ) := by
  apply density_reindex_injective (referenceTraceChart (Basis E) (sumBasisEquiv (Selected A) (Fin 1)))
  rw [named_prepare_tensor]
  apply density_ext
  ext ⟨⟨e,a⟩,d⟩ ⟨⟨f,b⟩,c⟩
  change (∑u : Basis (Unselected A),
    ρ.matrix ((physicalSelectionChart A).symm (a,u),e)
      ((physicalSelectionChart A).symm (b,u),f)*
      (basisState (zeroWord Unit)).matrix (fun _=>d 0) (fun _=>c 0))=
    (∑u : Basis (Unselected A),ρ.matrix ((physicalSelectionChart A).symm (a,u),e)
      ((physicalSelectionChart A).symm (b,u),f))*
      (basisState (zeroWord (Fin 1))).matrix d c
  simp only [zero_Unit_Fin1,Finset.sum_mul]

/-- Actual local unitary commutes with tracing the unselected physical part. -/
theorem full_evolved (A : Finset P) (word : List (CliffordGate (Selected A ⊕ Unit)))
    (ρ : Density (Basis P × Basis E)) :
    ((fullDecoded A word ρ).reindex (fullAccessChart A)).marginalRight=
      namedEvolved (liftPairWord (0 : Fin 1) word) (jointAccess A ρ) := by
  rw [named_evolved_encode]
  apply density_ext
  change partialTraceRight
    (relocate (fullAccessChart A)
      (cliffordCircuitMatrix (fullSelectedWord A word)*(freshSource ρ).matrix*
        (cliffordCircuitMatrix (fullSelectedWord A word))ᴴ))=_
  rw [relocate_mul,relocate_mul,relocate_adjoint,fullAccess_operator,
    partialTraceRight_local_isometry _ (1 : CMatrix (Basis (Unselected A)) _) (by simp [IsEncoding])]
  have h := congrArg Density.matrix (full_preparation A ρ)
  change partialTraceRight (relocate (fullAccessChart A) (freshSource ρ).matrix)=_ at h
  rw [h]
  rfl

#print axioms zero_Unit_Fin1
#print axioms full_preparation
#print axioms full_evolved
end SixBirdsBH.Decoding.RuntimeOutput
