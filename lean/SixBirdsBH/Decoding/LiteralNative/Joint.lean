import SixBirdsBH.Decoding.LiteralNative.Purified
import SixBirdsBH.Decoding.LiteralNative.Return
import SixBirdsBH.Decoding.QuantumOneSource

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeLeftReturn
open SixBirdsBH.Decoding.NativeClassicalOutput SixBirdsBH.Decoding.BellReturn
variable {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

/-- Trace only inaccessible PHYSICAL wires; keep every original external wire. -/
def jointAccessChart (A : Finset P) : (Basis P×Basis E) ≃
    ((Basis E×Basis (Selected A))×Basis (Unselected A)) where
  toFun p := ((p.2,(physicalSelectionChart A p.1).1),(physicalSelectionChart A p.1).2)
  invFun p := ((physicalSelectionChart A).symm (p.1.2,p.2),p.1.1)
  left_inv p := by cases p; simp
  right_inv p := by rcases p with ⟨⟨e,a⟩,b⟩; simp

def jointAccess (A : Finset P) (ρ : Density (Basis P×Basis E)) :=
  (ρ.reindex (jointAccessChart A)).marginalRight

theorem jointAccess_operator (A : Finset P) (U : CMatrix (Basis P) _) (R : CMatrix (Basis E) _)
    (V : CMatrix (Basis (Selected A)) _)
    (hU:relocate (physicalSelectionChart A) U=V ⊗ₖ (1 : CMatrix (Basis (Unselected A)) _)) :
    relocate (jointAccessChart A) (U ⊗ₖ R)=
      (R ⊗ₖ V) ⊗ₖ (1 : CMatrix (Basis (Unselected A)) _) := by
  ext ⟨⟨e,a⟩,b⟩ ⟨⟨f,a'⟩,b'⟩
  have he:=congrArg (fun M=>M (a,b) (a',b')) hU
  change U ((physicalSelectionChart A).symm (a,b)) ((physicalSelectionChart A).symm (a',b'))=
    V a a'*(if b=b' then 1 else 0) at he
  change U ((physicalSelectionChart A).symm (a,b)) ((physicalSelectionChart A).symm (a',b'))*R e f=
    (R e f*V a a')*(if b=b' then 1 else 0)
  rw [he]
  ring

theorem jointAccess_left_eigen (A : Finset P) (ρ : Density (Basis P×Basis E))
    (p : Pauli P) (R : CMatrix (Basis E) _) (ell : ℂ)
    (hp:p.binary∈supportedOn A) (hs:(p.matrix ⊗ₖ R)*ρ.matrix=ell • ρ.matrix) :
    (R ⊗ₖ (accessPauli A p).matrix)*(jointAccess A ρ).matrix=ell • (jointAccess A ρ).matrix := by
  classical
  have he:=congrArg (relocate (jointAccessChart A)) hs
  rw [relocate_mul,jointAccess_operator A _ R _ (supported_pauli_matrix_return A p hp),relocate_smul] at he
  have ht:=congrArg partialTraceRight he
  rw [partialTrace_left_mul,partialTrace_smul] at ht
  exact ht

theorem jointAccess_environment (A : Finset P) (ρ : Density (Basis P×Basis E)) :
    (jointAccess A ρ).marginalRight=(ρ.reindex (Equiv.prodComm (Basis P) (Basis E))).marginalRight := by
  classical
  apply density_ext
  ext e f
  change (∑a,∑b,ρ.matrix ((physicalSelectionChart A).symm (a,b),e)
    ((physicalSelectionChart A).symm (a,b),f))=∑p,ρ.matrix (p,e) (p,f)
  simpa only [Fintype.sum_prod_type] using
    (physicalSelectionChart A).symm.sum_comp (fun p=>ρ.matrix (p,e) (p,f))

variable {D F Z : Type} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin n}

theorem supplied_joint_coherent_axis (S : LegalSchedule order) (c : EvaporationClock n)
    (A : Finset (ClassicalWires D F Z)) (b : Bool) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels)
    (hp:(suppliedPhysical (S.compiled c.val) b d s).binary∈supportedOn A) :
    (tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _) ⊗ₖ
      (suppliedAccess (S.compiled c.val) A b d s).matrix)*
      (jointAccess A (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val)).matrix=
      (jointAccess A (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val)).matrix := by
  have h:=jointAccess_left_eigen A (S.state (coherentInitial (D:=D) (F:=F) (Z:=Z)) c.val)
    (suppliedPhysical (S.compiled c.val) b d s)
    (tensorOnSum (registerPauli b d).matrix (1 : CMatrix (Basis F) _)) 1 hp
    (by simpa only [one_smul] using supplied_full_source_left_fixed S c b d s hs)
  simpa only [one_smul] using h

theorem supplied_joint_classical_purified_axis (S : LegalSchedule order) (c : EvaporationClock n)
    (A : Finset (ClassicalWires D F Z)) (d : D)
    (s : BinaryLabel (ClassicalWires D F Z)) (hs:s∈blankLabels)
    (hp:(suppliedPhysical (S.compiled c.val) true d s).binary∈supportedOn A)
    (diary : D→Bool) :
    ((1 : CMatrix (Basis F) _) ⊗ₖ (suppliedAccess (S.compiled c.val) A true d s).matrix)*
      (jointAccess A (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val)).matrix=
      (if diary d then (-1 : ℂ) else 1) •
        (jointAccess A (S.state (classicalFormationPurified (F:=F) (Z:=Z) diary) c.val)).matrix :=
  jointAccess_left_eigen A _ _ 1 _ hp (supplied_classical_purified_eigen S c d s hs diary)

section Prepared
variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

theorem append_product_operator (P : CMatrix (Basis W) _) (Z : CMatrix (Basis (Fin 1)) _) :
    relocate (referenceTraceChart R (sumBasisEquiv W (Fin 1)))
      ((1 : CMatrix R R) ⊗ₖ tensorOnSum P Z)=
      ((1 : CMatrix R R) ⊗ₖ P) ⊗ₖ Z := by
  ext ⟨⟨r,w⟩,d⟩ ⟨⟨s,v⟩,e⟩
  simp [relocate,referenceTraceChart,sumBasisEquiv,tensorOnSum,Matrix.kronecker_apply]
  ring

theorem reference_prepared_product_eigen (ρ : Density (R×Basis W))
    (P : CMatrix (Basis W) _) (Z : CMatrix (Basis (Fin 1)) _) (ell : ℂ)
    (hs:((1 : CMatrix R R) ⊗ₖ P)*ρ.matrix=ell • ρ.matrix)
    (hz:Z*(basisState (zeroWord (Fin 1))).matrix=(basisState (zeroWord (Fin 1))).matrix) :
    ((1 : CMatrix R R) ⊗ₖ tensorOnSum P Z)*(namedPrepare (D:=Fin 1) ρ).matrix=
      ell • (namedPrepare (D:=Fin 1) ρ).matrix := by
  apply relocate_injective (referenceTraceChart R (sumBasisEquiv W (Fin 1)))
  rw [relocate_mul,append_product_operator,relocate_smul]
  have ht:relocate (referenceTraceChart R (sumBasisEquiv W (Fin 1))) (namedPrepare (D:=Fin 1) ρ).matrix=
    ρ.matrix ⊗ₖ (basisState (zeroWord (Fin 1))).matrix := congrArg Density.matrix (named_prepare_tensor ρ)
  rw [ht,←Matrix.mul_kronecker_mul,hs,hz,Matrix.smul_kronecker]

theorem reference_output_eigen_prepared (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) (K : CMatrix (Basis (W⊕Fin 1)) _)
    (Q : CMatrix (Basis (Fin 1)) _) (ell : ℂ)
    (hp:((1 : CMatrix R R) ⊗ₖ K)*(namedPrepare (D:=Fin 1) ρ).matrix=
      ell • (namedPrepare (D:=Fin 1) ρ).matrix)
    (hw:cliffordCircuitMatrix word*K=tensorOnSum (1 : CMatrix (Basis W) _) Q*cliffordCircuitMatrix word) :
    ((1 : CMatrix R R) ⊗ₖ Q)*(((quantumCodeFamily (nativeOutputCode word)).withReference R).apply ρ).matrix=
      ell • (((quantumCodeFamily (nativeOutputCode word)).withReference R).apply ρ).matrix := by
  rw [native_code_family_return,named_output_trace]
  let U := (1 : CMatrix R R) ⊗ₖ cliffordCircuitMatrix word
  have hu:((1 : CMatrix R R) ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) _) Q)*U=
      U*((1 : CMatrix R R) ⊗ₖ K) := by
    dsimp [U]
    simp only [←Matrix.mul_kronecker_mul,Matrix.one_mul]
    rw [hw]
  have he:((1 : CMatrix R R) ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) _) Q)*
      (namedEvolved word ρ).matrix=ell • (namedEvolved word ρ).matrix := by
    rw [named_evolved_encode]
    change _*(U*(namedPrepare (D:=Fin 1) ρ).matrix*Uᴴ)=ell • (U*(namedPrepare (D:=Fin 1) ρ).matrix*Uᴴ)
    calc
      _=(U*((1 : CMatrix R R) ⊗ₖ K))*(namedPrepare (D:=Fin 1) ρ).matrix*Uᴴ := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hu]
      _=U*(((1 : CMatrix R R) ⊗ₖ K)*(namedPrepare (D:=Fin 1) ρ).matrix)*Uᴴ := by noncomm_ring
      _=_ := by rw [hp]; simp [Matrix.mul_smul,Matrix.smul_mul]
  have ht:=congrArg (fun M=>partialTraceRight (relocate (referenceTraceChart R (namedOutputChart (W:=W) (D:=Fin 1))) M)) he
  dsimp only at ht
  rw [relocate_mul,relocate_output_axis,relocate_smul,partialTrace_left_mul,partialTrace_smul] at ht
  exact ht
end Prepared

#print axioms jointAccess_operator
#print axioms jointAccess_left_eigen
#print axioms jointAccess_environment
#print axioms supplied_joint_coherent_axis
#print axioms supplied_joint_classical_purified_axis
#print axioms reference_prepared_product_eigen
#print axioms reference_output_eigen_prepared
end SixBirdsBH.Decoding.LiteralNative
