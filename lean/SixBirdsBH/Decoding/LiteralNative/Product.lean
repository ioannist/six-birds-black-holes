import SixBirdsBH.Decoding.LiteralNative.Joint

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Access SixBirdsBH.Decoding.PartialCut SixBirdsBH.Recovery.InputKernel
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeLeftReturn
open SixBirdsBH.Decoding.NativeClassicalOutput SixBirdsBH.Decoding.BellReturn
open SixBirdsBH.Decoding.PartialCutCoherentCompiler SixBirdsBH.Decoding.MultiAncilla

section Product
variable {R : Type} [Fintype R] [DecidableEq R]

theorem one_bit_reference_product (ρ : Density (R×Basis (Fin 1))) (b : Bool)
    (he:((1 : CMatrix R R) ⊗ₖ (registerPauli true (0 : Fin 1)).matrix)*ρ.matrix=
      (if b then (-1 : ℂ) else 1) • ρ.matrix) :
    ρ=ρ.marginalRight.tensor (basisState (flagWord (fun _ : Fin 1=>b))) := by
  let t : Basis (Fin 1) := flagWord (fun _=>b)
  have hentry (r s : R) (a c : Basis (Fin 1)) :
      qubitSign (a 0)*ρ.matrix (r,a) (s,c)=(if b then (-1 : ℂ) else 1)*ρ.matrix (r,a) (s,c) := by
    have h:=congrArg (fun M=>M (r,a) (s,c)) he
    dsimp only at h
    rw [registerPauli_single_matrix] at h
    change (((1 : CMatrix R R) ⊗ₖ (CliffordGate.single .z (0 : Fin 1)).matrix)*ρ.matrix) (r,a) (s,c) = _ at h
    rw [singletonZ_diagonal,tensor_diagonal_left_entry] at h
    simpa only [Matrix.one_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Matrix.smul_apply,smul_eq_mul] using h
  have hrow (r s : R) (a c : Basis (Fin 1)) (ha:a≠t) : ρ.matrix (r,a) (s,c)=0 := by
    have h:=hentry r s a c
    have htwo (x : Qubit) : x=0 ∨ x=1 := by fin_cases x <;> simp
    cases hb:b with
    | false =>
      rcases htwo (a 0) with hq|hq
      · exfalso
        apply ha
        funext i
        fin_cases i
        simpa [t,flagWord,hb] using hq
      · norm_num [qubitSign,hq,hb] at h
        first | exact h | linear_combination (-1/2 : ℂ)*h
    | true =>
      rcases htwo (a 0) with hq|hq
      · norm_num [qubitSign,hq,hb] at h
        first | exact h | linear_combination (1/2 : ℂ)*h
      · exfalso
        apply ha
        funext i
        fin_cases i
        simpa [t,flagWord,hb] using hq
  have hcol (r s : R) (a c : Basis (Fin 1)) (hc:c≠t) : ρ.matrix (r,a) (s,c)=0 := by
    have h:=congrArg (fun M=>M (r,a) (s,c)) ρ.positive.isHermitian.eq
    simpa only [Matrix.conjTranspose_apply,hrow s r c a hc,star_zero] using h.symm
  have ht (r s : R) : ρ.marginalRight.matrix r s=ρ.matrix (r,t) (s,t) := by
    change (∑a,ρ.matrix (r,a) (s,a))=_
    apply Finset.sum_eq_single t
    · intro a _ ha;exact hrow r s a a ha
    · simp
  change ρ=ρ.marginalRight.tensor (basisState t)
  apply density_ext
  ext ⟨r,a⟩ ⟨s,c⟩
  by_cases ha:a=t <;> by_cases hc:c=t
  · subst a c
    change _=ρ.marginalRight.matrix r s*(basisState t).matrix t t
    rw [ht]
    simp [basisState,Density.pure,Matrix.vecMulVec]
  · simp only [Density.tensor,Matrix.kronecker_apply]
    rw [hcol r s a c hc]
    simp [basisState,Density.pure,Matrix.vecMulVec,hc]
  · simp only [Density.tensor,Matrix.kronecker_apply]
    rw [hrow r s a c ha]
    simp [basisState,Density.pure,Matrix.vecMulVec,ha]
  · simp only [Density.tensor,Matrix.kronecker_apply]
    rw [hrow r s a c ha]
    simp [basisState,Density.pure,Matrix.vecMulVec,ha]

variable {D : Type} [Fintype D] [DecidableEq D]
theorem external_bell_product (ρ : Density (R×(Basis D×Basis D)))
    (h:∀b d,((1 : CMatrix R R) ⊗ₖ
      ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix))*ρ.matrix=ρ.matrix) :
    ρ=ρ.marginalRight.tensor (bellDensity (Basis D)) := by
  have hb (b : Bool) (d : D) :
      ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix)*
        (ρ.reindex (Equiv.prodComm R (Basis D×Basis D))).marginalRight.matrix=
        (ρ.reindex (Equiv.prodComm R (Basis D×Basis D))).marginalRight.matrix := by
    have he:=congrArg (relocate (Equiv.prodComm R (Basis D×Basis D))) (h b d)
    have hp:relocate (Equiv.prodComm R (Basis D×Basis D))
        ((1 : CMatrix R R) ⊗ₖ ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix))=
        ((registerPauli b d).matrix ⊗ₖ (registerPauli b d).matrix) ⊗ₖ (1 : CMatrix R R) := by
      ext ⟨⟨a,c⟩,r⟩ ⟨⟨a',c'⟩,s⟩
      simp [relocate,Matrix.kronecker_apply,mul_comm]
    rw [relocate_mul,hp] at he
    have ht:=congrArg partialTraceRight he
    rw [partialTrace_left_mul] at ht
    exact ht
  apply bell_marginal_product
  apply bell_of_generator_left_fixed
  · intro d;simpa only [registerPauli_bell_axis] using hb false d
  · intro d;simpa only [registerPauli_bell_axis] using hb true d
end Product

variable {F : Type} [Fintype F] [DecidableEq F]
def efBellChart : (Basis ((Fin 1)⊕F)×Basis (Fin 1)) ≃
    (Basis F×(Basis (Fin 1)×Basis (Fin 1))) where
  toFun p := (fun f=>p.1 (.inr f),(fun d=>p.1 (.inl d),p.2))
  invFun p := (Sum.elim p.2.1 p.1,p.2.2)
  left_inv p := by apply Prod.ext;funext d;cases d <;> rfl;rfl
  right_inv _ := rfl

def environmentEFChart : Basis ((Fin 1)⊕F) ≃ (Basis F×Basis (Fin 1)) :=
  (sumBasisEquiv (Fin 1) F).trans (Equiv.prodComm _ _)

theorem efBell_operator (b : Bool) :
    relocate (efBellChart (F:=F))
      (tensorOnSum (registerPauli b (0 : Fin 1)).matrix (1 : CMatrix (Basis F) _) ⊗ₖ
        (registerPauli b (0 : Fin 1)).matrix)=
      (1 : CMatrix (Basis F) _) ⊗ₖ
        ((registerPauli b (0 : Fin 1)).matrix ⊗ₖ (registerPauli b (0 : Fin 1)).matrix) := by
  ext ⟨e,r,o⟩ ⟨f,s,p⟩
  change ((registerPauli b (0 : Fin 1)).matrix r s*(if e=f then 1 else 0))*
    (registerPauli b (0 : Fin 1)).matrix o p=
    (if e=f then 1 else 0)*((registerPauli b (0 : Fin 1)).matrix r s*
      (registerPauli b (0 : Fin 1)).matrix o p)
  ring

theorem efBell_marginal (ρ : Density (Basis ((Fin 1)⊕F)×Basis (Fin 1))) :
    (ρ.reindex efBellChart).marginalRight=
      (ρ.marginalRight.reindex environmentEFChart).marginalRight := by
  apply density_ext
  ext e f
  simp [Density.marginalRight,partialTraceRight,Density.reindex,efBellChart,environmentEFChart,
    sumBasisEquiv,Fintype.sum_prod_type]

variable {W : Type} [Fintype W] [DecidableEq W]
theorem native_EF_preserved (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (Basis ((Fin 1)⊕F)×Basis W)) :
    ((((quantumCodeFamily (nativeOutputCode word)).withReference (Basis ((Fin 1)⊕F))).apply ρ).reindex efBellChart).marginalRight=
      (ρ.marginalRight.reindex environmentEFChart).marginalRight := by
  rw [efBell_marginal,quantum_reference_marginal]

#print axioms one_bit_reference_product
#print axioms external_bell_product
#print axioms efBell_operator
#print axioms efBell_marginal
#print axioms native_EF_preserved
end SixBirdsBH.Decoding.LiteralNative
