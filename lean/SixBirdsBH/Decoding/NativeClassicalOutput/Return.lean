import SixBirdsBH.Decoding.NativeClassicalOutput.Code

/-! P65 DRAFT: application of the earned generic laws. Actual prepared-input
signed eigenrelations and actual literal-word intertwiners yield a basis output
and the SAME native classical code's point law. No output/correctness field is
assumed, and the code never takes diary or formation labels as input. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

theorem named_preparation_matrix (ρ : Density (Basis W)) :
    (namedPreparationDensity (D:=D) ρ).matrix=
      relocate (sumBasisEquiv W D).symm (ρ.matrix ⊗ₖ (basisState (zeroWord D)).matrix) :=
  appendBasisFamily_map _ _ _

theorem singletonZ_vacuum_left_fixed (d : D) :
    (CliffordGate.single .z d).matrix*(basisState (zeroWord D)).matrix=
      (basisState (zeroWord D)).matrix := by
  rw [singletonZ_diagonal]
  ext a b
  rw [Matrix.diagonal_mul]
  by_cases ha : a=zeroWord D
  · subst a
    simp [qubitSign,zeroWord]
  · simp [basisState,Density.pure,Matrix.vecMulVec,ha]

/-- The actual rad(P)*fresh-Z input operator has the original eigenvalue on
real zero preparation. Z may be any actual vacuum-fixing matrix; singleton Z is
proved to satisfy that hypothesis, with no fresh-bit oracle or source label. -/
theorem named_preparation_product_eigen (ρ : Density (Basis W))
    (P : CMatrix (Basis W) (Basis W)) (Z : CMatrix (Basis D) (Basis D)) (ell : ℂ)
    (hsource : P*ρ.matrix=ell • ρ.matrix)
    (hzero : Z*(basisState (zeroWord D)).matrix=(basisState (zeroWord D)).matrix) :
    (tensorOnSum P (1 : CMatrix (Basis D) (Basis D))*
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Z)*
        (namedPreparationDensity (D:=D) ρ).matrix=
      ell • (namedPreparationDensity (D:=D) ρ).matrix := by
  rw [named_preparation_matrix]
  unfold tensorOnSum
  rw [←relocate_mul,←relocate_mul]
  change relocate (sumBasisEquiv W D).symm
      (((P ⊗ₖ (1 : CMatrix (Basis D) (Basis D)))*
        ((1 : CMatrix (Basis W) (Basis W)) ⊗ₖ Z))*
          (ρ.matrix ⊗ₖ (basisState (zeroWord D)).matrix))=
    relocate (sumBasisEquiv W D).symm
      (ell • (ρ.matrix ⊗ₖ (basisState (zeroWord D)).matrix))
  apply congrArg (relocate (sumBasisEquiv W D).symm)
  rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,hsource,hzero]
  ext ⟨a,d⟩ ⟨b,e⟩
  simp [Matrix.kronecker_apply,Matrix.smul_apply]
  ring

/-- K can be the real kickback input rad(P_d)*Zanc_d. It must be earned on the
actual prepared joint state; rad(P_d) is not silently substituted for it. -/
theorem named_basis_of_prepared_z_eigen (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (Basis W)) (diary : D → Bool)
    (K : D → CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)))
    (hprep : ∀ d,K d*(namedPreparationDensity (D:=D) ρ).matrix=
      bitSign (diary d) • (namedPreparationDensity (D:=D) ρ).matrix)
    (hword : ∀ d,cliffordCircuitMatrix word*K d=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) (CliffordGate.single .z d).matrix*
        cliffordCircuitMatrix word) :
    namedReadoutDensity word ρ=basisState (flagWord diary) := by
  apply basis_of_z_generator_eigen
  intro d
  exact named_readout_eigen_of_prepared word ρ (K d) (CliffordGate.single .z d).matrix
    (bitSign (diary d)) (hprep d) (hword d)

/-- One native code generated solely from word and the named wires, with the
actual free fresh-D handler, succeeds on every input satisfying the independently
earned preparation/operator laws. Empty D is included without a measurement. -/
theorem native_classical_from_prepared_eigen (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (Basis W)) (diary : D → Bool)
    (K : D → CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)))
    (hprep : ∀ d,K d*(namedPreparationDensity (D:=D) ρ).matrix=
      bitSign (diary d) • (namedPreparationDensity (D:=D) ρ).matrix)
    (hword : ∀ d,cliffordCircuitMatrix word*K d=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) (CliffordGate.single .z d).matrix*
        cliffordCircuitMatrix word) :
    codeReadout (nativeClassicalCode word) ρ=FiniteLaw.point diary :=
  native_classical_basis_return word ρ diary
    (named_basis_of_prepared_z_eigen word ρ diary K hprep hword)

#print axioms named_preparation_matrix
#print axioms singletonZ_vacuum_left_fixed
#print axioms named_preparation_product_eigen
#print axioms named_basis_of_prepared_z_eigen
#print axioms native_classical_from_prepared_eigen
end SixBirdsBH.Decoding.NativeClassicalOutput
