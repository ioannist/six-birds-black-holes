import SixBirdsBH.Decoding.LiteralNative.Product

noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.NativeLeftReturn
variable {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

/-- Actual code family with its real finite hidden indices fixed generically,
before specializing the word to a particular original source chart. -/
def actualNativeReferenceOutput (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) : Density (R×Basis (Fin 1)) := by
  let code:=nativeOutputCode word
  letI : Fintype (MultiHistory code.1.2.1.val):=SixBirdsBH.Instruments.programHistoryFintype _
  letI : Fintype (Unselected code.1.2.2.1):=inferInstance
  letI : Fintype (Basis (Unselected code.1.2.2.1)):=inferInstance
  exact ((quantumCodeFamily code).withReference R).apply ρ

theorem actualNativeReferenceOutput_eq_named (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) : actualNativeReferenceOutput word ρ=namedOutput word ρ := by
  unfold actualNativeReferenceOutput
  exact native_code_family_return word ρ

theorem actualNativeReferenceOutput_left_fixed (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) (A : CMatrix R R) (P : CMatrix (Basis W) _)
    (Q : CMatrix (Basis (Fin 1)) _) (hs:(A ⊗ₖ P)*ρ.matrix=ρ.matrix)
    (hw:cliffordCircuitMatrix word*tensorOnSum P (1 : CMatrix (Basis (Fin 1)) _)=
      tensorOnSum (1 : CMatrix (Basis W) _) Q*cliffordCircuitMatrix word) :
    (A ⊗ₖ Q)*(actualNativeReferenceOutput word ρ).matrix=(actualNativeReferenceOutput word ρ).matrix := by
  rw [actualNativeReferenceOutput_eq_named]
  exact named_output_left_fixed word ρ A P Q hs hw

theorem actualNativeReferenceOutput_prepared_eigen (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (R×Basis W)) (K : CMatrix (Basis (W⊕Fin 1)) _)
    (Q : CMatrix (Basis (Fin 1)) _) (ell : ℂ)
    (hp:((1 : CMatrix R R) ⊗ₖ K)*(namedPrepare (D:=Fin 1) ρ).matrix=
      ell • (namedPrepare (D:=Fin 1) ρ).matrix)
    (hw:cliffordCircuitMatrix word*K=tensorOnSum (1 : CMatrix (Basis W) _) Q*cliffordCircuitMatrix word) :
    ((1 : CMatrix R R) ⊗ₖ Q)*(actualNativeReferenceOutput word ρ).matrix=
      ell • (actualNativeReferenceOutput word ρ).matrix := by
  have h:=reference_output_eigen_prepared word ρ K Q ell hp hw
  rw [native_code_family_return] at h
  simpa only [actualNativeReferenceOutput_eq_named] using h

theorem actualNativeReferenceOutput_reference [Nonempty R]
    (word : List (CliffordGate (W⊕Fin 1))) (ρ : Density (R×Basis W)) :
    (actualNativeReferenceOutput word ρ).marginalRight=ρ.marginalRight := by
  unfold actualNativeReferenceOutput
  exact quantum_reference_marginal _ _

variable {F : Type} [Fintype F] [DecidableEq F]
theorem actualNativeReferenceOutput_EF (word : List (CliffordGate (W⊕Fin 1)))
    (ρ : Density (Basis ((Fin 1)⊕F)×Basis W)) :
    ((actualNativeReferenceOutput word ρ).reindex efBellChart).marginalRight=
      (ρ.marginalRight.reindex environmentEFChart).marginalRight := by
  have h:=native_EF_preserved word ρ
  rw [native_code_family_return] at h
  simpa only [actualNativeReferenceOutput_eq_named] using h

#print axioms actualNativeReferenceOutput_eq_named
#print axioms actualNativeReferenceOutput_left_fixed
#print axioms actualNativeReferenceOutput_prepared_eigen
#print axioms actualNativeReferenceOutput_reference
#print axioms actualNativeReferenceOutput_EF
end SixBirdsBH.Decoding.LiteralNative
