import SixBirdsBH.Decoding.NativeClassicalOutput.Basis
import SixBirdsBH.Decoding.BellReturn

/-! P65 DRAFT: actual unreferenced preparation/unitary/trace densities and Born
law transport. The optional eigenferry uses the ACTUAL prepared input operator
K, allowing K=globalRad(P)*Zanc; it never substitutes globalRad(P) alone. -/
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.BellReturn

/-- Reindex the actual rectangular preparation operators, before any word. -/
theorem kraus_output_reindex_apply {I O O' K : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O'] [Fintype K]
    (M : KrausFamily I O K) (N : KrausFamily I O' K) (e : O ≃ O')
    (h : ∀ k o i,N.op k o i=M.op k (e.symm o) i) (ρ : Density I) :
    N.apply ρ=(M.apply ρ).reindex e := by
  apply density_ext
  ext o p
  simp only [KrausFamily.apply,krausMap,Density.reindex,Matrix.submatrix_apply,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,h]

universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

def namedPreparationDensity (ρ : Density (Basis W)) : Density (Basis (W ⊕ D)) :=
  (appendBasisFamily (sumBasisEquiv W D) (zeroWord D)).apply ρ

def namedWordDensity (word : List (CliffordGate (W ⊕ D))) (ρ : Density (Basis W)) :
    Density (Basis (W ⊕ D)) :=
  (namedPreparationDensity (D:=D) ρ).encode (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1

def namedReadoutDensity (word : List (CliffordGate (W ⊕ D))) (ρ : Density (Basis W)) :
    Density (Basis D) := ((namedWordDensity word ρ).reindex namedOutputChart).marginalRight

def nativeWordDensity (word : List (CliffordGate (W ⊕ D))) (ρ : Density (Basis W)) :
    Density (Basis (AncillaWires W (Fintype.card D))) :=
  ((ancillaPrepare (W:=W) (Fintype.card D)).apply ρ).encode
    (placedWordMatrix (nativePlacedWord word)) (placedWord_isometry _)

theorem native_prepare_physical (ρ : Density (Basis W)) :
    (ancillaPrepare (W:=W) (Fintype.card D)).apply ρ=
      (namedPreparationDensity (D:=D) ρ).reindex (wireBasisEquiv namedAncillaChart) := by
  apply kraus_output_reindex_apply
  intro k b x
  cases k
  exact native_prepare_operator_aux (Fintype.card D) (Fintype.equivFin D) b x

theorem native_word_density_return (word : List (CliffordGate (W ⊕ D))) (ρ : Density (Basis W)) :
    nativeWordDensity word ρ=(namedWordDensity word ρ).reindex (wireBasisEquiv namedAncillaChart) := by
  unfold nativeWordDensity namedWordDensity
  rw [native_prepare_physical,density_reindex_encode]
  apply density_ext
  simp only [Density.encode,nativePlacedWord_matrix]

/-- The handler reads ONLY the physically named fresh D bits. -/
def freshBits (b : Basis (AncillaWires W (Fintype.card D))) : D → Bool :=
  fun d=>decide (b (namedAncillaChart (.inr d))=(1 : Qubit))

theorem freshBits_chart (b : Basis (W ⊕ D)) :
    freshBits (wireBasisEquiv namedAncillaChart b)=readBits (namedOutputChart b).1 := by
  funext d
  simp [freshBits,readBits,wireBasisEquiv,namedOutputChart,sumBasisEquiv]

/-- Full-register Z followed by discarding the W outcomes has precisely the
D-marginal Born law, even though its full quantum poststate can differ. -/
theorem fresh_diagonal_law (word : List (CliffordGate (W ⊕ D))) (ρ : Density (Basis W)) :
    (diagonalLaw (nativeWordDensity word ρ)).push (freshBits (W:=W) (D:=D))=
      computationalLaw (namedReadoutDensity word ρ) := by
  rw [native_word_density_return,diagonalLaw_reindex,law_push_comp]
  unfold computationalLaw namedReadoutDensity
  rw [diagonalLaw_marginal,diagonalLaw_reindex,law_push_comp,law_push_comp]
  congr 1
  funext b
  exact freshBits_chart b

theorem output_axis_chart (Q : CMatrix (Basis D) (Basis D)) :
    relocate (namedOutputChart (W:=W) (D:=D))
      (tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)=
      Q ⊗ₖ (1 : CMatrix (Basis W) (Basis W)) := by
  ext ⟨d,w⟩ ⟨e,v⟩
  simp [relocate,namedOutputChart,tensorOnSum,sumBasisEquiv,Matrix.kronecker_apply,mul_comm]

/-- Generic signed-eigen ferry. K acts on the ACTUAL prepared joint input.
For phase kickback the earned K is rad(P)*Zanc, not rad(P) alone. -/
theorem named_readout_eigen_of_prepared (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (Basis W)) (K : CMatrix (Basis (W ⊕ D)) (Basis (W ⊕ D)))
    (Q : CMatrix (Basis D) (Basis D)) (ell : ℂ)
    (hprep : K*(namedPreparationDensity (D:=D) ρ).matrix=ell • (namedPreparationDensity (D:=D) ρ).matrix)
    (hword : cliffordCircuitMatrix word*K=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q*cliffordCircuitMatrix word) :
    Q*(namedReadoutDensity word ρ).matrix=ell • (namedReadoutDensity word ρ).matrix := by
  have he : tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q*(namedWordDensity word ρ).matrix=
      ell • (namedWordDensity word ρ).matrix := by
    change tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q*
      (cliffordCircuitMatrix word*(namedPreparationDensity (D:=D) ρ).matrix*(cliffordCircuitMatrix word)ᴴ)=_
    calc
      _=(tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q*cliffordCircuitMatrix word)*
          (namedPreparationDensity (D:=D) ρ).matrix*(cliffordCircuitMatrix word)ᴴ := by simp only [Matrix.mul_assoc]
      _=(cliffordCircuitMatrix word*K)*(namedPreparationDensity (D:=D) ρ).matrix*(cliffordCircuitMatrix word)ᴴ := by rw [hword]
      _=cliffordCircuitMatrix word*(K*(namedPreparationDensity (D:=D) ρ).matrix)*(cliffordCircuitMatrix word)ᴴ := by simp only [Matrix.mul_assoc]
      _=_ := by rw [hprep,Matrix.mul_smul,Matrix.smul_mul]; rfl
  have hh := congrArg (relocate (namedOutputChart (W:=W) (D:=D))) he
  have hs : relocate (namedOutputChart (W:=W) (D:=D))
      (ell • (namedWordDensity word ρ).matrix)=
      ell • relocate (namedOutputChart (W:=W) (D:=D)) (namedWordDensity word ρ).matrix := rfl
  rw [relocate_mul,output_axis_chart,hs] at hh
  have ht := congrArg partialTraceRight hh
  rw [partialTrace_left_mul] at ht
  have hsmul (M : CMatrix (Basis D × Basis W) (Basis D × Basis W)) :
      partialTraceRight (ell • M)=ell • partialTraceRight M := by
    ext a b
    simp [partialTraceRight,Matrix.smul_apply,Finset.mul_sum]
  rw [hsmul] at ht
  exact ht

#print axioms native_word_density_return
#print axioms fresh_diagonal_law
#print axioms named_readout_eigen_of_prepared
end SixBirdsBH.Decoding.NativeClassicalOutput
