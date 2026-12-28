import SixBirdsBH.Decoding.NativeOutput.Run
import SixBirdsBH.Decoding.BellReturn

/-! Generic actual-source +LEFT ferry through the literal paid native code.
No Bell, decoder correctness, Hermiticity or desired output hypothesis is used.
The sole word hypothesis is its actual physical operator intertwiner, to be
proved independently from the compiled native word. -/
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.NativeLeftReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
open SixBirdsBH.Decoding.NativeOutput SixBirdsBH.Decoding.BellReturn
universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Actual append regrouping, with Ref outside the named radiation register. -/
theorem relocate_append_axis (A : CMatrix R R) (P : CMatrix (Basis W) (Basis W)) :
    relocate (referenceTraceChart R (sumBasisEquiv W D))
      (A ⊗ₖ tensorOnSum P (1 : CMatrix (Basis D) (Basis D)))=
      (A ⊗ₖ P) ⊗ₖ (1 : CMatrix (Basis D) (Basis D)) := by
  ext ⟨⟨r,w⟩,d⟩ ⟨⟨s,v⟩,e⟩
  simp [relocate,referenceTraceChart,sumBasisEquiv,tensorOnSum,Matrix.kronecker_apply]
  ring

/-- Actual output regrouping, with every original W wire in the traced factor. -/
theorem relocate_output_axis (A : CMatrix R R) (Q : CMatrix (Basis D) (Basis D)) :
    relocate (referenceTraceChart R (namedOutputChart (W:=W) (D:=D)))
      (A ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)=
      (A ⊗ₖ Q) ⊗ₖ (1 : CMatrix (Basis W) (Basis W)) := by
  ext ⟨⟨r,d⟩,w⟩ ⟨⟨s,e⟩,v⟩
  simp [relocate,referenceTraceChart,namedOutputChart,sumBasisEquiv,tensorOnSum,Matrix.kronecker_apply]
  ring

/-- The initial +1 LEFT relation survives real fresh-vacuum preparation. -/
theorem prepare_left_fixed (ρ : Density (R × Basis W))
    (A : CMatrix R R) (P : CMatrix (Basis W) (Basis W))
    (hsource : (A ⊗ₖ P)*ρ.matrix=ρ.matrix) :
    (A ⊗ₖ tensorOnSum P (1 : CMatrix (Basis D) (Basis D)))*(namedPrepare (D:=D) ρ).matrix=
      (namedPrepare (D:=D) ρ).matrix := by
  apply relocate_injective (referenceTraceChart R (sumBasisEquiv W D))
  rw [relocate_mul,relocate_append_axis]
  have hp : relocate (referenceTraceChart R (sumBasisEquiv W D)) (namedPrepare (D:=D) ρ).matrix=
      ρ.matrix ⊗ₖ (basisState (zeroWord D)).matrix :=
    congrArg Density.matrix (named_prepare_tensor (D:=D) ρ)
  rw [hp,←Matrix.mul_kronecker_mul,hsource,Matrix.one_mul]

/-- Intertwining of actual word operators transports the original signed LEFT
relation. Conjugation invariance is never substituted for its +1 eigenvalue. -/
theorem evolved_left_fixed (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (R × Basis W)) (A : CMatrix R R)
    (P : CMatrix (Basis W) (Basis W)) (Q : CMatrix (Basis D) (Basis D))
    (hsource : (A ⊗ₖ P)*ρ.matrix=ρ.matrix)
    (hword : cliffordCircuitMatrix word * tensorOnSum P (1 : CMatrix (Basis D) (Basis D))=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q * cliffordCircuitMatrix word) :
    (A ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)*(namedEvolved word ρ).matrix=
      (namedEvolved word ρ).matrix := by
  let L := (1 : CMatrix R R) ⊗ₖ cliffordCircuitMatrix word
  have hi : (A ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)*L=
      L*(A ⊗ₖ tensorOnSum P (1 : CMatrix (Basis D) (Basis D))) := by
    dsimp only [L]
    rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,hword]
  have hp := prepare_left_fixed (D:=D) ρ A P hsource
  rw [named_evolved_encode]
  change (A ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)*
      (L*(namedPrepare (D:=D) ρ).matrix*Lᴴ)=L*(namedPrepare (D:=D) ρ).matrix*Lᴴ
  calc
    _=((A ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)*L)*
        (namedPrepare (D:=D) ρ).matrix*Lᴴ := by simp only [Matrix.mul_assoc]
    _=(L*(A ⊗ₖ tensorOnSum P (1 : CMatrix (Basis D) (Basis D))))*
        (namedPrepare (D:=D) ρ).matrix*Lᴴ := by rw [hi]
    _=L*((A ⊗ₖ tensorOnSum P (1 : CMatrix (Basis D) (Basis D)))*
        (namedPrepare (D:=D) ρ).matrix)*Lᴴ := by simp only [Matrix.mul_assoc]
    _=_ := by rw [hp]

/-- Actual partial trace of W preserves the signed relation on Ref and D. -/
theorem named_trace_left_fixed (σ : Density (R × Basis (W ⊕ D)))
    (A : CMatrix R R) (Q : CMatrix (Basis D) (Basis D))
    (h : (A ⊗ₖ tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q)*σ.matrix=σ.matrix) :
    (A ⊗ₖ Q)*(σ.reindex (referenceTraceChart R (namedOutputChart (W:=W) (D:=D)))).marginalRight.matrix=
      (σ.reindex (referenceTraceChart R (namedOutputChart (W:=W) (D:=D)))).marginalRight.matrix := by
  have hh := congrArg (relocate (referenceTraceChart R (namedOutputChart (W:=W) (D:=D)))) h
  rw [relocate_mul,relocate_output_axis] at hh
  have ht := congrArg partialTraceRight hh
  rw [partialTrace_left_mul] at ht
  exact ht

/-- Source + literal word intertwiner → actual named-output LEFT return. -/
theorem named_output_left_fixed (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (R × Basis W)) (A : CMatrix R R)
    (P : CMatrix (Basis W) (Basis W)) (Q : CMatrix (Basis D) (Basis D))
    (hsource : (A ⊗ₖ P)*ρ.matrix=ρ.matrix)
    (hword : cliffordCircuitMatrix word * tensorOnSum P (1 : CMatrix (Basis D) (Basis D))=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q * cliffordCircuitMatrix word) :
    (A ⊗ₖ Q)*(namedOutput word ρ).matrix=(namedOutput word ρ).matrix := by
  rw [named_output_trace]
  exact named_trace_left_fixed _ A Q (evolved_left_fixed word ρ A P Q hsource hword)

/-- The SAME actual paid native code, for every arbitrary untouched reference. -/
theorem native_code_family_left_fixed (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (R × Basis W)) (A : CMatrix R R)
    (P : CMatrix (Basis W) (Basis W)) (Q : CMatrix (Basis D) (Basis D))
    (hsource : (A ⊗ₖ P)*ρ.matrix=ρ.matrix)
    (hword : cliffordCircuitMatrix word * tensorOnSum P (1 : CMatrix (Basis D) (Basis D))=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q * cliffordCircuitMatrix word) :
    (A ⊗ₖ Q)*(((quantumCodeFamily (nativeOutputCode word)).withReference R).apply ρ).matrix=
      (((quantumCodeFamily (nativeOutputCode word)).withReference R).apply ρ).matrix := by
  rw [native_code_family_return]
  exact named_output_left_fixed word ρ A P Q hsource hword

/-- The existing native QuantumCodeRun, with its SAME paid all-D-output code. -/
theorem native_quantum_code_left_fixed (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (Basis D × Basis W)) (A : CMatrix (Basis D) (Basis D))
    (P : CMatrix (Basis W) (Basis W)) (Q : CMatrix (Basis D) (Basis D))
    (hsource : (A ⊗ₖ P)*ρ.matrix=ρ.matrix)
    (hword : cliffordCircuitMatrix word * tensorOnSum P (1 : CMatrix (Basis D) (Basis D))=
      tensorOnSum (1 : CMatrix (Basis W) (Basis W)) Q * cliffordCircuitMatrix word) :
    (A ⊗ₖ Q)*(quantumCodeRun (nativeOutputCode word) ρ).matrix=
      (quantumCodeRun (nativeOutputCode word) ρ).matrix := by
  rw [native_quantum_code_run]
  exact named_output_left_fixed word ρ A P Q hsource hword

#print axioms prepare_left_fixed
#print axioms evolved_left_fixed
#print axioms named_trace_left_fixed
#print axioms named_output_left_fixed
#print axioms native_code_family_left_fixed
#print axioms native_quantum_code_left_fixed
end SixBirdsBH.Decoding.NativeLeftReturn
