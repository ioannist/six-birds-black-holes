import SixBirdsBH.Decoding.NativeOutput.Prepare

/-! P61 DRAFT: compositional channel semantics of the actual paid-output code.
All statements quantify over arbitrary joint densities and literal words. -/
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.NativeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Recovery
universe u
variable {W D : Type u} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
variable {R : Type*} [Fintype R] [DecidableEq R]

theorem relocate_reference {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (U : CMatrix I I) :
    relocate (Equiv.prodCongr (Equiv.refl R) e) ((1 : CMatrix R R) ⊗ₖ U)=
      (1 : CMatrix R R) ⊗ₖ relocate e U := by
  ext ⟨r,i⟩ ⟨s,j⟩
  rfl

def namedEvolved (word : List (CliffordGate (W ⊕ D))) (ρ : Density (R × Basis W)) :
    Density (R × Basis (W ⊕ D)) :=
  ((isometryFamily (cliffordCircuitMatrix word) (cliffordCircuit_isClifford word).1).withReference R).apply
    (namedPrepare (D:=D) ρ)

theorem named_evolved_encode (word : List (CliffordGate (W ⊕ D))) (ρ : Density (R × Basis W)) :
    namedEvolved word ρ=(namedPrepare (D:=D) ρ).encode
      ((1 : CMatrix R R) ⊗ₖ cliffordCircuitMatrix word)
      (local_product_isometry 1 _ (by simp [IsEncoding]) (cliffordCircuit_isClifford word).1) :=
  isometryFamily_reference _ _ _

theorem native_gate_reference (word : List (CliffordGate (W ⊕ D))) (ρ : Density (R × Basis W)) :
    (((multiProgram (nativeProgram word)).forget.withReference R).apply
      (((ancillaPrepare (W:=W) (Fintype.card D)).withReference R).apply ρ))=
      (namedEvolved word ρ).reindex
        (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv namedAncillaChart)) := by
  rw [nativeProgram,gate_program_reference,isometryFamily_reference,native_prepare_reference,
    named_evolved_encode,density_reindex_encode]
  apply density_ext
  simp only [Density.encode,nativePlacedWord_matrix,relocate_reference]

/-- Wire-selection diagram: output D is retained, every original W is traced.
No computational-basis permutation can be hidden in the code's output chart. -/
theorem native_output_diagram :
    ((Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (namedAncillaChart (W:=W) (D:=D)))).trans
      (referenceTraceChart R (outputChart (namedOutputs (W:=W) (D:=D))))).trans
      (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (selectedAncillaEquiv (W:=W) (D:=D))))
        (wireBasisEquiv (originalWireEquiv (W:=W) (D:=D))))=
      referenceTraceChart R (namedOutputChart (W:=W) (D:=D)) := by
  apply Equiv.ext
  intro ⟨r,b⟩
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext d
      change b (namedAncillaChart.symm ((selectedAncillaEquiv.symm d).val))=b (.inr d)
      rw [selectedAncillaEquiv_symm_val,namedAncillaChart.symm_apply_apply]
  · funext w
    change b (namedAncillaChart.symm ((originalWireEquiv.symm w).val))=b (.inl w)
    rw [originalWireEquiv_symm_val,namedAncillaChart.symm_apply_apply]

theorem native_output_reference (σ : Density (R × Basis (W ⊕ D))) :
    (((outputFamily (namedOutputs (W:=W) (D:=D))).withReference R).apply
      (σ.reindex (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv namedAncillaChart)))).reindex
        (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (selectedAncillaEquiv (W:=W) (D:=D))))=
      (σ.reindex (referenceTraceChart R (namedOutputChart (W:=W) (D:=D)))).marginalRight := by
  rw [output_reference]
  rw [←density_marginal_reindex_prod _ _ (wireBasisEquiv (originalWireEquiv (W:=W) (D:=D)))]
  rw [density_reindex_trans,density_reindex_trans,←Equiv.trans_assoc,native_output_diagram]

def namedOutput (word : List (CliffordGate (W ⊕ D))) (ρ : Density (R × Basis W)) :
    Density (R × Basis D) :=
  ((traceFamily (namedOutputChart (W:=W) (D:=D))).withReference R).apply (namedEvolved word ρ)

theorem named_output_trace (word : List (CliffordGate (W ⊕ D))) (ρ : Density (R × Basis W)) :
    namedOutput word ρ=
      ((namedEvolved word ρ).reindex (referenceTraceChart R (namedOutputChart (W:=W) (D:=D)))).marginalRight :=
  traceFamily_reference _ _

/-- The generic code-family/reference identity is proved before specializing its
code parameter; this avoids reducing the bounded-code witness inside broad rw. -/
theorem quantumCodeFamily_reference {a d : ℕ} (c : QuantumCode W D a d)
    (ρ : Density (R × Basis W)) :
    ((quantumCodeFamily c).withReference R).apply ρ=
      (realizedQuantum c.1.1.val c.1.2.1.val c.1.2.2.1 ρ).reindex
        (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv c.2)) :=
  ((realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.comp_reference_apply
    (reindexFamily (wireBasisEquiv c.2)) ρ).trans
      (reindexFamily_reference (wireBasisEquiv c.2)
        (((realizedProgram c.1.1.val c.1.2.1.val c.1.2.2.1).forget.withReference R).apply ρ))

/-- The actual same-code CPTP family: append named vacuum, execute the literal
word with R untouched, retain D and trace W. It holds for every input density. -/
theorem native_code_family_return (word : List (CliffordGate (W ⊕ D))) (ρ : Density (R × Basis W)) :
    ((quantumCodeFamily (nativeOutputCode word)).withReference R).apply ρ=namedOutput word ρ := by
  have h : (realizedQuantum (Fintype.card D) (nativeProgram word) (namedOutputs (W:=W) (D:=D)) ρ).reindex
      (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (selectedAncillaEquiv (W:=W) (D:=D))))=
      namedOutput word ρ := by
    rw [realized_quantum_return,native_gate_reference,native_output_reference,named_output_trace]
  exact (quantumCodeFamily_reference (nativeOutputCode word) ρ).trans h

/-- Required QuantumCode run return, for the same literal paid code. No Bell or
success assumption appears: source-specific correctness is a later application. -/
theorem native_quantum_code_run (word : List (CliffordGate (W ⊕ D)))
    (ρ : Density (Basis D × Basis W)) :
    quantumCodeRun (nativeOutputCode word) ρ=namedOutput word ρ :=
  (quantumCodeFamily_run (nativeOutputCode word) ρ).symm.trans (native_code_family_return word ρ)

/-- Resource return for that SAME QuantumCode value, not a second semantic
proxy. Each instruction is one native gate; exactly card D ancillas are paid. -/
theorem native_code_bill (word : List (CliffordGate (W ⊕ D))) :
    (nativeOutputCode word).1.1.val=Fintype.card D ∧
    multiGateCount (nativeOutputCode word).1.2.1.val=word.length ∧
    multiGateDepth (nativeOutputCode word).1.2.1.val=word.length ∧
    multiMeasurementRounds (nativeOutputCode word).1.2.1.val=0 ∧
    multiTCount (nativeOutputCode word).1.2.1.val=0 := by
  exact ⟨rfl,nativeProgram_bill word⟩

#print axioms native_gate_reference
#print axioms native_output_diagram
#print axioms native_output_reference
#print axioms native_code_family_return
#print axioms native_quantum_code_run
#print axioms native_code_bill
end SixBirdsBH.Decoding.NativeOutput
