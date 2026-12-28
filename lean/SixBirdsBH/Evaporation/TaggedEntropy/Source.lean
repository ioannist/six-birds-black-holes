import SixBirdsBH.Evaporation.TaggedEntropy.Pull

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation.TaggedEntropy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn
set_option maxHeartbeats 2600000

def appendEmpty (I : Type*) : I ≃ I × Basis (Fin 0) where
  toFun a := (a,zeroWord _)
  invFun a := a.1
  left_inv _ := rfl
  right_inv a := by apply Prod.ext;rfl;exact Subsingleton.elim _ _

theorem tensor_empty_reindex {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) :
    ρ.tensor (basisState (zeroWord (Fin 0))) = ρ.reindex (appendEmpty I) := by
  apply density_ext
  ext ⟨i,r⟩ ⟨j,s⟩
  have hr : r=zeroWord (Fin 0) := Subsingleton.elim _ _
  have hs : s=zeroWord (Fin 0) := Subsingleton.elim _ _
  subst r
  subst s
  change ρ.matrix i j * (basisState (zeroWord (Fin 0))).matrix (zeroWord _) (zeroWord _) = ρ.matrix i j
  simp [basisState,Density.pure,Matrix.vecMulVec]

/-- The entropy exporter's numeric input is the actual original tagged
classical source under the same physical role chart; no source equation premise. -/
theorem classical_input_numeric5 (d f : ℕ) :
    classicalInput 5 1 1 (by decide) d f =
      (classicalScheduleInitial (Z:=OriginalZ5)
        (fun q : OriginalD5 => d.testBit q.val) (fun q : OriginalF5 => f.testBit q.val)).reindex
          (originalNumericChart5 (Fin 0)) := by
  unfold classicalInput productSource originalClassical classicalScheduleInitial
  rw [density_reindex_trans,density_reindex_trans,tensor_empty_reindex,density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro a
  apply Prod.ext
  · rfl
  · exact Subsingleton.elim _ _

/-- Original conditioned Ref is retained and distinct from the physical block. -/
theorem quantum_input_numeric5 (f : ℕ) :
    quantumInput 5 1 1 (by decide) f =
      (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5)
        (fun q : OriginalF5 => f.testBit q.val)).reindex (originalNumericChart5 OriginalD5) := by
  unfold quantumInput productSource originalQuantum quantumScheduleInitial
  rw [density_reindex_trans,density_reindex_trans,density_reindex_trans,density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro a
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

theorem tagged_classical_entropy (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool)) (d f t : ℕ) :
    (comparisonSchedule5 family w0 wL wR wT).entropy
      (classicalScheduleInitial (Z:=OriginalZ5)
        (fun q : OriginalD5 => d.testBit q.val) (fun q : OriginalF5 => f.testBit q.val)) t =
      (numericComparison family w0 wL wR wT).entropy (classicalInput 5 1 1 (by decide) d f) t := by
  rw [comparison_numeric_entropy,←classical_input_numeric5]

theorem tagged_quantum_entropy (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool)) (f t : ℕ) :
    (comparisonSchedule5 family w0 wL wR wT).entropy
      (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5)
        (fun q : OriginalF5 => f.testBit q.val)) t =
      (numericComparison family w0 wL wR wT).entropy (quantumInput 5 1 1 (by decide) f) t := by
  rw [comparison_numeric_entropy,←quantum_input_numeric5]

/-- Exact consuming endpoint for the literal packedReadout check, now on
the SAME tagged host as the recovery/decoder certificates. -/
theorem tagged_classical_packed {d f : ℕ}
    (valid : ProductionValid 5 1 1 d f false false) (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    (comparisonSchedule5 family w0 wL wR wT).entropy
      (classicalScheduleInitial (Z:=OriginalZ5)
        (fun q : OriginalD5 => d.testBit q.val) (fun q : OriginalF5 => f.testBit q.val)) t =
      packedReadout (radiationMask (Equiv.refl (Fin 5)) t)
        (numericClassical 5 1 1 (by decide)
          (fun q => d.testBit q.val) (fun q => f.testBit q.val) ++
          legalPrefix (numericComparison family w0 wL wR wT) t (le_refl 5)) := by
  rw [tagged_classical_entropy]
  exact original_classical_entropy valid _ _

theorem tagged_quantum_packed {f : ℕ}
    (valid : ProductionValid 5 1 1 0 f true false) (family : ComparisonFamily)
    (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    (comparisonSchedule5 family w0 wL wR wT).entropy
      (quantumScheduleInitial (D:=OriginalD5) (Z:=OriginalZ5)
        (fun q : OriginalF5 => f.testBit q.val)) t =
      packedReadout (radiationMask (Equiv.refl (Fin 5)) t)
        (numericQuantum 5 1 1 (by decide) (fun q => f.testBit q.val) ++
          legalPrefix (numericComparison family w0 wL wR wT) t (by decide : 5≤6)) := by
  rw [tagged_quantum_entropy]
  exact original_quantum_entropy valid _ _

#print axioms tensor_empty_reindex
#print axioms classical_input_numeric5
#print axioms quantum_input_numeric5
#print axioms tagged_classical_entropy
#print axioms tagged_quantum_entropy
#print axioms tagged_classical_packed
#print axioms tagged_quantum_packed
end SixBirdsBH.Evaporation.TaggedEntropy
