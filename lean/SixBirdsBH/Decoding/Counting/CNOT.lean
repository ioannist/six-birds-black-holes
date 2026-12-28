import SixBirdsBH.Decoding.Counting.Reference
import SixBirdsBH.Decoding.TerminalZ

/-! Literal native CNOT on the SAME fixed reached carrier. The selected parity
member has a complete one-instruction QuantumCode witness; the entire original
basis catalog returns the ORIGINAL diary through p-inverse encoding. Source
compiler equality is claimed only for this specified member, not for all24.
The full original Ref/Bell-source square is proved below. This source remains
a draft until its focused check is terminal0; no completion is inferred from staging. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Counting.CNOT
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Counting.Core
open SixBirdsBH.Decoding.Counting.NativeZero SixBirdsBH.Decoding.Counting.Source
open SixBirdsBH.Decoding.Counting.NativeCount SixBirdsBH.Decoding.Counting.Reference

local instance nativeHistoryFintype {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (MultiInstruction W)) : Fintype (MultiHistory w) := programHistoryFintype _

def gate : PlacedGate Bool := .cx ⟨(true,false),by decide⟩

def gateImage (b : Basis Bool) : Basis Bool := fun q =>
  if q then b true else if b true=0 then b false else if b false=0 then 1 else 0

theorem actual_gate_matrix (a b : Basis Bool) :
    gate.matrix a b=if a=gateImage b then 1 else 0 := by
  change (CliffordGate.cx true false (by decide)).matrix a b=_
  rw [cxGate_matrix_apply]
  have he : (fun w : {w : Bool // w≠true ∧ w≠false} => a w.val)=
      (fun w => b w.val) := by
    funext w
    cases hw : w.val
    · exact (w.property.2 hw).elim
    · exact (w.property.1 hw).elim
  rw [if_pos he,mul_one]
  unfold cxMatrix
  have hc : (a true=b true ∧ a false=(if b true=0 then b false else if b false=0 then 1 else 0)) ↔
      a=gateImage b := by
    constructor
    · intro h; funext q; cases q; exact h.2; exact h.1
    · intro h; exact ⟨congrFun h true,congrFun h false⟩
  simp only [hc]

theorem gate_on_same_catalog (x : Fin 4) : gateImage (catalogWord x)=catalogWord (parityLabel x) := by
  funext q
  cases q <;> fin_cases x <;> rfl

theorem actual_gate_is_declared_encoder (b : Basis Bool) : gateImage b=encoder parityLabel b := by
  obtain ⟨x,rfl⟩ := actual_catalog_bijective.surjective b
  rw [gate_on_same_catalog]
  change catalogChart (parityLabel x)=catalogChart (parityLabel.symm (catalogChart.symm (catalogChart x)))
  simp [parityLabel]

theorem actual_gate_basis_return (b : Basis Bool) :
    (isometryFamily gate.matrix gate.isometry).apply (basisState b)=basisState (gateImage b) := by
  rw [isometryFamily_apply]
  apply density_ext
  ext a c
  have he : ((basisState b).encode gate.matrix gate.isometry).matrix a c=
      gate.matrix a b*star (gate.matrix c b) := by
    simp [Density.encode,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite,ite_mul]
  rw [he]
  simp [actual_gate_matrix,basisState,Density.pure,Matrix.vecMulVec]

theorem actual_gate_program {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (PlacedGate W)) (ρ : Density (Basis W)) :
    (multiProgram (gateInstructions w)).forget.apply ρ=
      (isometryFamily (placedWordMatrix w) (placedWord_isometry w)).apply ρ := by
  letI := gateHistoryUnique w
  apply density_ext
  simp only [KrausFamily.apply,krausMap,Instrument.forget,multiProgram,program,
    gate_program_word,isometryFamily,Fintype.sum_prod_type,Fintype.sum_unique]

theorem actual_realized_program {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (MultiInstruction W)) (out : Finset W) (ρ : Density (Basis W)) :
    (realizedProgram 0 w out).forget.apply ρ=
      (outputFamily out).apply ((multiProgram w).forget.apply ρ) := by
  rw [realizedProgram,Instrument.comp_forget,Instrument.comp_forget,
    actual_ofChannel_forget,actual_ofChannel_forget,zero_ancilla_prepare]

/-- Every field belongs to the existing QuantumCode, including literal output
wire selection/chart and the complete-program finite depth certificate. -/
def code : QuantumCode Bool Unit 0 1 :=
  ⟨⟨⟨0,by decide⟩,⟨gateInstructions [gate],(mem_multiBoundedWords _ _).mpr (by rfl)⟩,
    {false},fun _ => ()⟩,singletonWireEquiv false⟩

theorem actual_reference_gate_basis (r : Basis Unit) (b : Basis Bool) :
    ((isometryFamily gate.matrix gate.isometry).withReference (Basis Unit)).apply
      (basisState (r,b))=basisState (r,gateImage b) := by
  rw [isometryFamily_reference]
  apply density_ext
  ext ⟨s,a⟩ ⟨t,c⟩
  have h : ((basisState (r,b)).encode ((1 : CMatrix (Basis Unit) _) ⊗ₖ gate.matrix)
      (local_product_isometry 1 gate.matrix (by simp [IsEncoding]) gate.isometry)).matrix
        (s,a) (t,c)=
      ((1 : CMatrix (Basis Unit) _) ⊗ₖ gate.matrix) (s,a) (r,b)*
      star (((1 : CMatrix (Basis Unit) _) ⊗ₖ gate.matrix) (t,c) (r,b)) := by
    simp [Density.encode,basisState,Density.pure,Matrix.vecMulVec,
      Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite,ite_mul]
  rw [h]
  by_cases hs : s=r <;> by_cases ht : t=r <;>
    by_cases ha : a=gateImage b <;> by_cases hc : c=gateImage b <;>
    simp [Matrix.kronecker_apply,Matrix.one_apply,actual_gate_matrix,
      basisState,Density.pure,Matrix.vecMulVec,Prod.mk.injEq,hs,ht,ha,hc]

theorem actual_one_cnot_basis_output (x : Fin 4) :
    quantumCodeRun code (basisState (zeroWord Unit,catalogWord x))=
      basisState (zeroWord Unit,flagWord (fun _ : Unit => parity x)) := by
  change (realizedQuantum 0 (gateInstructions [gate]) {false}
    (basisState (zeroWord Unit,catalogWord x))).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv false)))=_
  rw [realized_quantum_zero_ancilla,gate_program_reference]
  have he : placedWordMatrix [gate]=gate.matrix := by simp [placedWordMatrix]
  simp only [he]
  rw [actual_reference_gate_basis,output_reference,basisState_reindex,
    product_basis_marginal,basisState_reindex]
  apply congrArg basisState
  refine Prod.ext rfl ?_
  funext u
  change gateImage (catalogWord x) false=if parity x then (1 : Qubit) else 0
  fin_cases x <;> rfl

/-- A successful actual code on the very source family used by zero failure. -/
theorem original_parity_source_positive (z : Fin 4) :
    quantumCodeRun code ((basisState (zeroWord Unit)).tensor (encodedRadiation parityLabel z))=
      basisState (zeroWord Unit,flagWord (fun _ : Unit => bit0 z)) := by
  rw [actual_encoded_source_return,basisState_tensor,actual_one_cnot_basis_output]
  have he : parity (parityLabel.symm z)=bit0 z := by
    rw [←congrFun parity_label_target (parityLabel.symm z)]
    exact actual_original_diary_target parityLabel z
  rw [he]

/-- All complex matrix entries, not only catalog probabilities. -/
theorem actual_encoder_operator : (reindexFamily (encoder parityLabel)).op ()=gate.matrix := by
  ext a b
  change (if (encoder parityLabel b,())=(a,()) then (1 : ℂ) else 0)=_
  simp only [Prod.mk.injEq,and_true]
  rw [actual_gate_matrix,actual_gate_is_declared_encoder]
  simp only [eq_comm]

theorem actual_encoder_reference (ρ : Density (Basis Unit × Basis Bool)) :
    ((reindexFamily (encoder parityLabel)).withReference (Basis Unit)).apply ρ=
      ((isometryFamily (placedWordMatrix [gate]) (placedWord_isometry [gate])).withReference
        (Basis Unit)).apply ρ := by
  apply density_ext
  simp only [KrausFamily.apply,krausMap,KrausFamily.withReference,isometryFamily,Fintype.sum_unique]
  rw [actual_encoder_operator]
  simp only [placedWordMatrix,Matrix.one_mul]

/-- Undo the actual source encoder on the entire Ref/physical density before
selecting an output. Unknown formation and all reference coherences survive. -/
theorem actual_inverse_reference (ρ : Density (Basis Unit × Basis Bool)) :
    ((multiProgram (gateInstructions [gate])).forget.withReference (Basis Unit)).apply
      (((reindexFamily (encoder parityLabel)).withReference (Basis Unit)).apply ρ)=ρ := by
  rw [actual_encoder_reference]
  have h := gate_inverse_full_reference [gate] ρ
  have hw : placedInverseWord [gate]=[gate] := rfl
  rw [hw] at h
  exact h

theorem same_native_code_reference_undo (ρ : Density (Basis Unit × Basis Bool)) :
    quantumCodeRun code (((reindexFamily (encoder parityLabel)).withReference (Basis Unit)).apply ρ)=
      quantumCodeRun (wireCode false) ρ := by
  change (realizedQuantum 0 (gateInstructions [gate]) {false}
      (((reindexFamily (encoder parityLabel)).withReference (Basis Unit)).apply ρ)).reindex
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv false)))=
      (realizedQuantum 0 [] {false} ρ).reindex
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv false)))
  rw [realized_quantum_zero_ancilla,realized_quantum_empty,zero_ancilla_reference,
    actual_inverse_reference]

/-- The positive coherent existence witness is the SAME code for every
original unknown formation label, on the SAME declared parity source family. -/
theorem original_parity_coherent_positive (f : Unit → Bool) :
    QuantumExactSuccess (sourceReference parityLabel f) code := by
  change quantumCodeRun code (sourceReference parityLabel f)=bellDensity (Basis Unit)
  rw [source_reference_encoder_return,same_native_code_reference_undo]
  exact bare_native_zero_wire_exact f

theorem exact_native_resources :
    multiGateCount (gateInstructions [gate])=1 ∧
    multiGateDepth (gateInstructions [gate])=1 ∧
    multiMeasurementRounds (gateInstructions [gate])=0 ∧
    multiTCount (gateInstructions [gate])=0 ∧
    multiDepth (gateInstructions [gate])=1 := by
  simp [gateInstructions,multiGateCount,multiGateDepth,multiMeasurementRounds,multiTCount,
    multiDepth,MultiInstruction.gateCount,MultiInstruction.isGate,MultiInstruction.tCount,
    gate,singletonLayer,PlacedGate.tCost]

#print axioms actual_gate_matrix
#print axioms gate_on_same_catalog
#print axioms actual_gate_is_declared_encoder
#print axioms actual_gate_basis_return
#print axioms actual_one_cnot_basis_output
#print axioms original_parity_source_positive
#print axioms actual_encoder_operator
#print axioms actual_inverse_reference
#print axioms same_native_code_reference_undo
#print axioms original_parity_coherent_positive
#print axioms exact_native_resources
end SixBirdsBH.Decoding.Counting.CNOT
