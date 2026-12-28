import SixBirdsBH.Decoding.LiteralChart.Selected
import SixBirdsBH.Decoding.MultiAncilla.Lift

noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralChart
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.MultiAncilla
variable {n : ℕ}

/-- Numeric compressed physical coordinates, followed by the one paid fresh. -/
def localNumericChart (a : ℕ) : (Fin a ⊕ Unit) ≃ Fin (a+1) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) unitFinOne).trans finSumFinEquiv

theorem localNumericChart_roles (a : ℕ) :
    (∀i : Fin a,(localNumericChart a (.inl i)).val=i.val) ∧
    (localNumericChart a (.inr ())).val=a := by
  exact ⟨fun _=>rfl,rfl⟩

def selectedNumericChart (A : Finset (Fin n)) : (Selected A ⊕ Unit) ≃ Fin (A.card+1) :=
  (Equiv.sumCongr (selectedOrder A).symm (Equiv.refl Unit)).trans (localNumericChart A.card)

theorem selectedNumericChart_roles (A : Finset (Fin n)) :
    (∀i : Fin A.card,selectedNumericChart A (.inl (selectedOrder A i))=
      localNumericChart A.card (.inl i)) ∧
    selectedNumericChart A (.inr ())=localNumericChart A.card (.inr ()) := by
  refine ⟨?_,rfl⟩
  intro i
  simp [selectedNumericChart]

def numericRuntimeEmbedding (A : Finset (Fin n)) (e : ℕ) :
    Fin (A.card+1) ↪ Fin (n+e+1) :=
  ((selectedNumericChart A).symm.toEmbedding.trans (runtimeEmbedding (E:=Fin e) A)).trans
    (runtimeNumericChart n e).toEmbedding

theorem numericRuntimeEmbedding_roles (A : Finset (Fin n)) (e : ℕ) :
    (∀i : Fin A.card,(numericRuntimeEmbedding A e (localNumericChart A.card (.inl i))).val=
      (selectedOrder A i).val.val) ∧
    (numericRuntimeEmbedding A e (localNumericChart A.card (.inr ()))).val=n+e := by
  refine ⟨?_,?_⟩
  · intro i
    rw [←(selectedNumericChart_roles A).1 i]
    simp only [numericRuntimeEmbedding,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply]
    rfl
  · change (numericRuntimeEmbedding A e (selectedNumericChart A (.inr ()))).val=n+e
    simp only [numericRuntimeEmbedding,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
      Equiv.symm_apply_apply]
    rfl

def numericRuntimeWord (A : Finset (Fin n)) (e : ℕ)
    (word : List (CliffordGate (Fin (A.card+1)))) :=
  word.map (CliffordGate.map (numericRuntimeEmbedding A e))

theorem numericRuntimeWord_length (A : Finset (Fin n)) (e : ℕ)
    (word : List (CliffordGate (Fin (A.card+1)))) :
    (numericRuntimeWord A e word).length=word.length := by
  simp [numericRuntimeWord]

/-- Literal whole word, not an equality on a particular source state. -/
theorem selected_numeric_runtime_literal (A : Finset (Fin n)) (e : ℕ)
    (word : List (CliffordGate (Selected A ⊕ Unit))) :
    numericRuntimeWord A e (word.map (CliffordGate.map (selectedNumericChart A).toEmbedding))=
      (runtimeWord (E:=Fin e) A word).map (CliffordGate.map (runtimeNumericChart n e).toEmbedding) := by
  rw [numericRuntimeWord,List.map_map,runtimeWord_literal,List.map_map]
  congr 1
  funext g
  cases g with
  | single g q => simp [CliffordGate.map,numericRuntimeEmbedding]
  | cx q r h => simp [CliffordGate.map,numericRuntimeEmbedding]

theorem numeric_runtime_via_selected (A : Finset (Fin n)) (e : ℕ)
    (word : List (CliffordGate (Fin (A.card+1)))) :
    numericRuntimeWord A e word=
      (runtimeWord (E:=Fin e) A
        (word.map (CliffordGate.map (selectedNumericChart A).symm.toEmbedding))).map
          (CliffordGate.map (runtimeNumericChart n e).toEmbedding) := by
  have hh : (CliffordGate.map (selectedNumericChart A).toEmbedding ∘
      CliffordGate.map (selectedNumericChart A).symm.toEmbedding)=id := by
    funext g
    cases g with
    | single g q => simp [Function.comp_def,CliffordGate.map]
    | cx q r h => simp [Function.comp_def,CliffordGate.map]
  rw [←selected_numeric_runtime_literal,List.map_map,hh,List.map_id]

/-- Every complex input column and all original environments are transported. -/
theorem numeric_runtime_matrix (A : Finset (Fin n)) (e : ℕ)
    (word : List (CliffordGate (Fin (A.card+1)))) :
    cliffordCircuitMatrix (numericRuntimeWord A e word)=
      relocate (wireBasisEquiv (runtimeNumericChart n e))
        (relocate (wireBasisEquiv (runtimeChart (E:=Fin e) A).symm)
          (tensorOnSum
            (relocate (wireBasisEquiv (selectedNumericChart A).symm)
              (cliffordCircuitMatrix word))
            (1 : CMatrix (Basis (Unselected A ⊕ Fin e)) _))) := by
  rw [numeric_runtime_via_selected,cliffordWord_map_equiv,runtimeWord_matrix,
    cliffordWord_map_equiv]

/-- Exact signed-row cost is unchanged under the ascending wire chart. -/
theorem compressed_controlCost (A : Finset (Fin n)) (p : Pauli (Selected A)) :
    controlCost (compressedPauli A p) (List.finRange A.card)=
      controlCost p (ascendingSelected A) := by
  have h := congrArg List.length (compressed_orderedCP_literal A p)
  simpa only [List.length_map,orderedCP_length] using h

section OneControl
variable {W : Type} [Fintype W] [DecidableEq W]
/-- The Fin1 control used by P253 RETURN is the SAME literal Unit-control word. -/
theorem oneLift_literal (word : List (CliffordGate (W ⊕ Unit))) :
    liftPairWord (0 : Fin 1) word=
      word.map (CliffordGate.map (Equiv.sumCongr (Equiv.refl W) unitFinOne).toEmbedding) := by
  rw [liftPairWord,List.map_map]
  congr 1
  funext g
  cases g with
  | single g q => cases q <;> rfl
  | cx q r h => cases q <;> cases r <;> rfl

theorem oneLift_matrix (word : List (CliffordGate (W ⊕ Unit))) :
    cliffordCircuitMatrix (liftPairWord (0 : Fin 1) word)=
      relocate (wireBasisEquiv (Equiv.sumCongr (Equiv.refl W) unitFinOne))
        (cliffordCircuitMatrix word) := by
  rw [oneLift_literal,cliffordWord_map_equiv]
end OneControl

variable {E : Type} [Fintype E] [DecidableEq E]
/-- ALL correlated matrices, including every density and offdiagonal block. -/
theorem runtime_conjugation (A : Finset (Fin n))
    (word : List (CliffordGate (Selected A ⊕ Unit)))
    (M : CMatrix (Basis ((Fin n ⊕ E) ⊕ Unit)) _) :
    cliffordCircuitMatrix (runtimeWord (E:=E) A word)*M*
        (cliffordCircuitMatrix (runtimeWord (E:=E) A word))ᴴ=
      relocate (wireBasisEquiv (runtimeChart (E:=E) A).symm)
        ((tensorOnSum (cliffordCircuitMatrix word)
            (1 : CMatrix (Basis (Unselected A ⊕ E)) _))*
          (relocate (wireBasisEquiv (runtimeChart (E:=E) A).symm).symm M)*
          (tensorOnSum (cliffordCircuitMatrix word)
            (1 : CMatrix (Basis (Unselected A ⊕ E)) _))ᴴ) := by
  rw [relocate_mul,relocate_mul,relocate_adjoint,relocate_inverse,
    ←runtimeWord_matrix]

#print axioms localNumericChart_roles
#print axioms selectedNumericChart_roles
#print axioms numericRuntimeEmbedding_roles
#print axioms numericRuntimeWord_length
#print axioms selected_numeric_runtime_literal
#print axioms numeric_runtime_via_selected
#print axioms numeric_runtime_matrix
#print axioms compressed_controlCost
#print axioms oneLift_literal
#print axioms oneLift_matrix
#print axioms runtime_conjugation
end SixBirdsBH.Decoding.LiteralChart
