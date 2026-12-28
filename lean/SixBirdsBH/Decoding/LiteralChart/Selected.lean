import SixBirdsBH.Decoding.LiteralNative.Ordered
import Mathlib.Data.Finset.Sort

/-! P254 copy/adaptation of held uncompiled P253 draft. Actual receipt pending. -/
noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.ControlledPauli
variable {n : ℕ}

def selectedOrder (A : Finset (Fin n)) : Fin A.card ≃ Selected A :=
  (A.orderIsoOfFin rfl).toEquiv

def ascendingSelected (A : Finset (Fin n)) : List (Selected A) :=
  (List.finRange A.card).map (selectedOrder A)

theorem ascendingSelected_nodup (A : Finset (Fin n)) : (ascendingSelected A).Nodup :=
  (List.nodup_finRange A.card).map (selectedOrder A).injective

theorem ascendingSelected_complete (A : Finset (Fin n)) :
    (ascendingSelected A).toFinset=Finset.univ := by
  ext a
  simp only [List.mem_toFinset,ascendingSelected,List.mem_map,Finset.mem_univ,iff_true]
  exact ⟨(selectedOrder A).symm a,by simp,by simp⟩

theorem ascendingSelected_physical_order (A : Finset (Fin n)) :
    (ascendingSelected A).map Subtype.val=A.sort := by
  simpa only [ascendingSelected,List.map_map,selectedOrder,Function.comp_def,
    Finset.coe_orderIsoOfFin_apply] using Finset.listMap_orderEmbOfFin_finRange A rfl

def compressedPauli (A : Finset (Fin n)) (p : Pauli (Selected A)) :=
  p.relabel (selectedOrder A).symm

theorem compressedPauli_bits (A : Finset (Fin n)) (p : Pauli (Selected A)) :
    (compressedPauli A p).phaseIndex=p.phaseIndex ∧
    (∀i,(compressedPauli A p).x i=p.x (selectedOrder A i)) ∧
    (∀i,(compressedPauli A p).z i=p.z (selectedOrder A i)) := by
  exact ⟨rfl,fun _=>rfl,fun _=>rfl⟩

theorem compressedPauli_matrix (A : Finset (Fin n)) (p : Pauli (Selected A)) :
    (compressedPauli A p).matrix=relocate (wireBasisEquiv (selectedOrder A).symm) p.matrix :=
  Pauli.relabel_matrix _ _

section Rename
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
theorem localControlWord_map (e : W ≃ V) (p : Pauli W) (q : W) :
    (localControlWord p q).map (CliffordGate.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding)=
      localControlWord (p.relabel e) (e q) := by
  simp only [localControlWord,Pauli.relabel,Function.comp_apply,Equiv.symm_apply_apply,List.map_map]
  congr 1
  funext g
  cases g with
  | single g b => cases b <;> rfl
  | cx b c h => cases b <;> cases c <;> rfl

theorem phaseControlWord_map (e : W ≃ V) (r : Fin 4) :
    (phaseControlWord (W:=W) r).map (CliffordGate.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding)=
      phaseControlWord (W:=V) r := by
  unfold phaseControlWord
  split_ifs <;> simp [CliffordGate.map,controlWire]

theorem orderedCP_map (e : W ≃ V) (p : Pauli W) (qs : List W) :
    (orderedCP p qs).map (CliffordGate.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding)=
      orderedCP (p.relabel e) (qs.map e) := by
  simp only [orderedCP,controlledWordOn,List.map_append,phaseControlWord_map,
    List.map_flatMap,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro q _
  exact localControlWord_map e p q

theorem orderedKickback_map (e : W ≃ V) (p : Pauli W) (qs : List W) :
    (orderedKickback p qs).map (CliffordGate.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding)=
      orderedKickback (p.relabel e) (qs.map e) := by
  simp [orderedKickback,List.map_append,orderedCP_map,CliffordGate.map,controlWire]

theorem orderedSwap_map (e : W ≃ V) (p q : Pauli W) (qs : List W) :
    (orderedSwap p q qs).map (CliffordGate.map (Equiv.sumCongr e (Equiv.refl Unit)).toEmbedding)=
      orderedSwap (p.relabel e) (q.relabel e) (qs.map e) := by
  simp [orderedSwap,List.map_append,orderedCP_map,CliffordGate.map,controlWire]
end Rename

theorem compressedPauli_uncompress (A : Finset (Fin n)) (p : Pauli (Selected A)) :
    (compressedPauli A p).relabel (selectedOrder A)=p := by
  apply Pauli.ext_labels
  · rfl
  · intro q; simp [compressedPauli,Pauli.relabel]
  · intro q; simp [compressedPauli,Pauli.relabel]

theorem compressed_orderedCP_literal (A : Finset (Fin n)) (p : Pauli (Selected A)) :
    (orderedCP (compressedPauli A p) (List.finRange A.card)).map
      (CliffordGate.map (Equiv.sumCongr (selectedOrder A) (Equiv.refl Unit)).toEmbedding)=
      orderedCP p (ascendingSelected A) := by
  rw [orderedCP_map,compressedPauli_uncompress]
  rfl

theorem compressed_orderedKickback_literal (A : Finset (Fin n)) (p : Pauli (Selected A)) :
    (orderedKickback (compressedPauli A p) (List.finRange A.card)).map
      (CliffordGate.map (Equiv.sumCongr (selectedOrder A) (Equiv.refl Unit)).toEmbedding)=
      orderedKickback p (ascendingSelected A) := by
  rw [orderedKickback_map,compressedPauli_uncompress]
  rfl

theorem compressed_orderedSwap_literal (A : Finset (Fin n)) (p q : Pauli (Selected A)) :
    (orderedSwap (compressedPauli A p) (compressedPauli A q) (List.finRange A.card)).map
      (CliffordGate.map (Equiv.sumCongr (selectedOrder A) (Equiv.refl Unit)).toEmbedding)=
      orderedSwap p q (ascendingSelected A) := by
  rw [orderedSwap_map,compressedPauli_uncompress,compressedPauli_uncompress]
  rfl

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Physical first, untouched ORIGINAL environment next, paid fresh LAST. -/
def runtimeChart (A : Finset (Fin n)) :
    ((Fin n ⊕ E) ⊕ Unit) ≃ ((Selected A ⊕ Unit) ⊕ (Unselected A ⊕ E)) where
  toFun
    | .inl (.inl q) => if h:q∈A then .inl (.inl ⟨q,h⟩) else .inr (.inl ⟨q,h⟩)
    | .inl (.inr e) => .inr (.inr e)
    | .inr u => .inl (.inr u)
  invFun
    | .inl (.inl q) => .inl (.inl q.val)
    | .inl (.inr u) => .inr u
    | .inr (.inl q) => .inl (.inl q.val)
    | .inr (.inr e) => .inl (.inr e)
  left_inv x := by
    rcases x with (q|e)|u
    · by_cases h:q∈A <;> simp [h]
    · rfl
    · rfl
  right_inv x := by
    rcases x with (q|u)|(q|e)
    · simp [q.property]
    · rfl
    · simp [q.property]
    · rfl

def runtimeEmbedding (A : Finset (Fin n)) :
    (Selected A ⊕ Unit) ↪ ((Fin n ⊕ E) ⊕ Unit) where
  toFun
    | .inl q => .inl (.inl q.val)
    | .inr u => .inr u
  inj' := by
    intro a b h
    rcases a with a|a <;> rcases b with b|b <;> simp_all

def runtimeWord (A : Finset (Fin n)) (word : List (CliffordGate (Selected A ⊕ Unit))) :=
  (word.map (CliffordGate.map
    (Function.Embedding.inl : (Selected A ⊕ Unit) ↪ ((Selected A ⊕ Unit) ⊕ (Unselected A ⊕ E))))).map
      (CliffordGate.map (runtimeChart (E:=E) A).symm.toEmbedding)

theorem runtimeWord_literal (A : Finset (Fin n)) (word : List (CliffordGate (Selected A ⊕ Unit))) :
    runtimeWord (E:=E) A word=word.map (CliffordGate.map (runtimeEmbedding (E:=E) A)) := by
  rw [runtimeWord,List.map_map]
  congr 1
  funext g
  cases g with
  | single g q => cases q <;> rfl
  | cx q r h => cases q <;> cases r <;> rfl

theorem runtimeWord_length (A : Finset (Fin n)) (word : List (CliffordGate (Selected A ⊕ Unit))) :
    (runtimeWord (E:=E) A word).length=word.length := by simp [runtimeWord]

/-- WHOLE-operator identity, before any source specialization. -/
theorem runtimeWord_matrix (A : Finset (Fin n)) (word : List (CliffordGate (Selected A ⊕ Unit))) :
    cliffordCircuitMatrix (runtimeWord (E:=E) A word)=
      relocate (wireBasisEquiv (runtimeChart (E:=E) A).symm)
        (tensorOnSum (cliffordCircuitMatrix word)
          (1 : CMatrix (Basis (Unselected A ⊕ E)) _)) := by
  rw [runtimeWord,cliffordWord_map_equiv,cliffordWord_map_inl]

/-- This chart identifies the untouched environment without source symmetry. -/
theorem runtimeChart_roles (A : Finset (Fin n)) :
    (∀q : Selected A,runtimeChart (E:=E) A (.inl (.inl q.val))=.inl (.inl q)) ∧
    (∀e : E,runtimeChart A (.inl (.inr e))=.inr (.inr e)) ∧
    (∀u : Unit,runtimeChart (E:=E) A (.inr u)=.inl (.inr u)) := by
  refine ⟨?_,fun _=>rfl,fun _=>rfl⟩
  intro q
  simp [runtimeChart,q.property]

def unitFinOne : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv x := by fin_cases x; rfl

def runtimeNumericChart (n e : ℕ) : ((Fin n ⊕ Fin e) ⊕ Unit) ≃ Fin (n+e+1) :=
  (Equiv.sumCongr finSumFinEquiv unitFinOne).trans finSumFinEquiv

theorem runtimeNumericChart_roles (e : ℕ) :
    (∀q : Fin n,(runtimeNumericChart n e (.inl (.inl q))).val=q.val) ∧
    (∀r : Fin e,(runtimeNumericChart n e (.inl (.inr r))).val=n+r.val) ∧
    (runtimeNumericChart n e (.inr ())).val=n+e := by
  exact ⟨fun _=>rfl,fun _=>rfl,rfl⟩

#print axioms orderedCP_map
#print axioms compressed_orderedCP_literal
#print axioms compressed_orderedKickback_literal
#print axioms compressed_orderedSwap_literal
#print axioms ascendingSelected_nodup
#print axioms ascendingSelected_complete
#print axioms ascendingSelected_physical_order
#print axioms compressedPauli_bits
#print axioms compressedPauli_matrix
#print axioms runtimeWord_literal
#print axioms runtimeWord_length
#print axioms runtimeWord_matrix
#print axioms runtimeChart_roles
#print axioms runtimeNumericChart_roles
end SixBirdsBH.Decoding.LiteralChart
