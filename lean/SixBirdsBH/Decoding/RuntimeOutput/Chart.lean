import SixBirdsBH.Decoding.RuntimeInput.Numeric
import SixBirdsBH.Decoding.LiteralNative.Output

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.RuntimeOutput
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Decoding.NativeOutput
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart
open SixBirdsBH.Decoding.RuntimeInput
variable {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

def localFirst (A : Finset P) : ((P ⊕ E) ⊕ Unit) ≃
    ((Selected A ⊕ Unit) ⊕ (Unselected A ⊕ E)) where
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

def fullAccessChart (A : Finset P) : Basis ((P ⊕ E) ⊕ Unit) ≃
    ((Basis E × Basis (Selected A ⊕ Fin 1)) × Basis (Unselected A)) where
  toFun x := ((fun e=>x (.inl (.inr e)),
    Sum.elim (fun a=>x (.inl (.inl a.val))) (fun _=>x (.inr ()))),
    fun b=>x (.inl (.inl b.val)))
  invFun x := Sum.elim (Sum.elim
    (fun p=>if h:p∈A then x.1.2 (.inl ⟨p,h⟩) else x.2 ⟨p,h⟩)
    x.1.1) (fun _=>x.1.2 (.inr 0))
  left_inv x := by
    funext w
    rcases w with (p|e)|u
    · by_cases h:p∈A <;> simp [h]
    · rfl
    · cases u;rfl
  right_inv x := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext w;cases w with
        | inl a => simp [a.property]
        | inr d => have hd:d=0:=Subsingleton.elim _ _;subst d;rfl
    · funext b;simp [b.property]

def cycleChart (I J K : Type) : (I × (J × K)) ≃ ((K × I) × J) where
  toFun x := ((x.2.2,x.1),x.2.1)
  invFun x := (x.1.2,(x.2,x.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

theorem fullAccess_diagram (A : Finset P) : fullAccessChart (E:=E) A=
    ((((wireBasisEquiv (localFirst (E:=E) A)).trans
      (sumBasisEquiv (Selected A ⊕ Unit) (Unselected A ⊕ E))).trans
      (Equiv.prodCongr (wireBasisEquiv (Equiv.sumCongr (Equiv.refl (Selected A)) unitFinOne))
        (sumBasisEquiv (Unselected A) E))).trans (cycleChart _ _ _)) := by
  apply Equiv.ext
  intro x
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext w;cases w <;> rfl
  · rfl

theorem full_word_localFirst (A : Finset P) (word : List (CliffordGate (Selected A ⊕ Unit))) :
    cliffordCircuitMatrix (fullSelectedWord (E:=E) A word)=
      relocate (wireBasisEquiv (localFirst (E:=E) A).symm)
        (tensorOnSum (cliffordCircuitMatrix word)
          (1 : CMatrix (Basis (Unselected A ⊕ E)) _)) := by
  have h : fullSelectedWord (E:=E) A word=
      (word.map (CliffordGate.map (Function.Embedding.inl :
        (Selected A ⊕ Unit) ↪ ((Selected A ⊕ Unit) ⊕ (Unselected A ⊕ E))))).map
      (CliffordGate.map (localFirst (E:=E) A).symm.toEmbedding) := by
    rw [fullSelectedWord,List.map_map]
    congr 1
    funext g
    cases g with
    | single g q => cases q <;> rfl
    | cx q r h => cases q <;> cases r <;> rfl
  rw [h,cliffordWord_map_equiv,cliffordWord_map_inl]

section Tensor
variable {I J K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
theorem relocate_tensor (e : I ≃ K) (f : J ≃ L) (M : CMatrix I I) (N : CMatrix J J) :
    relocate (Equiv.prodCongr e f) (M ⊗ₖ N)=relocate e M ⊗ₖ relocate f N := by
  ext ⟨a,b⟩ ⟨c,d⟩;rfl

theorem relocate_identity (e : I ≃ J) : relocate e (1 : CMatrix I I)=1 := by
  ext i j
  simp [relocate,Matrix.one_apply]

theorem cycle_operator (M : CMatrix I I) :
    relocate (cycleChart I J K) (M ⊗ₖ ((1 : CMatrix J J) ⊗ₖ (1 : CMatrix K K)))=
      ((1 : CMatrix K K) ⊗ₖ M) ⊗ₖ (1 : CMatrix J J) := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩
  simp only [relocate,Matrix.submatrix_apply,cycleChart,Equiv.coe_fn_symm_mk,
    Matrix.kronecker_apply]
  ring
end Tensor

/-- Actual whole operator and untouched E/physical complement, not a selected state. -/
theorem fullAccess_operator (A : Finset P)
    (word : List (CliffordGate (Selected A ⊕ Unit))) :
    relocate (fullAccessChart (E:=E) A) (cliffordCircuitMatrix (fullSelectedWord (E:=E) A word))=
      ((1 : CMatrix (Basis E) _) ⊗ₖ
        cliffordCircuitMatrix (SixBirdsBH.Decoding.MultiAncilla.liftPairWord (0 : Fin 1) word)) ⊗ₖ
        (1 : CMatrix (Basis (Unselected A)) _) := by
  rw [fullAccess_diagram,full_word_localFirst]
  rw [←relocate_trans,←relocate_trans,←relocate_trans]
  rw [show relocate (wireBasisEquiv (localFirst (E:=E) A))
      (relocate (wireBasisEquiv (localFirst (E:=E) A).symm)
        (tensorOnSum (cliffordCircuitMatrix word) (1 : CMatrix (Basis (Unselected A ⊕ E)) _)))=
      tensorOnSum (cliffordCircuitMatrix word) (1 : CMatrix (Basis (Unselected A ⊕ E)) _) from
        relocate_inverse _ _]
  rw [show relocate (sumBasisEquiv (Selected A ⊕ Unit) (Unselected A ⊕ E))
      (tensorOnSum (cliffordCircuitMatrix word) (1 : CMatrix (Basis (Unselected A ⊕ E)) _))=
      cliffordCircuitMatrix word ⊗ₖ (1 : CMatrix (Basis (Unselected A ⊕ E)) _) from relocate_inverse _ _]
  rw [relocate_tensor,relocate_identity,←Matrix.one_kronecker_one,cycle_operator,←oneLift_matrix]

#print axioms fullAccess_diagram
#print axioms full_word_localFirst
#print axioms relocate_tensor
#print axioms cycle_operator
#print axioms fullAccess_operator
end SixBirdsBH.Decoding.RuntimeOutput
