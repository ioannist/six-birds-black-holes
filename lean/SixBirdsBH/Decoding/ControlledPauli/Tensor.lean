import SixBirdsBH.Decoding.ControlledPauli.Word

/-! Universal coordinate bridge for the literal controlled local word. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.ControlledPauli
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
variable {W : Type*} [Fintype W] [DecidableEq W]

def controlChart : Basis (ControlWires W) ≃ Qubit × Basis W where
  toFun a := (a controlWire,fun w=>a (radiationWire w))
  invFun a := Sum.elim a.2 (fun _=>a.1)
  left_inv a := by funext w; rcases w with w|u; rfl; cases u; rfl
  right_inv a := by rcases a with ⟨a,b⟩; rfl

def tensorSingle (q : W) (M : CMatrix Qubit Qubit) : CMatrix (Basis W) (Basis W) :=
  FiniteTensor.matrix (fun w=>if w=q then M else 1)

theorem tensorSingle_apply (q : W) (M : CMatrix Qubit Qubit) (a b : Basis W) :
    tensorSingle q M a b = M (a q) (b q)*
      if (fun w : {w : W // w≠q}=>a w.val)=(fun w=>b w.val) then 1 else 0 := by
  classical
  by_cases h : (fun w : {w : W // w≠q}=>a w.val)=(fun w=>b w.val)
  · simp only [h,↓reduceIte,mul_one,tensorSingle,FiniteTensor.matrix_apply]
    rw [Finset.prod_eq_single q]
    · simp
    · intro w _ hw
      have hab := congrFun h ⟨w,hw⟩
      change a w=b w at hab
      simp [hw,hab,Matrix.one_apply]
    · simp
  · obtain ⟨w,hw⟩ : ∃ w : {w : W // w≠q}, a w.val≠b w.val := by
      by_contra! hn
      exact h (funext hn)
    simp only [h,↓reduceIte,mul_zero,tensorSingle,FiniteTensor.matrix_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ w.val)
    simp [w.property,Matrix.one_apply,hw]

theorem local_word_mapped_pair (p : Pauli W) (q : W) :
    localControlWord p q =
      ((smallControlWord (p.x q) (p.z q)).map
        (CliffordGate.map (Function.Embedding.inl : Bool ↪
          Bool ⊕ {w : ControlWires W // w≠controlWire ∧ w≠radiationWire q}))).map
        (CliffordGate.map (pairSplit controlWire (radiationWire q) (by simp [controlWire,radiationWire])).toEmbedding) := by
  unfold localControlWord
  rw [List.map_map]
  congr 1
  funext g
  cases g <;> rfl

theorem localControlWord_entry (p : Pauli W) (q : W)
    (a b : Basis (ControlWires W)) :
    cliffordCircuitMatrix (localControlWord p q) a b =
      controlledMatrix (qubitPauli (p.x q) (p.z q))
        (a controlWire,a (radiationWire q)) (b controlWire,b (radiationWire q)) *
      if (fun w : {w : ControlWires W // w≠controlWire ∧ w≠radiationWire q}=>a w.val)=
        (fun w=>b w.val) then 1 else 0 := by
  rw [local_word_mapped_pair,cliffordWord_map_equiv,cliffordWord_map_inl]
  have hsmall := congrFun (congrFun (smallControlWord_matrix (p.x q) (p.z q))
    (a controlWire,a (radiationWire q))) (b controlWire,b (radiationWire q))
  have hh := congrArg (fun z : ℂ => z *
    if (fun w : {w : ControlWires W // w≠controlWire ∧ w≠radiationWire q}=>a w.val)=
      (fun w=>b w.val) then 1 else 0) hsmall
  simpa [relocate,wireBasisEquiv,tensorOnSum,sumBasisEquiv,pairSplit,
    twoBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply,apply_ite] using hh

theorem basis_eq_iff_target_rest (q : W) (u v : Basis W) :
    u=v ↔ u q=v q ∧
      (fun w : {w : W // w≠q}=>u w.val)=(fun w=>v w.val) := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨hq,hr⟩; funext w
    by_cases hw : w=q
    · simpa [hw] using hq
    · exact congrFun hr ⟨w,hw⟩

theorem localControlWord_matrix (p : Pauli W) (q : W) :
    relocate controlChart (cliffordCircuitMatrix (localControlWord p q))=
      controlledMatrix (tensorSingle q (qubitPauli (p.x q) (p.z q))) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  have he : ((fun w : {w : ControlWires W // w≠controlWire ∧ w≠radiationWire q}=>
      (controlChart.symm (a,u)) w.val)=(fun w=>(controlChart.symm (b,v)) w.val)) ↔
      ((fun w : {w : W // w≠q}=>u w.val)=(fun w=>v w.val)) := by
    constructor
    · intro h; funext w
      exact congrFun h ⟨.inl w.val,by simp [radiationWire,controlWire,w.property]⟩
    · intro h; funext w
      rcases w with ⟨w|w,hw⟩
      · exact congrFun h ⟨w,by simpa [radiationWire] using hw.2⟩
      · cases w; exact (hw.1 rfl).elim
  change cliffordCircuitMatrix (localControlWord p q) (controlChart.symm (a,u))
    (controlChart.symm (b,v)) = _
  rw [localControlWord_entry]
  simp only [he]
  change controlledMatrix (qubitPauli (p.x q) (p.z q)) (a,u q) (b,v q) *
    (if (fun w : {w : W // w≠q}=>u w.val)=(fun w=>v w.val) then 1 else 0) =
      controlledMatrix (tensorSingle q (qubitPauli (p.x q) (p.z q))) (a,u) (b,v)
  simp only [controlledMatrix,tensorSingle_apply]
  fin_cases a <;> fin_cases b <;>
    by_cases hq : u q=v q <;>
    by_cases hr : (fun w : {w : W // w≠q}=>u w.val)=(fun w=>v w.val) <;>
    simp [Matrix.one_apply,basis_eq_iff_target_rest q u v,hq,hr]

#print axioms tensorSingle_apply
#print axioms localControlWord_matrix
end SixBirdsBH.Decoding.ControlledPauli
