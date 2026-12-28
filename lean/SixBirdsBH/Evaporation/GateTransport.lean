import SixBirdsBH.Evaporation.CliffordGateSemantics

noncomputable section
open scoped Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

def CliffordGate.map (f : W ↪ V) : CliffordGate W → CliffordGate V
  | .single g q => .single g (f q)
  | .cx c t h => .cx (f c) (f t) (fun he => h (f.injective he))

theorem CliffordGate.map_equiv_matrix (e : W ≃ V) (g : CliffordGate W) :
    (g.map e.toEmbedding).matrix = relocate (wireBasisEquiv e) g.matrix := by
  ext a b
  cases g with
  | single g q =>
    have h : ((fun w : {w : V // w ≠ e q} => a w.val) =
        (fun w => b w.val)) ↔
        ((fun w : {w : W // w ≠ q} => a (e w.val)) = (fun w => b (e w.val))) := by
      constructor
      · intro he; funext w
        exact congrFun he ⟨e w.val,fun h => w.property (e.injective h)⟩
      · intro he; funext w
        have hw : e.symm w.val ≠ q := fun h =>
          w.property ((e.apply_symm_apply w.val).symm.trans (congrArg e h))
        simpa using congrFun he ⟨e.symm w.val,hw⟩
    simp only [CliffordGate.map, singleGate_matrix_apply, relocate,
      Matrix.submatrix_apply, wireBasisEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
    simpa only [Equiv.coe_toEmbedding,h]
  | cx c t hct =>
    have h : ((fun w : {w : V // w ≠ e c ∧ w ≠ e t} => a w.val) =
        (fun w => b w.val)) ↔
        ((fun w : {w : W // w ≠ c ∧ w ≠ t} => a (e w.val)) = (fun w => b (e w.val))) := by
      constructor
      · intro he; funext w
        exact congrFun he ⟨e w.val,⟨fun h => w.property.1 (e.injective h),
          fun h => w.property.2 (e.injective h)⟩⟩
      · intro he; funext w
        have hc : e.symm w.val ≠ c := fun h =>
          w.property.1 ((e.apply_symm_apply w.val).symm.trans (congrArg e h))
        have ht : e.symm w.val ≠ t := fun h =>
          w.property.2 ((e.apply_symm_apply w.val).symm.trans (congrArg e h))
        simpa using congrFun he ⟨e.symm w.val,hc,ht⟩
    simp only [CliffordGate.map, cxGate_matrix_apply, relocate,
      Matrix.submatrix_apply, wireBasisEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
    simpa only [Equiv.coe_toEmbedding,h]

theorem CliffordGate.map_inr_matrix (g : CliffordGate W) :
    (g.map (Function.Embedding.inr : W ↪ V ⊕ W)).matrix =
      tensorOnSum (1 : CMatrix (Basis V) _) g.matrix := by
  apply relocate_injective (sumBasisEquiv V W)
  rw [show relocate (sumBasisEquiv V W) (tensorOnSum 1 g.matrix) = 1 ⊗ₖ g.matrix from
    relocate_inverse _ _]
  ext ⟨a,c⟩ ⟨b,d⟩
  cases g with
  | single g q =>
    have h : ((fun w : {w : V ⊕ W // w ≠ .inr q} => Sum.elim a c w.val) =
        (fun w => Sum.elim b d w.val)) ↔
        a=b ∧ ((fun w : {w : W // w ≠ q} => c w.val) = (fun w => d w.val)) := by
      constructor
      · intro he
        refine ⟨funext (fun v => congrFun he ⟨.inl v,by simp⟩),?_⟩
        funext w
        exact congrFun he ⟨.inr w.val,by simpa using w.property⟩
      · rintro ⟨hl,hr⟩
        funext w
        rcases w with ⟨v | w,hw⟩
        · exact congrFun hl v
        · exact congrFun hr ⟨w,by simpa using hw⟩
    simp only [CliffordGate.map, relocate, Matrix.submatrix_apply, sumBasisEquiv,
      Equiv.coe_fn_symm_mk, singleGate_matrix_apply, Matrix.kronecker_apply,
      Function.Embedding.inr_apply, Sum.elim_inr, Matrix.one_apply]
    simp only [h]
    by_cases hl : a=b <;> by_cases hr :
      (fun w : {w : W // w ≠ q} => c w.val) = (fun w => d w.val) <;> simp [hl,hr]
  | cx c0 t0 hct =>
    have h : ((fun w : {w : V ⊕ W // w ≠ .inr c0 ∧ w ≠ .inr t0} => Sum.elim a c w.val) =
        (fun w => Sum.elim b d w.val)) ↔
        a=b ∧ ((fun w : {w : W // w ≠ c0 ∧ w ≠ t0} => c w.val) = (fun w => d w.val)) := by
      constructor
      · intro he
        refine ⟨funext (fun v => congrFun he ⟨.inl v,by simp⟩),?_⟩
        funext w
        exact congrFun he ⟨.inr w.val,by simpa using w.property⟩
      · rintro ⟨hl,hr⟩
        funext w
        rcases w with ⟨v | w,hw⟩
        · exact congrFun hl v
        · exact congrFun hr ⟨w,by simpa using hw⟩
    simp only [CliffordGate.map, relocate, Matrix.submatrix_apply, sumBasisEquiv,
      Equiv.coe_fn_symm_mk, cxGate_matrix_apply, Matrix.kronecker_apply,
      Function.Embedding.inr_apply, Sum.elim_inr, Matrix.one_apply]
    simp only [h]
    by_cases hl : a=b <;> by_cases hr :
      (fun w : {w : W // w ≠ c0 ∧ w ≠ t0} => c w.val) = (fun w => d w.val) <;> simp [hl,hr]

theorem tensorOnSum_mul (A B : CMatrix (Basis W) (Basis W))
    (C D : CMatrix (Basis V) (Basis V)) :
    tensorOnSum (A*B) (C*D) = tensorOnSum A C * tensorOnSum B D := by
  unfold tensorOnSum
  rw [Matrix.mul_kronecker_mul,relocate_mul]

theorem cliffordWord_map_equiv (e : W ≃ V) (word : List (CliffordGate W)) :
    cliffordCircuitMatrix (word.map (CliffordGate.map e.toEmbedding)) =
      relocate (wireBasisEquiv e) (cliffordCircuitMatrix word) := by
  induction word with
  | nil => exact (relocate_one _).symm
  | cons g gs ih =>
    simp only [List.map_cons,cliffordCircuitMatrix,ih,CliffordGate.map_equiv_matrix,relocate_mul]

theorem cliffordWord_map_inr (word : List (CliffordGate W)) :
    cliffordCircuitMatrix (word.map (CliffordGate.map (Function.Embedding.inr : W ↪ V ⊕ W))) =
      tensorOnSum (1 : CMatrix (Basis V) _) (cliffordCircuitMatrix word) := by
  induction word with
  | nil => simp [cliffordCircuitMatrix,tensorOnSum,Matrix.one_kronecker_one,relocate_one]
  | cons g gs ih =>
    simp only [List.map_cons,cliffordCircuitMatrix,ih,CliffordGate.map_inr_matrix]
    rw [← tensorOnSum_mul,Matrix.one_mul]

theorem cliffordWord_map_inl (word : List (CliffordGate W)) :
    cliffordCircuitMatrix (word.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ V))) =
      tensorOnSum (cliffordCircuitMatrix word) (1 : CMatrix (Basis V) _) := by
  have hw : word.map (CliffordGate.map (Function.Embedding.inl : W ↪ W ⊕ V)) =
      (word.map (CliffordGate.map (Function.Embedding.inr : W ↪ V ⊕ W))).map
        (CliffordGate.map (Equiv.sumComm V W).toEmbedding) := by
    rw [List.map_map]
    congr 1
    funext g
    cases g <;> rfl
  rw [hw,cliffordWord_map_equiv,cliffordWord_map_inr]
  ext a b
  simp [relocate,wireBasisEquiv,tensorOnSum,sumBasisEquiv,mul_comm]

end SixBirdsBH.Evaporation
