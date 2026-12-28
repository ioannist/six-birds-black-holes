import SixBirdsBH.Evaporation.ClassicalFormation

noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR

variable {P E : Type*} {n : ℕ}

abbrev Radiation (order : P ≃ Fin n) (t : ℕ) := {p : P // (order p).val < t}
abbrev Hole (order : P ≃ Fin n) (t : ℕ) := {p : P // t ≤ (order p).val}

def physicalCut (order : P ≃ Fin n) (t : ℕ) : P ≃ (Radiation order t ⊕ Hole order t) where
  toFun p := if h : (order p).val < t then .inl ⟨p,h⟩ else .inr ⟨p,by omega⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv p := by by_cases h : (order p).val < t <;> simp [h]
  right_inv p := by
    rcases p with ⟨p,hp⟩ | ⟨p,hp⟩
    · simp [hp]
    · simp [show ¬(order p).val < t by omega]

/-- Radiation versus remaining hole plus every inaccessible environment wire. -/
def scheduleCut (order : P ≃ Fin n) (t : ℕ) :
    (P ⊕ E) ≃ (Radiation order t ⊕ (Hole order t ⊕ E)) where
  toFun
    | .inl p => match physicalCut order t p with
      | .inl r => .inl r
      | .inr b => .inr (.inl b)
    | .inr e => .inr (.inr e)
  invFun
    | .inl r => .inl r.val
    | .inr (.inl b) => .inl b.val
    | .inr (.inr e) => .inr e
  left_inv p := by
    rcases p with p | e
    · by_cases h : (order p).val < t <;> simp [physicalCut,h]
    · rfl
  right_inv p := by
    rcases p with ⟨p,hp⟩ | (⟨p,hp⟩ | e)
    · simp [physicalCut,hp]
    · simp [physicalCut,show ¬(order p).val < t by omega]
    · rfl

def radiationFinEquiv (order : P ≃ Fin n) (t : ℕ) (ht : t ≤ n) :
    Radiation order t ≃ Fin t where
  toFun p := ⟨(order p.val).val,p.property⟩
  invFun i := ⟨order.symm ⟨i.val,by omega⟩,by simp⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv i := by apply Fin.ext; simp

def holeFinEquiv (order : P ≃ Fin n) (t : ℕ) : Hole order t ≃ Fin (n-t) where
  toFun p := ⟨(order p.val).val-t,by have := (order p.val).isLt; have := p.property; omega⟩
  invFun i := ⟨order.symm ⟨t+i.val,by have := i.isLt; omega⟩,by simp⟩
  left_inv p := by
    apply Subtype.ext
    apply order.injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    have := p.property
    omega
  right_inv i := by apply Fin.ext; simp

variable [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

omit [DecidableEq P] in
theorem radiation_card (order : P ≃ Fin n) (t : ℕ) (ht : t ≤ n) :
    Fintype.card (Radiation order t) = t :=
  (Fintype.card_congr (radiationFinEquiv order t ht)).trans (Fintype.card_fin t)

omit [DecidableEq P] in
theorem hole_card (order : P ≃ Fin n) (t : ℕ) :
    Fintype.card (Hole order t) = n-t :=
  (Fintype.card_congr (holeFinEquiv order t)).trans (Fintype.card_fin (n-t))

def emitted (order : P ≃ Fin n) (t : ℕ) (ht : t < n) : P := order.symm ⟨t,ht⟩

def radiationSuccessor (order : P ≃ Fin n) (t : ℕ) (ht : t < n) :
    Radiation order (t+1) ≃ (Radiation order t ⊕ Unit) where
  toFun p := if h : (order p.val).val < t then .inl ⟨p.val,h⟩ else .inr ()
  invFun
    | .inl r => ⟨r.val,by have := r.property; omega⟩
    | .inr _ => ⟨emitted order t ht,by simp [emitted]⟩
  left_inv p := by
    by_cases h : (order p.val).val < t
    · simp [h]
    · have he : emitted order t ht = p.val := by
        apply order.injective
        apply Fin.ext
        simp only [emitted,Equiv.apply_symm_apply]
        have := p.property
        omega
      simp [h,he]
  right_inv p := by
    rcases p with r | u
    · simp [r.property]
    · cases u; simp [emitted]

def complementSuccessor (order : P ≃ Fin n) (t : ℕ) (ht : t < n) :
    (Hole order t ⊕ E) ≃ ((Hole order (t+1) ⊕ E) ⊕ Unit) where
  toFun
    | .inl p => if h : (order p.val).val = t then .inr () else
        .inl (.inl ⟨p.val,by have := p.property; omega⟩)
    | .inr e => .inl (.inr e)
  invFun
    | .inl (.inl p) => .inl ⟨p.val,by have := p.property; omega⟩
    | .inl (.inr e) => .inr e
    | .inr _ => .inl ⟨emitted order t ht,by simp [emitted]⟩
  left_inv p := by
    rcases p with p | e
    · by_cases h : (order p.val).val = t
      · have he : emitted order t ht = p.val := by
          apply order.injective
          apply Fin.ext
          simpa [emitted] using h.symm
        simp [h,he]
      · simp [h]
    · rfl
  right_inv p := by
    rcases p with (p | e) | u
    · simp [show (order p.val).val ≠ t by have := p.property; omega]
    · rfl
    · cases u; simp [emitted]

def radiationSuccessorBasis (order : P ≃ Fin n) (t : ℕ) (ht : t < n) :
    Basis (Radiation order (t+1)) ≃ (Basis (Radiation order t) × Qubit) :=
  (wireBasisEquiv (radiationSuccessor order t ht)).trans
    ((sumBasisEquiv _ _).trans (Equiv.prodCongr (Equiv.refl _) unitBasisEquiv))

def complementSuccessorBasis (order : P ≃ Fin n) (t : ℕ) (ht : t < n) :
    Basis (Hole order t ⊕ E) ≃ (Basis (Hole order (t+1) ⊕ E) × Qubit) :=
  (wireBasisEquiv (complementSuccessor order t ht)).trans
    ((sumBasisEquiv _ _).trans (Equiv.prodCongr (Equiv.refl _) unitBasisEquiv))

end SixBirdsBH.Evaporation
