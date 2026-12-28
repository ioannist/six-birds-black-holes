import SixBirdsBH.Certificates.CutRank
import SixBirdsBH.Evaporation.StabilizerReturn

namespace SixBirdsBH.Certificates
open SixBirdsBH.Evaporation SixBirdsQGGR

variable {R B : Type*} {n : ℕ}

/-- Zero padding into the original physical-wire order. X and Z keep their
separate n-bit blocks; radiation coordinates are zero. -/
def padBinary (order : (R ⊕ B) ≃ Fin n) : BinaryLabel B →ₗ[ZMod 2] BinaryLabel (Fin n) where
  toFun p := (fun q => Sum.elim (fun _ => 0) p.1 (order.symm q),
    fun q => Sum.elim (fun _ => 0) p.2 (order.symm q))
  map_add' p q := by
    apply Prod.ext <;> funext i <;> cases h : order.symm i <;> simp [h]
  map_smul' c p := by
    apply Prod.ext <;> funext i <;> cases h : order.symm i <;> simp [h]

def padComplement (order : (R ⊕ B) ≃ Fin n) : BinaryLabel B →ₗ[ZMod 2] BitVector (n+n) :=
  (splitPacked n).symm.toLinearMap.comp (padBinary order)

def dropComplement (order : (R ⊕ B) ≃ Fin n) : BitVector (n+n) →ₗ[ZMod 2] BinaryLabel B where
  toFun p := (fun b => (splitPacked n p).1 (order (.inr b)),
    fun b => (splitPacked n p).2 (order (.inr b)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem drop_padComplement (order : (R ⊕ B) ≃ Fin n) :
    (dropComplement order).comp (padComplement order) = LinearMap.id := by
  ext p b
  all_goals simp [dropComplement,padComplement,padBinary]

noncomputable section
variable [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

theorem finrank_padComplement (order : (R ⊕ B) ≃ Fin n)
    (S : Submodule (ZMod 2) (BinaryLabel B)) :
    Module.finrank (ZMod 2) (S.map (padComplement order))=Module.finrank (ZMod 2) S := by
  apply le_antisymm (Submodule.finrank_map_le _ _)
  have hback : (S.map (padComplement order)).map (dropComplement order)=S := by
    rw [← Submodule.map_comp,drop_padComplement]
    simp
  have hle := Submodule.finrank_map_le (dropComplement order) (S.map (padComplement order))
  rw [hback] at hle
  exact hle

theorem paddedRowSpan (order : (R ⊕ B) ≃ Fin n) (word : List (CliffordGate (R ⊕ B)))
    (rows : Fin n → ℕ)
    (hrows : ∀ w,packedVector (n+n) (rows (order w)) =
      padComplement order (restrictedRow (signedTableau word) w)) :
    packedRowSpan (n+n) (List.ofFn rows) =
      (generatorRowSpan (signedTableau word)).map (padComplement order) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨row,hrow,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    rw [← order.apply_symm_apply i,hrows]
    exact ⟨_,Submodule.subset_span (Set.mem_range_self _),rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    change padComplement order (restrictedRow (signedTableau word) w) ∈ packedRowSpan (n+n) (List.ofFn rows)
    rw [← hrows]
    exact packedRow_mem (List.mem_ofFn.mpr ⟨order w,rfl⟩)

theorem stabilizerRadiation_paddedRank (order : (R ⊕ B) ≃ Fin n)
    (word : List (CliffordGate (R ⊕ B))) (rows : Fin n → ℕ)
    (hrows : ∀ w,packedVector (n+n) (rows (order w)) =
      padComplement order (restrictedRow (signedTableau word) w)) :
    renyiTwoBits (stabilizerRadiation word) =
      (Fintype.card R-(n-packedRank (n+n) (List.ofFn rows)) : ℕ) := by
  have hn : Fintype.card (R ⊕ B)=n := Fintype.card_congr order |>.trans (Fintype.card_fin n)
  rw [stabilizerRadiation_signedTableau_rank,packedRank_eq_finrank,
    paddedRowSpan order word rows hrows,finrank_padComplement,hn]

end

/-- Expected padded source bits, with every radiation position explicitly
zeroed. The source generator is indexed in the original physical order. -/
def paddedX (order : (R ⊕ B) ≃ Fin n) (p : Pauli (R ⊕ B)) (q : Fin n) : Bool :=
  Sum.elim (fun _ => false) (fun b => p.x (.inr b)) (order.symm q)

def paddedZ (order : (R ⊕ B) ≃ Fin n) (p : Pauli (R ⊕ B)) (q : Fin n) : Bool :=
  Sum.elim (fun _ => false) (fun b => p.z (.inr b)) (order.symm q)

variable [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

def checkPaddedCut (order : (R ⊕ B) ≃ Fin n) (word : List (CliffordGate (R ⊕ B)))
    (rows : Fin n → ℕ) (claimed : ℕ) : Bool :=
  decide ((∀ i,rows i<2^(n+n)) ∧
    (∀ i j,(rows i).testBit j.val=paddedX order (signedTableau word (order.symm i)) j ∧
      (rows i).testBit (n+j.val)=paddedZ order (signedTableau word (order.symm i)) j) ∧
    claimed=Fintype.card R-(n-packedRank (n+n) (List.ofFn rows)))

theorem checkPaddedCut_sound (order : (R ⊕ B) ≃ Fin n) (word : List (CliffordGate (R ⊕ B)))
    (rows : Fin n → ℕ) (claimed : ℕ) (h : checkPaddedCut order word rows claimed=true) :
    renyiTwoBits (stabilizerRadiation word)=claimed := by
  unfold checkPaddedCut at h
  have hc := of_decide_eq_true h
  have hrows : ∀ w,packedVector (n+n) (rows (order w)) =
      padComplement order (restrictedRow (signedTableau word) w) := by
    intro w
    apply (splitPacked n).injective
    change splitPacked n (packedVector (n+n) (rows (order w))) =
      splitPacked n ((splitPacked n).symm (padBinary order (restrictedRow (signedTableau word) w)))
    rw [LinearEquiv.apply_symm_apply]
    apply Prod.ext <;> funext q
    · rw [splitPacked_x,(hc.2.1 (order w) q).1]
      cases hq : order.symm q <;>
        simp [order.symm_apply_apply,paddedX,padBinary,restrictedRow,complementBinary,Pauli.binary,hq,bitValue]
    · rw [splitPacked_z,(hc.2.1 (order w) q).2]
      cases hq : order.symm q <;>
        simp [order.symm_apply_apply,paddedZ,padBinary,restrictedRow,complementBinary,Pauli.binary,hq,bitValue]
  rw [hc.2.2]
  exact stabilizerRadiation_paddedRank order word rows hrows

end SixBirdsBH.Certificates
