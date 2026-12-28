import SixBirdsBH.Certificates.PackedRank

namespace SixBirdsBH.Certificates
open SixBirdsBH.Evaporation SixBirdsQGGR

/-- Compact encoding: low b coordinates are complement X, high b are Z.
The complement's wire order is the explicit Fin b order. -/
def splitPacked (b : ℕ) : BitVector (b+b) ≃ₗ[ZMod 2] BinaryLabel (Fin b) where
  toFun v := (fun q => v (Fin.castAdd b q),fun q => v (Fin.natAdd b q))
  invFun p := Fin.addCases p.1 p.2
  left_inv v := by
    funext q
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
      simp only [Fin.addCases_left,Fin.addCases_right]
  right_inv p := by
    apply Prod.ext <;> funext q <;> simp only [Fin.addCases_left,Fin.addCases_right]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem splitPacked_x (b row : ℕ) (q : Fin b) :
    (splitPacked b (packedVector (b+b) row)).1 q = bitValue (row.testBit q.val) := rfl

@[simp] theorem splitPacked_z (b row : ℕ) (q : Fin b) :
    (splitPacked b (packedVector (b+b) row)).2 q = bitValue (row.testBit (b+q.val)) := rfl

variable {R : Type*} [Fintype R] [DecidableEq R] {b : ℕ}

theorem packedRowSpan_cut (word : List (CliffordGate (R ⊕ Fin b)))
    (slots : List (R ⊕ Fin b)) (rows : (R ⊕ Fin b) → ℕ)
    (hslots : ∀ w,w ∈ slots)
    (hrows : ∀ w,splitPacked b (packedVector (b+b) (rows w)) =
      restrictedRow (signedTableau word) w) :
    (packedRowSpan (b+b) (slots.map rows)).map (splitPacked b).toLinearMap =
      generatorRowSpan (signedTableau word) := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨row,hrow,rfl⟩
    change row ∈ slots.map rows at hrow
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hrow
    change splitPacked b (packedVector (b+b) (rows w)) ∈ generatorRowSpan (signedTableau word)
    rw [hrows]
    exact Submodule.subset_span (Set.mem_range_self w)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact ⟨packedVector (b+b) (rows w),
      packedRow_mem (List.mem_map.mpr ⟨w,hslots w,rfl⟩),hrows w⟩

/-- Actual quantum entropy from compact integer rows with explicit source
recognition. Rank is the proved recursive integer elimination output. -/
theorem stabilizerRadiation_packedRank (word : List (CliffordGate (R ⊕ Fin b)))
    (slots : List (R ⊕ Fin b)) (rows : (R ⊕ Fin b) → ℕ)
    (hslots : ∀ w,w ∈ slots)
    (hrows : ∀ w,splitPacked b (packedVector (b+b) (rows w)) =
      restrictedRow (signedTableau word) w) :
    renyiTwoBits (stabilizerRadiation word) =
      (Fintype.card R - (Fintype.card (R ⊕ Fin b) - packedRank (b+b) (slots.map rows)) : ℕ) := by
  rw [stabilizerRadiation_signedTableau_rank,← packedRowSpan_cut word slots rows hslots hrows,
    LinearEquiv.finrank_map_eq,← packedRank_eq_finrank]

/-- Narrow typed rank certificate checker. It checks complete row slots,
bounded integers, actual circuit row labels, and the claimed scalar. The
source word and its Fin complement order are part of the typed input. -/
def checkCutRank (word : List (CliffordGate (R ⊕ Fin b)))
    (slots : List (R ⊕ Fin b)) (rows : (R ⊕ Fin b) → ℕ) (claimed : ℕ) : Bool :=
  decide (slots.length=Fintype.card (R ⊕ Fin b) ∧ (∀ w,w ∈ slots.toFinset) ∧
    (∀ w,rows w<2^(b+b)) ∧
    (∀ w q,(rows w).testBit q.val=(signedTableau word w).x (.inr q) ∧
      (rows w).testBit (b+q.val)=(signedTableau word w).z (.inr q)) ∧
    claimed=Fintype.card R-(Fintype.card (R ⊕ Fin b)-packedRank (b+b) (slots.map rows)))

theorem checkCutRank_sound (word : List (CliffordGate (R ⊕ Fin b)))
    (slots : List (R ⊕ Fin b)) (rows : (R ⊕ Fin b) → ℕ) (claimed : ℕ)
    (h : checkCutRank word slots rows claimed=true) :
    renyiTwoBits (stabilizerRadiation word) = claimed := by
  unfold checkCutRank at h
  have hc := of_decide_eq_true h
  have hslots : ∀ w,w ∈ slots := by simpa only [List.mem_toFinset] using hc.2.1
  have hrows : ∀ w,splitPacked b (packedVector (b+b) (rows w))=
      restrictedRow (signedTableau word) w := by
    intro w
    apply Prod.ext <;> funext q
    · change bitValue ((rows w).testBit q.val)=bitValue ((signedTableau word w).x (.inr q))
      rw [(hc.2.2.2.1 w q).1]
    · change bitValue ((rows w).testBit (b+q.val))=bitValue ((signedTableau word w).z (.inr q))
      rw [(hc.2.2.2.1 w q).2]
  rw [hc.2.2.2.2]
  exact stabilizerRadiation_packedRank word slots rows hslots hrows

end SixBirdsBH.Certificates
