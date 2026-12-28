import SixBirdsBH.Decoding.PartialCut.SignedFrame

/-! UNCHECKED until an actual focused receipt. Success-free input-kernel
criteria and their actual signed-cleaning applicability. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Recovery.InputKernel
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def recoveryKernel (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) :=
  inputComplement word A ⊓ labelPairing.orthogonal (blankLabels (D:=D) (F:=F) (Z:=Z))

def NoBadQ (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : Prop :=
  ∀v∈recoveryKernel word A,∀d : D,v.1 (.inl d)=0 ∧ v.2 (.inl d)=0

def NoBadC (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : Prop :=
  ∀v∈recoveryKernel word A,∀d : D,v.1 (.inl d)=0

theorem noBadQ_implies_noBadC (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (h:NoBadQ word A) : NoBadC word A :=
  fun v hv d=>(h v hv d).1

/-- Cleanability is EARNED from the actual kernel coordinates. The input
contains no semantic success, signed-frame or decoder witness. -/
theorem noBadQ_axis_cleanable (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (h:NoBadQ word A) (b : Bool) (d : D) :
    diaryAxis (F:=F) (Z:=Z) b d∈inputAccess word A ⊔ blankLabels := by
  apply (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess word A) (inputComplement word A) blankLabels (input_access_orthogonal word A)
    (diaryAxis b d)).mpr
  intro v hv
  cases b
  · exact (pairing_x_right v (.inl d)).trans (h v hv d).2
  · exact (pairing_z_right v (.inl d)).trans (h v hv d).1

theorem noBadC_axis_cleanable (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (h:NoBadC word A) (d : D) :
    diaryAxis (F:=F) (Z:=Z) true d∈inputAccess word A ⊔ blankLabels := by
  apply (cleanable_iff_annihilates_complement labelPairing pairing_nondegenerate pairing_refl
    (inputAccess word A) (inputComplement word A) blankLabels (input_access_orthogonal word A)
    (diaryAxis true d)).mpr
  intro v hv
  exact (pairing_z_right v (.inl d)).trans (h v hv d)

theorem noBadQ_signed_witness (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (h:NoBadQ word A) (b : Bool) (d : D) :
    ∃s∈(blankLabels (D:=D) (F:=F) (Z:=Z)),
      (pauliAfter word ((labelPauli (diaryAxis b d)).multiply (blankPauli s))).binary∈supportedOn A :=
  signed_cleaning_witness word A _ (noBadQ_axis_cleanable word A h b d)

theorem noBadC_signed_witness (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) (h:NoBadC word A) (d : D) :
    ∃s∈(blankLabels (D:=D) (F:=F) (Z:=Z)),
      (pauliAfter word ((labelPauli (diaryAxis true d)).multiply (blankPauli s))).binary∈supportedOn A :=
  signed_cleaning_witness word A _ (noBadC_axis_cleanable word A h d)

/-- All physical wires are an inhabited boundary, for any actual word. -/
theorem noBadQ_full (word : List (CliffordGate (ClassicalWires D F Z))) : NoBadQ word Finset.univ := by
  intro v hv d
  have hh : wordBinary word v∈zeroOn (Finset.univ : Finset (ClassicalWires D F Z)) := hv.1
  have hzero : wordBinary word v=0 := by
    apply Prod.ext
    · funext w; exact (hh w (Finset.mem_univ w)).1
    · funext w; exact (hh w (Finset.mem_univ w)).2
  have hv0 : v=0 := (wordBinary word).injective (by simpa only [map_zero] using hzero)
  simp [hv0]

theorem noBadQ_empty_diary [IsEmpty D] (word : List (CliffordGate (ClassicalWires D F Z)))
    (A : Finset (ClassicalWires D F Z)) : NoBadQ word A := by
  intro v hv d
  exact (IsEmpty.false d).elim

/-- Zero observed wires fail even the classical criterion when a diary bit
exists, irrespective of the actual physical word. -/
theorem not_noBadC_empty (word : List (CliffordGate (ClassicalWires D F Z))) (d : D) :
    ¬NoBadC word ∅ := by
  intro h
  have hk : xLabel (.inl d)∈recoveryKernel (F:=F) (Z:=Z) word ∅ := by
    refine ⟨?_,?_⟩
    · change wordBinary word (xLabel (.inl d))∈zeroOn (∅ : Finset (ClassicalWires D F Z))
      intro w hw
      simp at hw
    · simpa only [diaryAxis,if_false] using diaryAxis_blank_orthogonal (F:=F) (Z:=Z) false d
  have hh := h (xLabel (.inl d)) hk d
  norm_num [xLabel,Pi.single_apply] at hh

#print axioms noBadQ_implies_noBadC
#print axioms noBadQ_axis_cleanable
#print axioms noBadC_axis_cleanable
#print axioms noBadQ_signed_witness
#print axioms noBadC_signed_witness
#print axioms noBadQ_full
#print axioms noBadQ_empty_diary
#print axioms not_noBadC_empty
end SixBirdsBH.Recovery.InputKernel
