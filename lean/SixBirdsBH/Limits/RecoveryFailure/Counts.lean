import SixBirdsBH.Limits.RecoveryFailure.Single

/-! UNCHECKED until focused receipt. Bad input labels are defined by actual
physical coordinates, not by the desired recovery-failure predicate. -/
noncomputable section
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.RecoveryFailure
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Limits.EarlyClassical
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def diaryLabels (v : BinaryLabel (ClassicalWires D F Z)) : BinaryLabel D :=
  (fun d=>v.1 (.inl d),fun d=>v.2 (.inl d))
def formationLabels (v : BinaryLabel (ClassicalWires D F Z)) : BinaryLabel F :=
  (fun f=>v.1 (.inr (.inl f)),fun f=>v.2 (.inr (.inl f)))
def blankZLabels (v : BinaryLabel (ClassicalWires D F Z)) : Z→ZMod 2 :=
  fun z=>v.2 (.inr (.inr z))
def packLabels (d : BinaryLabel D) (f : BinaryLabel F) (z : Z→ZMod 2) :
    BinaryLabel (ClassicalWires D F Z) :=
  (Sum.elim d.1 (Sum.elim f.1 (fun _=>0)),Sum.elim d.2 (Sum.elim f.2 z))

def BadQ (v : BinaryLabel (ClassicalWires D F Z)) : Prop :=
  (∀z : Z,v.1 (.inr (.inr z))=0) ∧ diaryLabels v≠0
def BadC (v : BinaryLabel (ClassicalWires D F Z)) : Prop :=
  (∀z : Z,v.1 (.inr (.inr z))=0) ∧ (diaryLabels v).1≠0

def BadInputQ (D F Z : Type*) [Fintype D] [Fintype F] [Fintype Z] :=
  {v : BinaryLabel (ClassicalWires D F Z) // BadQ v}
def BadInputC (D F Z : Type*) [Fintype D] [Fintype F] [Fintype Z] :=
  {v : BinaryLabel (ClassicalWires D F Z) // BadC v}
instance : Fintype (BadInputQ D F Z) := by
  unfold BadInputQ
  infer_instance
instance : Fintype (BadInputC D F Z) := by
  unfold BadInputC
  infer_instance

theorem badQ_nonzero (v : BinaryLabel (ClassicalWires D F Z)) (h:BadQ v) : v≠0 := by
  intro hv
  subst v
  exact h.2 rfl

theorem badC_nonzero (v : BinaryLabel (ClassicalWires D F Z)) (h:BadC v) : v≠0 := by
  intro hv
  subst v
  exact h.2 rfl

theorem pack_labels_return (v : BinaryLabel (ClassicalWires D F Z))
    (h:∀z : Z,v.1 (.inr (.inr z))=0) :
    packLabels (diaryLabels v) (formationLabels v) (blankZLabels v)=v := by
  apply Prod.ext
  · funext w
    rcases w with d | f | z
    · rfl
    · rfl
    · exact (h z).symm
  · funext w
    rcases w with d | f | z <;> rfl

def badQuantumEquiv : BadInputQ D F Z ≃
    NonzeroLabel D × (BinaryLabel F × (Z→ZMod 2)) where
  toFun v := (⟨diaryLabels v.val,v.property.2⟩,(formationLabels v.val,blankZLabels v.val))
  invFun p := ⟨packLabels p.1.val p.2.1 p.2.2,by
    refine ⟨?_,?_⟩
    · intro z; rfl
    · exact p.1.property⟩
  left_inv v := Subtype.ext (pack_labels_return v.val v.property.1)
  right_inv p := by rcases p with ⟨⟨d,hd⟩,f,z⟩; rfl

def badClassicalEquiv : BadInputC D F Z ≃
    {x : D→ZMod 2 // x≠0} × ((D→ZMod 2) × (BinaryLabel F × (Z→ZMod 2))) where
  toFun v := (⟨(diaryLabels v.val).1,v.property.2⟩,
    ((diaryLabels v.val).2,(formationLabels v.val,blankZLabels v.val)))
  invFun p := ⟨packLabels (p.1.val,p.2.1) p.2.2.1 p.2.2.2,by
    refine ⟨?_,?_⟩
    · intro z; rfl
    · exact p.1.property⟩
  left_inv v := Subtype.ext (pack_labels_return v.val v.property.1)
  right_inv p := by rcases p with ⟨⟨x,hx⟩,z,f,b⟩; rfl

theorem badQ_card_product : Fintype.card (BadInputQ D F Z)=
    (4^Fintype.card D-1)*(4^Fintype.card F*2^Fintype.card Z) := by
  rw [Fintype.card_congr badQuantumEquiv,Fintype.card_prod,Fintype.card_prod,
    nonzero_label_card,binary_label_card,Fintype.card_fun,ZMod.card]

theorem nonzero_function_card : Fintype.card {x : D→ZMod 2 // x≠0}=2^Fintype.card D-1 := by
  have h : Fintype.card {x : D→ZMod 2 // x≠0}=Fintype.card (D→ZMod 2)-1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x : D→ZMod 2=>x=0)
  rw [h,Fintype.card_fun,ZMod.card]

theorem badC_card_product : Fintype.card (BadInputC D F Z)=
    (2^Fintype.card D-1)*(2^Fintype.card D*(4^Fintype.card F*2^Fintype.card Z)) := by
  rw [Fintype.card_congr badClassicalEquiv,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    nonzero_function_card,binary_label_card,Fintype.card_fun,Fintype.card_fun,ZMod.card]

/-- Every Nat subtraction guard is paid by ACTUAL physical carrier size. -/
theorem badQ_card : Fintype.card (BadInputQ D F Z)=
    (4^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)-Fintype.card D+Fintype.card F) := by
  rw [badQ_card_product]
  congr 1
  rw [show (4 : ℕ)=2^2 by decide,←pow_mul,←pow_add]
  congr 1
  simp only [ClassicalWires,Fintype.card_sum]
  omega

theorem badC_card : Fintype.card (BadInputC D F Z)=
    (2^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)+Fintype.card F) := by
  rw [badC_card_product]
  congr 1
  rw [show (4 : ℕ)=2^2 by decide,←pow_mul,←pow_add,←pow_add]
  congr 1
  simp only [ClassicalWires,Fintype.card_sum]
  omega

theorem no_diary_bad_counts [IsEmpty D] :
    Fintype.card (BadInputQ D F Z)=0 ∧ Fintype.card (BadInputC D F Z)=0 := by
  rw [badQ_card,badC_card]
  simp

#print axioms badQ_nonzero
#print axioms badC_nonzero
#print axioms badQuantumEquiv
#print axioms badClassicalEquiv
#print axioms badQ_card
#print axioms badC_card
#print axioms no_diary_bad_counts
end SixBirdsBH.Limits.RecoveryFailure
