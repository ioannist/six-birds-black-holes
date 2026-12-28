import SixBirdsBH.Limits.EarlyClassical.Cut

/-! UNCHECKED until focused receipt. Exact physical-channel support incidence,
not a target-row premise. One-qubit local pair probability returns zero. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Evaporation.UniformNormalizerChannels
variable {W : Type*} [Fintype W] [DecidableEq W]

def eventMass {T : Type*} [Fintype T] (μ : FiniteLaw T) (P : T→Prop) : ℝ := by
  classical
  exact ∑x,if P x then μ.mass x else 0

theorem eventMass_push {T B : Type*} [Fintype T] [Fintype B] [DecidableEq B]
    (μ : FiniteLaw T) (f : T→B) (P : B→Prop) :
    eventMass (μ.push f) P=eventMass μ (fun x=>P (f x)) := by
  classical
  unfold eventMass FiniteLaw.push
  calc
    _=(∑ y : B,∑ x : T,if f x=y then (if P y then μ.mass x else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h:P y <;> simp [h]
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp

theorem eventMass_constant {T : Type*} [Fintype T] (μ : FiniteLaw T) (P : T→Prop)
    (w : ℝ) (h:∀x,μ.mass x=w) : eventMass μ P=(Fintype.card {x : T // P x} : ℝ)*w := by
  classical
  unfold eventMass
  simp_rw [h]
  rw [Fintype.card_subtype]
  simp [Finset.sum_ite]

def firstPairSupportEquiv (A : Finset W) :
    {p : CommutingPair W // p.val.1∈supportedOn A} ≃
      Σ p : {p : BinaryLabel W // p≠0 ∧ p∈supportedOn A},
        {q : BinaryLabel W // q≠0 ∧ q≠p.val ∧ labelPairing p.val q=0} where
  toFun p := ⟨⟨p.val.val.1,p.val.property.1,p.property⟩,
    ⟨p.val.val.2,p.val.property.2.1,Ne.symm p.val.property.2.2.1,p.val.property.2.2.2⟩⟩
  invFun p := ⟨⟨(p.1.val,p.2.val),p.1.property.1,p.2.property.1,
    Ne.symm p.2.property.2.1,p.2.property.2.2⟩,p.1.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem first_pair_supported_card (A : Finset W) :
    Fintype.card {p : CommutingPair W // p.val.1∈supportedOn A}=
      (4^A.card-1)*(4^Fintype.card W/2-2) := by
  classical
  rw [Fintype.card_congr (firstPairSupportEquiv A),Fintype.card_sigma]
  have hc (p : {p : BinaryLabel W // p≠0 ∧ p∈supportedOn A}) :
      Fintype.card {q : BinaryLabel W // q≠0 ∧ q≠p.val ∧ labelPairing p.val q=0}=
        Fintype.card (BinaryLabel W)/2-2 := commuting_partner_card p.val p.property.1
  simp_rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [nonzero_supported_card,binary_label_card]
  simp only [Nat.cast_id]

/-- Probability BOTH actual conjugated rows are radiation-supported. Local
empty pair carriers are counted, not endowed with a nonexistent uniform law. -/
theorem actual_pair_support_probability (c d : W) (hcd:c≠d)
    (p : CommutingPair W) (A : Finset W) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>
      labelImage C p.val.1∈supportedOn A ∧ labelImage C p.val.2∈supportedOn A)=
      (((4^A.card-1)*(4^A.card/2-2) : ℕ) : ℝ)/
        (((4^Fintype.card W-1)*(4^Fintype.card W/2-2) : ℕ) : ℝ) := by
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C=>
      labelImage C p.val.1∈supportedOn A ∧ labelImage C p.val.2∈supportedOn A)=
      eventMass (pairLaw p) (fun q=>q.val.1∈supportedOn A ∧ q.val.2∈supportedOn A) :=
    (eventMass_push uniformChannelLaw (fun C=>pairAction C p)
      (fun q : CommutingPair W=>q.val.1∈supportedOn A ∧ q.val.2∈supportedOn A)).symm
  rw [he,eventMass_constant _ _ _ (pairLaw_mass c d hcd p)]
  have hN : (Fintype.card {q : CommutingPair W // q.val.1∈supportedOn A ∧ q.val.2∈supportedOn A} : ℝ)=
      (((4^A.card-1)*(4^A.card/2-2) : ℕ) : ℝ) := by
    exact_mod_cast commuting_pair_supported_card A
  rw [commuting_pair_card]
  convert congrArg (fun x : ℝ=>x*
    ((((4^Fintype.card W-1)*(4^Fintype.card W/2-2) : ℕ) : ℝ))⁻¹) hN using 1 <;> congr!

theorem actual_single_support_probability (c d : W) (hcd:c≠d)
    (p : CommutingPair W) (A : Finset W) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>labelImage C p.val.1∈supportedOn A)=
      ((4^A.card-1 : ℕ) : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ) := by
  letI : Nonempty (CommutingPair W) := ⟨p⟩
  have hpos := Fintype.card_pos (α:=CommutingPair W)
  rw [commuting_pair_card] at hpos
  have h1 : 4^Fintype.card W-1≠0 := by intro h; rw [h,zero_mul] at hpos; omega
  have h2 : 4^Fintype.card W/2-2≠0 := by intro h; rw [h,mul_zero] at hpos; omega
  have hr1 : ((4^Fintype.card W-1 : ℕ) : ℝ)≠0 := by exact_mod_cast h1
  have hr2 : ((4^Fintype.card W/2-2 : ℕ) : ℝ)≠0 := by exact_mod_cast h2
  have he : eventMass (uniformChannelLaw (W:=W)) (fun C=>labelImage C p.val.1∈supportedOn A)=
      eventMass (pairLaw p) (fun q=>q.val.1∈supportedOn A) :=
    (eventMass_push uniformChannelLaw (fun C=>pairAction C p)
      (fun q : CommutingPair W=>q.val.1∈supportedOn A)).symm
  rw [he,eventMass_constant _ _ _ (pairLaw_mass c d hcd p),
    first_pair_supported_card,commuting_pair_card]
  push_cast
  field_simp

#print axioms eventMass_push
#print axioms first_pair_supported_card
#print axioms actual_pair_support_probability
#print axioms actual_single_support_probability
end SixBirdsBH.Limits.EarlyClassical
