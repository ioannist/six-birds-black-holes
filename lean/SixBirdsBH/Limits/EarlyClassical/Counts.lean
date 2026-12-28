import SixBirdsBH.Limits.EarlyClassical.Action

/-! UNCHECKED until focused receipt: finite binary incidence counts. No local
probability law is formed on the possibly EMPTY commuting-pair carrier. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem binary_scalar_zero_or_one (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a <;> simp

theorem nonzero_label_mate (p : BinaryLabel W) (hp:p≠0) :
    ∃ v : BinaryLabel W,labelPairing p v=1 := by
  by_contra h
  apply hp
  apply pairing_nondegenerate.1 p
  intro v
  exact (binary_scalar_zero_or_one (labelPairing p v)).resolve_right (fun hv=>h ⟨v,hv⟩)

/-- Toggle by an actual pairing mate exchanges the kernel and its complement;
this earns the half-space count rather than assuming a vector dimension. -/
def kernelComplementEquiv (p v : BinaryLabel W) (hv:labelPairing p v=1) :
    {q : BinaryLabel W // labelPairing p q=0} ≃
      {q : BinaryLabel W // labelPairing p q≠0} where
  toFun q := ⟨q.val+v,by
    rw [map_add,q.property,hv,zero_add]
    exact one_ne_zero⟩
  invFun q := ⟨q.val+v,by
    rw [map_add,hv]
    rw [(binary_scalar_zero_or_one (labelPairing p q.val)).resolve_left q.property]
    decide⟩
  left_inv q := by
    apply Subtype.ext
    change q.val+v+v=q.val
    have hvv : v+v=0 := by
      apply Prod.ext
      · funext w; exact CharTwo.add_self_eq_zero (v.1 w)
      · funext w; exact CharTwo.add_self_eq_zero (v.2 w)
    rw [add_assoc,hvv,add_zero]
  right_inv q := by
    apply Subtype.ext
    change q.val+v+v=q.val
    have hvv : v+v=0 := by
      apply Prod.ext
      · funext w; exact CharTwo.add_self_eq_zero (v.1 w)
      · funext w; exact CharTwo.add_self_eq_zero (v.2 w)
    rw [add_assoc,hvv,add_zero]

theorem binary_label_card : Fintype.card (BinaryLabel W)=4^Fintype.card W := by
  simp only [BinaryLabel,Fintype.card_prod,Fintype.card_fun,ZMod.card]
  rw [←Nat.mul_pow]

theorem pairing_kernel_card (p : BinaryLabel W) (hp:p≠0) :
    Fintype.card {q : BinaryLabel W // labelPairing p q=0}=
      Fintype.card (BinaryLabel W)/2 := by
  obtain ⟨v,hv⟩ := nonzero_label_mate p hp
  have h := Fintype.card_congr (kernelComplementEquiv p v hv)
  rw [Fintype.card_subtype_compl] at h
  have hle := Fintype.card_subtype_le (fun q : BinaryLabel W=>labelPairing p q=0)
  omega

theorem commuting_partner_card (p : BinaryLabel W) (hp:p≠0) :
    Fintype.card {q : BinaryLabel W // q≠0 ∧ q≠p ∧ labelPairing p q=0}=
      Fintype.card (BinaryLabel W)/2-2 := by
  classical
  let K := Finset.univ.filter (fun q : BinaryLabel W=>labelPairing p q=0)
  have hzero : (0 : BinaryLabel W)∈K := by simp [K]
  have hself : p∈K := by simp [K]
  have he : (Finset.univ.filter (fun q : BinaryLabel W=>q≠0 ∧ q≠p ∧ labelPairing p q=0))=
      (K.erase 0).erase p := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    simp only [K,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [Fintype.card_subtype,he,Finset.card_erase_of_mem (by simp [hp,hself]),
    Finset.card_erase_of_mem hzero]
  have hk : K.card=Fintype.card {q : BinaryLabel W // labelPairing p q=0} :=
    (Fintype.card_subtype _).symm
  rw [hk,pairing_kernel_card p hp]
  omega

def commutingPairSigmaEquiv : CommutingPair W ≃
    Σ p : {p : BinaryLabel W // p≠0},
      {q : BinaryLabel W // q≠0 ∧ q≠p.val ∧ labelPairing p.val q=0} where
  toFun p := ⟨⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2.1,
    Ne.symm p.property.2.2.1,p.property.2.2.2⟩⟩
  invFun p := ⟨(p.1.val,p.2.val),p.1.property,p.2.property.1,
    Ne.symm p.2.property.2.1,p.2.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ordered binary-independent commuting pairs. This formula remains valid
when W is empty and when card W=1: in BOTH cases the result is zero. -/
theorem commuting_pair_card : Fintype.card (CommutingPair W)=
    (4^Fintype.card W-1)*(4^Fintype.card W/2-2) := by
  classical
  rw [Fintype.card_congr commutingPairSigmaEquiv,Fintype.card_sigma]
  have hc (p : {p : BinaryLabel W // p≠0}) :
      Fintype.card {q : BinaryLabel W // q≠0 ∧ q≠p.val ∧ labelPairing p.val q=0}=
        Fintype.card (BinaryLabel W)/2-2 := commuting_partner_card p.val p.property
  simp_rw [hc]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn : Fintype.card {p : BinaryLabel W // p≠0}=Fintype.card (BinaryLabel W)-1 := by
    simpa using Fintype.card_subtype_compl (fun p : BinaryLabel W=>p=0)
  rw [hn,binary_label_card]
  simp only [Nat.cast_id]

theorem commuting_pair_one_wire [Unique W] : Fintype.card (CommutingPair W)=0 := by
  rw [commuting_pair_card]
  simp

theorem commuting_pair_no_wires [IsEmpty W] : Fintype.card (CommutingPair W)=0 := by
  rw [commuting_pair_card]
  simp

#print axioms nonzero_label_mate
#print axioms kernelComplementEquiv
#print axioms binary_label_card
#print axioms pairing_kernel_card
#print axioms commuting_partner_card
#print axioms commuting_pair_card
#print axioms commuting_pair_one_wire
#print axioms commuting_pair_no_wires
end SixBirdsBH.Limits.EarlyClassical
