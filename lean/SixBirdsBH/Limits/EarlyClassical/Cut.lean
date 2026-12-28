import SixBirdsBH.Limits.EarlyClassical.Counts

/-! UNCHECKED until focused receipt. Literal support on a finite physical
radiation subset is identified with labels on that subset, retaining pairing.
The local independent-pair carrier is allowed to be empty. -/
noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Limits.EarlyClassical
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
variable {W : Type*} [Fintype W] [DecidableEq W]

def restrictBinary (A : Finset W) (p : BinaryLabel W) : BinaryLabel (Selected A) :=
  (fun a=>p.1 a.val,fun a=>p.2 a.val)
def extendBinary (A : Finset W) (p : BinaryLabel (Selected A)) : BinaryLabel W :=
  (fun w=>if h:w∈A then p.1 ⟨w,h⟩ else 0,
   fun w=>if h:w∈A then p.2 ⟨w,h⟩ else 0)

theorem restrict_extend_binary (A : Finset W) (p : BinaryLabel (Selected A)) :
    restrictBinary A (extendBinary A p)=p := by
  apply Prod.ext <;> funext a <;> simp [restrictBinary,extendBinary,a.property]

theorem extend_binary_supported (A : Finset W) (p : BinaryLabel (Selected A)) :
    extendBinary A p∈supportedOn A := by
  intro w hw
  simp [extendBinary,Finset.mem_compl.mp hw]

theorem extend_restrict_binary (A : Finset W) (p : BinaryLabel W) (hp:p∈supportedOn A) :
    extendBinary A (restrictBinary A p)=p := by
  apply Prod.ext
  · funext w
    by_cases hw:w∈A
    · simp [extendBinary,restrictBinary,hw]
    · simpa [extendBinary,hw] using (hp w (Finset.mem_compl.mpr hw)).1.symm
  · funext w
    by_cases hw:w∈A
    · simp [extendBinary,restrictBinary,hw]
    · simpa [extendBinary,hw] using (hp w (Finset.mem_compl.mpr hw)).2.symm

theorem restrict_binary_eq_iff (A : Finset W) (p q : BinaryLabel W)
    (hp:p∈supportedOn A) (hq:q∈supportedOn A) :
    restrictBinary A p=restrictBinary A q ↔ p=q := by
  constructor
  · intro h
    rw [←extend_restrict_binary A p hp,←extend_restrict_binary A q hq,h]
  · intro h; rw [h]

theorem extend_binary_injective (A : Finset W) : Function.Injective (extendBinary A) := by
  intro p q h
  have hh := congrArg (restrictBinary A) h
  simpa only [restrict_extend_binary] using hh

theorem restrict_binary_pairing (A : Finset W) (p q : BinaryLabel W) (hp:p∈supportedOn A) :
    labelPairing (restrictBinary A p) (restrictBinary A q)=labelPairing p q := by
  have hsum (f : W→ZMod 2) : (∑w,f w)=(∑a : Selected A,f a.val)+∑b : Unselected A,f b.val := by
    simpa only [Fintype.sum_sum_type,physicalAccessWires,Equiv.coe_fn_symm_mk]
      using ((physicalAccessWires A).symm.sum_comp f).symm
  have hx (b : Unselected A) : p.1 b.val=0 := (hp b.val (Finset.mem_compl.mpr b.property)).1
  have hz (b : Unselected A) : p.2 b.val=0 := (hp b.val (Finset.mem_compl.mpr b.property)).2
  simp only [labelPairing_apply,dotProduct,restrictBinary]
  rw [hsum,hsum]
  simp only [hx,hz,zero_mul,Finset.sum_const_zero,add_zero]

theorem extend_binary_pairing (A : Finset W) (p q : BinaryLabel (Selected A)) :
    labelPairing (extendBinary A p) (extendBinary A q)=labelPairing p q := by
  rw [←restrict_binary_pairing A _ _ (extend_binary_supported A p),
    restrict_extend_binary,restrict_extend_binary]

def nonzeroSupportEquiv (A : Finset W) :
    {p : BinaryLabel W // p≠0 ∧ p∈supportedOn A} ≃ {p : BinaryLabel (Selected A) // p≠0} where
  toFun p := ⟨restrictBinary A p.val,by
    intro h
    exact p.property.1 ((restrict_binary_eq_iff A p.val 0 p.property.2 (Submodule.zero_mem _)).mp h)⟩
  invFun p := ⟨extendBinary A p.val,by
    refine ⟨?_,extend_binary_supported A p.val⟩
    intro h
    apply p.property
    apply extend_binary_injective A
    simpa [extendBinary] using h⟩
  left_inv p := Subtype.ext (extend_restrict_binary A p.val p.property.2)
  right_inv p := Subtype.ext (restrict_extend_binary A p.val)

def pairSupportEquiv (A : Finset W) :
    {p : CommutingPair W // p.val.1∈supportedOn A ∧ p.val.2∈supportedOn A} ≃
      CommutingPair (Selected A) where
  toFun p := ⟨(restrictBinary A p.val.val.1,restrictBinary A p.val.val.2),by
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      exact p.val.property.1 ((restrict_binary_eq_iff A _ 0 p.property.1 (Submodule.zero_mem _)).mp h)
    · intro h
      exact p.val.property.2.1 ((restrict_binary_eq_iff A _ 0 p.property.2 (Submodule.zero_mem _)).mp h)
    · intro h
      exact p.val.property.2.2.1 ((restrict_binary_eq_iff A _ _ p.property.1 p.property.2).mp h)
    · exact (restrict_binary_pairing A _ _ p.property.1).trans p.val.property.2.2.2⟩
  invFun p := ⟨⟨(extendBinary A p.val.1,extendBinary A p.val.2),by
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      apply p.property.1
      apply extend_binary_injective A
      simpa [extendBinary] using h
    · intro h
      apply p.property.2.1
      apply extend_binary_injective A
      simpa [extendBinary] using h
    · intro h; exact p.property.2.2.1 (extend_binary_injective A h)
    · exact (extend_binary_pairing A _ _).trans p.property.2.2.2⟩,
      extend_binary_supported A p.val.1,extend_binary_supported A p.val.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (extend_restrict_binary A _ p.property.1) (extend_restrict_binary A _ p.property.2)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (restrict_extend_binary A _) (restrict_extend_binary A _)

theorem nonzero_supported_card (A : Finset W) :
    Fintype.card {p : BinaryLabel W // p≠0 ∧ p∈supportedOn A}=4^A.card-1 := by
  classical
  rw [Fintype.card_congr (nonzeroSupportEquiv A)]
  have h := Fintype.card_subtype_compl (fun p : BinaryLabel (Selected A)=>p=0)
  have hn : Fintype.card {p : BinaryLabel (Selected A) // p≠0}=
      Fintype.card (BinaryLabel (Selected A))-1 := by
    simpa only [Fintype.card_subtype_eq] using h
  rw [hn,binary_label_card]
  simp only [Selected,Fintype.card_coe]

theorem commuting_pair_supported_card (A : Finset W) :
    Fintype.card {p : CommutingPair W // p.val.1∈supportedOn A ∧ p.val.2∈supportedOn A}=
      (4^A.card-1)*(4^A.card/2-2) := by
  rw [Fintype.card_congr (pairSupportEquiv A),commuting_pair_card]
  simp [Selected]

#print axioms restrict_extend_binary
#print axioms extend_binary_supported
#print axioms extend_restrict_binary
#print axioms restrict_binary_eq_iff
#print axioms restrict_binary_pairing
#print axioms extend_binary_pairing
#print axioms nonzero_supported_card
#print axioms commuting_pair_supported_card
end SixBirdsBH.Limits.EarlyClassical
