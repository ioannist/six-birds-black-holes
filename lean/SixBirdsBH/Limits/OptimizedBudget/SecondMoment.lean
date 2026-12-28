import SixBirdsBH.Limits.OptimizedBudget.Bias
import SixBirdsBH.Limits.EarlyClassical.Second
import SixBirdsBH.Limits.RecoveryFailure.Single

/-! Arbitrary-target second moments under the ACTUAL uniform physical-channel
law. Inputs are an injective internally commuting family of nonzero labels;
no independent-image or desired-probability premise is supplied. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
variable {W : Type*} [Fintype W] [DecidableEq W]

private def targetSingleEquiv (B : Finset (BinaryLabel W)) (hB:0∉B) :
    {q : NonzeroLabel W // q.val∈B} ≃ {v : BinaryLabel W // v∈B} where
  toFun q := ⟨q.val.val,q.property⟩
  invFun v := ⟨⟨v.val,fun hz => hB (by simpa [hz] using v.property)⟩,v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Uniform single-label incidence for ANY nonzero-label target, not a fixed cut. -/
theorem single_target_probability (p : NonzeroLabel W)
    (B : Finset (BinaryLabel W)) (hB:0∉B) :
    eventMass uniformChannelLaw (fun C=>labelImage C p.val∈B)=
      (B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ) := by
  have he : eventMass uniformChannelLaw (fun C=>labelImage C p.val∈B)=
      eventMass (singleLaw p) (fun q : NonzeroLabel W=>q.val∈B) :=
    (eventMass_push uniformChannelLaw (fun C=>singleAction C p)
      (fun q : NonzeroLabel W=>q.val∈B)).symm
  rw [he,eventMass_constant _ _ _ (singleLaw_mass p)]
  rw [nonzero_label_card, div_eq_mul_inv]
  have hc : Fintype.card {q : NonzeroLabel W // q.val ∈ B} = B.card :=
    (Fintype.card_congr (targetSingleEquiv B hB)).trans (Fintype.card_coe B)
  simpa only [← Nat.card_eq_fintype_card] using
    congrArg (fun j : ℕ => (j : ℝ) * (((4^Fintype.card W-1 : ℕ) : ℝ))⁻¹) hc

private def targetPairEquiv (B : Finset (BinaryLabel W)) (hB:0∉B) :
    {q : CommutingPair W // q.val.1∈B ∧ q.val.2∈B} ≃
      Σ a : {v : BinaryLabel W // v∈B},
        {b : {v : BinaryLabel W // v∈B} // a.val≠b.val ∧ labelPairing a.val b.val=0} where
  toFun q := ⟨⟨q.val.val.1,q.property.1⟩,
    ⟨⟨q.val.val.2,q.property.2⟩,q.val.property.2.2.1,q.val.property.2.2.2⟩⟩
  invFun q := ⟨⟨(q.1.val,q.2.val.val),
    (fun hz=>hB (by rw [← hz]; exact q.1.property)),
    (fun hz=>hB (by rw [← hz]; exact q.2.val.property)),q.2.property.1,q.2.property.2⟩,
    q.1.property,q.2.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual pair orbit counts ORDERED DISTINCT pairs; the diagonal is absent. -/
theorem target_pair_card (B : Finset (BinaryLabel W)) (hB:0∉B) :
    (Fintype.card {q : CommutingPair W // q.val.1∈B ∧ q.val.2∈B} : ℝ)=
      commutingCount B := by
  calc
    _=(∑ a : {v : BinaryLabel W // v∈B},
        ∑ b : {v : BinaryLabel W // v∈B},
          if a.val≠b.val ∧ labelPairing a.val b.val=0 then (1 : ℝ) else 0) := by
      rw [Fintype.card_congr (targetPairEquiv B hB),Fintype.card_sigma]
      simp only [Fintype.card_subtype]
      push_cast
      simp only [Finset.card_filter, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
    _=commutingCount B := by
      rw [commutingCount,←Finset.sum_coe_sort B]
      apply Finset.sum_congr rfl
      intro a ha
      rw [←Finset.sum_coe_sort B]

/-- Pair uniformity is inherited from ONE actual channel acting on BOTH inputs. -/
theorem pair_target_probability (c d : W) (hcd:c≠d) (p : CommutingPair W)
    (B : Finset (BinaryLabel W)) (hB:0∉B) :
    eventMass uniformChannelLaw (fun C=>labelImage C p.val.1∈B ∧ labelImage C p.val.2∈B)=
      commutingCount B/(Fintype.card (CommutingPair W) : ℝ) := by
  have he : eventMass uniformChannelLaw (fun C=>labelImage C p.val.1∈B ∧ labelImage C p.val.2∈B)=
      eventMass (pairLaw p) (fun q : CommutingPair W=>q.val.1∈B ∧ q.val.2∈B) :=
    (eventMass_push uniformChannelLaw (fun C=>pairAction C p)
      (fun q : CommutingPair W=>q.val.1∈B ∧ q.val.2∈B)).symm
  rw [he,eventMass_constant _ _ _ (pairLaw_mass c d hcd p),div_eq_mul_inv]
  simpa only [← Nat.card_eq_fintype_card] using
    congrArg (fun j : ℝ => j * (Fintype.card (CommutingPair W) : ℝ)⁻¹)
      (target_pair_card B hB)

section Family
variable {I : Type*} [Fintype I] [DecidableEq I]

private def inputPair (v : I→NonzeroLabel W) (hv:Function.Injective v)
    (hcomm:∀i j,labelPairing (v i).val (v j).val=0) (i j : I) (hij:i≠j) :
    CommutingPair W :=
  ⟨((v i).val,(v j).val),(v i).property,(v j).property,
    (fun h=>hij (hv (Subtype.ext h))),hcomm i j⟩

def targetCount (v : I→NonzeroLabel W) (B : Finset (BinaryLabel W))
    (C : PhysicalNormalizerChannel W) : ℝ :=
  eventCount (fun C i=>labelImage C (v i).val∈B) C

theorem target_count_mean (v : I→NonzeroLabel W)
    (B : Finset (BinaryLabel W)) (hB:0∉B) :
    (∑ C : PhysicalNormalizerChannel W,uniformChannelLaw.mass C*targetCount v B C)=
      (Fintype.card I : ℝ)*(B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ) := by
  have h := eventCount_mean uniformChannelLaw (fun C i=>labelImage C (v i).val∈B)
    _ (fun i=>single_target_probability (v i) B hB)
  simpa only [targetCount,mul_div_assoc] using h

theorem target_count_second (c d : W) (hcd:c≠d)
    (v : I→NonzeroLabel W) (hv:Function.Injective v)
    (hcomm:∀i j,labelPairing (v i).val (v j).val=0)
    (B : Finset (BinaryLabel W)) (hB:0∉B) :
    (∑ C : PhysicalNormalizerChannel W,uniformChannelLaw.mass C*(targetCount v B C)^2)=
      (Fintype.card I : ℝ)*(B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ)+
      (Fintype.card I : ℝ)*((Fintype.card I : ℝ)-1)*
        (commutingCount B/(Fintype.card (CommutingPair W) : ℝ)) := by
  have h := eventCount_second uniformChannelLaw (fun C i=>labelImage C (v i).val∈B)
    _ _ (fun i=>single_target_probability (v i) B hB)
    (fun i j hij=>pair_target_probability c d hcd (inputPair v hv hcomm i j hij) B hB)
  simpa only [targetCount,mul_div_assoc] using h

/-- Earn the family size bound; it is not an extra probabilistic hypothesis. -/
theorem input_family_card_le (v : I→NonzeroLabel W) (hv:Function.Injective v)
    (hcomm:∀i j,labelPairing (v i).val (v j).val=0) :
    (Fintype.card I : ℝ)≤(2 : ℝ)^Fintype.card W := by
  let B : Finset (BinaryLabel W) := Finset.univ.image (fun i=>(v i).val)
  have hi : Function.Injective (fun i=>(v i).val) := fun i j h=>hv (Subtype.ext h)
  have hc : B.card=Fintype.card I := by
    change (Finset.univ.image (fun i=>(v i).val)).card=Fintype.card I
    rw [Finset.card_image_of_injective _ hi]
    simp
  have hp : ∀a∈B,∀b∈B,labelPairing a b=0 := by
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact hcomm i j
  simpa only [hc] using commuting_card_le B hp

/-- A positive count supplies an actual correction index, not a sampled label. -/
theorem positive_target_count_exists (v : I→NonzeroLabel W)
    (B : Finset (BinaryLabel W)) (C : PhysicalNormalizerChannel W)
    (h:0<targetCount v B C) : ∃i,labelImage C (v i).val∈B := by
  by_contra hn
  have he : ∀i,¬labelImage C (v i).val∈B := by simpa only [not_exists] using hn
  simp [targetCount,eventCount,he] at h
end Family

/-- Exact finite variance/zero-event inequality, with actual finite-law weights. -/
theorem zero_event_variance_bound {T : Type*} [Fintype T]
    (law : FiniteLaw T) (X : T→ℝ) (m : ℝ) (hm:0 < m)
    (hmean:(∑ x,law.mass x*X x)=m) :
    eventMass law (fun x=>X x=0)≤((∑ x,law.mass x*(X x)^2)-m^2)/m^2 := by
  classical
  have hpoint (x : T) :
      (if X x=0 then law.mass x else 0)*m^2≤law.mass x*(X x-m)^2 := by
    by_cases hx:X x=0
    · simp [hx]
    · simp only [if_neg hx,zero_mul]
      exact mul_nonneg (law.nonneg x) (sq_nonneg _)
  have hsum := Finset.sum_le_sum (fun x (_ : x∈Finset.univ)=>hpoint x)
  have heach (x : T) : law.mass x*(X x-m)^2=
      law.mass x*(X x)^2-2*m*(law.mass x*X x)+m^2*law.mass x := by ring
  have hvar : (∑ x,law.mass x*(X x-m)^2)=(∑ x,law.mass x*(X x)^2)-m^2 := by
    simp_rw [heach,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [←Finset.mul_sum,←Finset.mul_sum,hmean,law.total]
    ring
  rw [←Finset.sum_mul,hvar] at hsum
  exact (le_div_iff₀ (sq_pos_of_pos hm)).mpr hsum

/-- Finite spectral no-hit bound for an ACTUAL internally commuting family.
The raw orbit-card denominator is retained exactly; scalar/asymptotic consumers
may simplify it using commuting_pair_card, without changing the probability law. -/
theorem target_no_hit_spectral_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (c d : W) (hcd:c≠d) (v : I→NonzeroLabel W) (hv:Function.Injective v)
    (hcomm:∀i j,labelPairing (v i).val (v j).val=0)
    (B : Finset (BinaryLabel W)) (hB:0∉B) (hb:0<B.card) :
    eventMass uniformChannelLaw (fun C=>targetCount v B C=0)≤
      ((Fintype.card I : ℝ)*(B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ)+
       (Fintype.card I : ℝ)*((Fintype.card I : ℝ)-1)*
         (((B.card : ℝ)^2/2+((2 : ℝ)^Fintype.card W-2)*(B.card : ℝ)/2)/
           (Fintype.card (CommutingPair W) : ℝ))-
       ((Fintype.card I : ℝ)*(B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ))^2)/
       ((Fintype.card I : ℝ)*(B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ))^2 := by
  let m : ℝ := (Fintype.card I : ℝ)*(B.card : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ)
  have hlabel : Nonempty (NonzeroLabel W) := ⟨v (Classical.choice (inferInstance : Nonempty I))⟩
  have hL : 0 < 4^Fintype.card W-1 := by
    rw [←nonzero_label_card]
    exact Fintype.card_pos_iff.mpr hlabel
  have hmeanpos : 0 < m := div_pos
    (mul_pos (by exact_mod_cast Fintype.card_pos (α:=I)) (by exact_mod_cast hb))
    (by exact_mod_cast hL)
  have hzero := zero_event_variance_bound uniformChannelLaw (targetCount v B) m hmeanpos
    (target_count_mean v B hB)
  rw [target_count_second c d hcd v hv hcomm B hB] at hzero
  have hM : (1 : ℝ)≤Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hcoef : 0≤(Fintype.card I : ℝ)*((Fintype.card I : ℝ)-1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hM)
  have hden : 0≤(Fintype.card (CommutingPair W) : ℝ) := Nat.cast_nonneg _
  have hpair := div_le_div_of_nonneg_right (commuting_count_upper B) hden
  have hupper := mul_le_mul_of_nonneg_left hpair hcoef
  apply hzero.trans
  exact div_le_div_of_nonneg_right (sub_le_sub_right (add_le_add le_rfl hupper) (m^2))
    (sq_nonneg m)

end SixBirdsBH.Limits.OptimizedBudget
