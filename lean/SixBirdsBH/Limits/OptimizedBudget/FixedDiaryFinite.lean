import SixBirdsBH.Limits.OptimizedBudget.GramTupleTails
import SixBirdsBH.Limits.OptimizedBudget.DiaryTuples
import SixBirdsBH.Limits.OptimizedBudget.TupleBallEntropy
import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryRates
import SixBirdsBH.Limits.Refinement.Law

/-! Finite ORIGINAL-source CDF and upper-tail returns for every finite diary.
All blank-correction tuples are included in the lower event. The upper event
uses the actual zero-correction witness. The SAME positive current prefix
transports every row; no final-channel swap, source-success, or probability
field is assumed. Operational classical returns by classical_budgets_equal. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.CosetOptimization
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open FixedDiaryRates
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

private def diarySites {m : ℕ} (e : D≃Fin m) : Fin m ↪ ClassicalWires D F Z :=
  ⟨fun i=>.inl (e.symm i),fun i j h=>e.symm.injective (Sum.inl.inj h)⟩

private theorem correction_family_card (ell : ℕ) :
    Fintype.card (Fin ell→Z→ZMod 2)=2^(ell*Fintype.card Z) := by
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [←pow_mul,Nat.mul_comm]

private theorem classical_static_lower {m : ℕ} (e : D≃Fin m)
    (hN : m≤Fintype.card (ClassicalWires D F Z)) (I : Finset (ClassicalWires D F Z)) (b : ℕ) :
    eventMass uniformChannelLaw (fun C=>∃eta : Fin m→Z→ZMod 2,
      (TupleSupport.unionSupport m I (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)).val).card≤b) ≤
      carrierPenalty m*(2 : ℝ)^(m*Fintype.card Z)*((TupleSupport.ball m I b).card : ℝ)/
        (((4^Fintype.card (ClassicalWires D F Z))^m : ℕ) : ℝ) := by
  have hu := finite_union_bound (uniformChannelLaw (W:=ClassicalWires D F Z))
    (fun C (eta : Fin m→Z→ZMod 2)=>
      (TupleSupport.unionSupport m I (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)).val).card≤b)
  have hs := Finset.sum_le_sum (s:=Finset.univ)
    (fun (eta : Fin m→Z→ZMod 2) _=>isotropic_tuple_ball_probability m (diarySites e)
      (DiaryTuples.classicalTuple (F:=F) e eta) hN I b)
  have h := hu.trans hs
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,correction_family_card,
    Nat.cast_pow,Nat.cast_ofNat,carrierPenalty,mul_div_assoc,mul_comm,mul_left_comm,mul_assoc] using h

private theorem coherent_static_lower {m : ℕ} (e : D≃Fin m)
    (hN : 2*m≤Fintype.card (ClassicalWires D F Z)) (I : Finset (ClassicalWires D F Z)) (b : ℕ) :
    eventMass uniformChannelLaw (fun C=>∃eta : Fin (2*m)→Z→ZMod 2,
      (TupleSupport.unionSupport (2*m) I (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)).val).card≤b) ≤
      carrierPenalty (2*m)*(2 : ℝ)^((2*m)*Fintype.card Z)*
        ((TupleSupport.ball (2*m) I b).card : ℝ)/
        (((4^Fintype.card (ClassicalWires D F Z))^(2*m) : ℕ) : ℝ) := by
  have hu := finite_union_bound (uniformChannelLaw (W:=ClassicalWires D F Z))
    (fun C (eta : Fin (2*m)→Z→ZMod 2)=>
      (TupleSupport.unionSupport (2*m) I (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)).val).card≤b)
  have hs := Finset.sum_le_sum (s:=Finset.univ)
    (fun (eta : Fin (2*m)→Z→ZMod 2) _=>hyperbolic_tuple_ball_probability m (diarySites e)
      (DiaryTuples.coherentTuple (F:=F) e eta) hN I b)
  have h := hu.trans hs
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,correction_family_card,
    Nat.cast_pow,Nat.cast_ofNat,carrierPenalty,mul_div_assoc,mul_comm,mul_left_comm,mul_assoc] using h

private theorem ball_bound_to_entropy {W : Type u} [Fintype W] [DecidableEq W]
    (ell z : ℕ) (hell : 0<ell) (I : Finset W) (b : ℕ) (hh : 0<I.card) (hb : b≤I.card)
    (hfrac : (b : ℝ)/I.card≤1-1/(4 : ℝ)^ell) :
    carrierPenalty ell*(2 : ℝ)^(ell*z)*((TupleSupport.ball ell I b).card : ℝ)/
        (((4^Fintype.card W)^ell : ℕ) : ℝ) ≤ lowerEntropyEnvelope ell I.card z b := by
  have hv := TupleBallEntropy.tuple_ball_entropy_upper ell hell I b hh hb hfrac
  have hm := mul_le_mul_of_nonneg_left hv
    (by unfold carrierPenalty; positivity : 0≤carrierPenalty ell*(2 : ℝ)^(ell*z))
  have hd : (0 : ℝ)≤(((4^Fintype.card W)^ell : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := div_le_div_of_nonneg_right hm hd
  have hden : (((4^Fintype.card W)^ell : ℕ) : ℝ)=((4 : ℝ)^ell)^Fintype.card W := by
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hsplit : ((4 : ℝ)^ell)^Fintype.card W=
      ((4 : ℝ)^ell)^(Fintype.card W-I.card)*((4 : ℝ)^ell)^I.card := by
    rw [←pow_add,Nat.sub_add_cancel (Finset.card_le_univ I)]
  calc
    _ ≤ _ := h
    _ = lowerEntropyEnvelope ell I.card z b := by
      rw [hden,hsplit]
      unfold lowerEntropyEnvelope
      have hp : (0 : ℝ)<(4 : ℝ)^ell := by positivity
      field_simp [ne_of_gt hp]
      <;> ring

section OriginalPrefix
variable {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

private theorem prefix_event_return (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (P : PhysicalNormalizerChannel (ClassicalWires D F Z)→Prop) :
    eventMass (scheduleLaw (order:=order)) (fun x=>P (prefixChannel x.1 x.2 c))=
      eventMass uniformChannelLaw P := by
  have h := eventMass_push (scheduleLaw (order:=order)) (fun x=>prefixChannel x.1 x.2 c) P
  rw [prefix_channel_marginal c hc] at h
  exact h.symm

/-- ALL actual blank corrections, on the original formation-uniform source. -/
theorem original_classical_lower_entropy (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (hm : 0<Fintype.card D) (hN : Fintype.card D≤Fintype.card (ClassicalWires D F Z))
    (b : ℕ) (hh : 0<(interiorSet (order:=order) c).card)
    (hb : b≤(interiorSet (order:=order) c).card)
    (hfrac : (b : ℝ)/(interiorSet (order:=order) c).card≤1-1/(4 : ℝ)^Fintype.card D) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>descriptiveBudget (sampledSchedule x.1 x.2) c≤b) ≤
        lowerEntropyEnvelope (Fintype.card D) (interiorSet (order:=order) c).card (Fintype.card Z) b := by
  let e := Fintype.equivFin D
  let I := interiorSet (order:=order) c
  let P (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :=
    ∃eta : Fin (Fintype.card D)→Z→ZMod 2,
      (TupleSupport.unionSupport (Fintype.card D) I
        (gramTupleAction C (DiaryTuples.classicalTuple (F:=F) e eta)).val).card≤b
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z)×SuffixChannels order=>
      descriptiveBudget (sampledSchedule x.1 x.2) c≤b)=(fun x=>P (prefixChannel x.1 x.2 c)) := by
    funext x
    apply propext
    rw [DiaryTuples.classical_budget_iff _ c e b]
    apply exists_congr
    intro eta
    change _ ↔ (TupleSupport.unionSupport (Fintype.card D) I
      (fun i=>labelImage (prefixChannel x.1 x.2 c) ((DiaryTuples.classicalTuple (F:=F) e eta).val i))).card≤b
    simp_rw [prefix_label_image]
    rfl
  rw [he,prefix_event_return c hc P]
  exact (classical_static_lower e hN I b).trans
    (ball_bound_to_entropy _ _ hm I b hh hb hfrac)

theorem original_coherent_lower_entropy (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (hm : 0<Fintype.card D) (hN : 2*Fintype.card D≤Fintype.card (ClassicalWires D F Z))
    (b : ℕ) (hh : 0<(interiorSet (order:=order) c).card)
    (hb : b≤(interiorSet (order:=order) c).card)
    (hfrac : (b : ℝ)/(interiorSet (order:=order) c).card≤1-1/(4 : ℝ)^(2*Fintype.card D)) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>coherentBudget (sampledSchedule x.1 x.2) c≤b) ≤
        lowerEntropyEnvelope (2*Fintype.card D) (interiorSet (order:=order) c).card (Fintype.card Z) b := by
  let e := Fintype.equivFin D
  let I := interiorSet (order:=order) c
  let P (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :=
    ∃eta : Fin (2*Fintype.card D)→Z→ZMod 2,
      (TupleSupport.unionSupport (2*Fintype.card D) I
        (gramTupleAction C (DiaryTuples.coherentTuple (F:=F) e eta)).val).card≤b
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z)×SuffixChannels order=>
      coherentBudget (sampledSchedule x.1 x.2) c≤b)=(fun x=>P (prefixChannel x.1 x.2 c)) := by
    funext x
    apply propext
    rw [DiaryTuples.coherent_budget_iff _ c e b]
    apply exists_congr
    intro eta
    change _ ↔ (TupleSupport.unionSupport (2*Fintype.card D) I
      (fun i=>labelImage (prefixChannel x.1 x.2 c) ((DiaryTuples.coherentTuple (F:=F) e eta).val i))).card≤b
    simp_rw [prefix_label_image]
    rfl
  rw [he,prefix_event_return c hc P]
  exact (coherent_static_lower e hN I b).trans
    (ball_bound_to_entropy _ _ (by omega : 0<2*Fintype.card D) I b hh hb hfrac)

/-- The actual zero-correction union is a lawful original recovery witness.
Hence an upper budget event forces an upper support event on that SAME tuple. -/
theorem original_classical_centered_upper_tail (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (hN : Fintype.card D≤Fintype.card (ClassicalWires D F Z))
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      ((interiorSet (order:=order) c).card : ℝ)*((4 : ℝ)^Fintype.card D-1)/(4 : ℝ)^Fintype.card D+
        epsilon < (descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      carrierPenalty (Fintype.card D)*
        ((((interiorSet (order:=order) c).card : ℝ)*((4 : ℝ)^Fintype.card D-1)/
          ((4 : ℝ)^Fintype.card D)^2)/epsilon^2) := by
  let e := Fintype.equivFin D
  let I := interiorSet (order:=order) c
  let p := DiaryTuples.classicalTuple (F:=F) (Z:=Z) e (fun _=>0)
  let center : ℝ := (I.card : ℝ)*((4 : ℝ)^Fintype.card D-1)/(4 : ℝ)^Fintype.card D
  let P (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :=
    epsilon≤|((TupleSupport.unionSupport (Fintype.card D) I (gramTupleAction C p).val).card : ℝ)-center|
  have hi (x : PhysicalNormalizerChannel (ClassicalWires D F Z)×SuffixChannels order) :
      center+epsilon<(descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ) →
        P (prefixChannel x.1 x.2 c) := by
    intro hx
    have hmin : descriptiveBudget (sampledSchedule x.1 x.2) c ≤
        (TupleSupport.unionSupport (Fintype.card D) I (gramTupleAction (prefixChannel x.1 x.2 c) p).val).card := by
      change descriptiveBudget (sampledSchedule x.1 x.2) c ≤
        (TupleSupport.unionSupport (Fintype.card D) (interiorSet (order:=order) c)
          (gramTupleAction (prefixChannel x.1 x.2 c)
            (DiaryTuples.classicalTuple (F:=F) e (fun _=>0))).val).card
      rw [DiaryTuples.classical_prefix_union,(original_classical_budgets (sampledSchedule x.1 x.2) c).1]
      exact classical_minimum_le _ c _
    have hr : (descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ) ≤
        ((TupleSupport.unionSupport (Fintype.card D) I
          (gramTupleAction (prefixChannel x.1 x.2 c) p).val).card : ℝ) := by exact_mod_cast hmin
    have hd : epsilon≤((TupleSupport.unionSupport (Fintype.card D) I
        (gramTupleAction (prefixChannel x.1 x.2 c) p).val).card : ℝ)-center := by linarith
    exact hd.trans (le_abs_self _)
  have hm := SixBirdsBH.Limits.Refinement.eventMass_mono (scheduleLaw (order:=order)) hi
  change eventMass (scheduleLaw (order:=order))
    (fun x=>center+epsilon<(descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      eventMass (scheduleLaw (order:=order)) (fun x=>P (prefixChannel x.1 x.2 c)) at hm
  calc
    _ ≤ eventMass (scheduleLaw (order:=order)) (fun x=>P (prefixChannel x.1 x.2 c)) := hm
    _ = eventMass uniformChannelLaw P := prefix_event_return c hc P
    _ ≤ _ := by
      simpa only [carrierPenalty] using isotropic_tuple_support_tail (Fintype.card D)
        (diarySites e) p hN I epsilon hepsilon

theorem original_coherent_centered_upper_tail (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (hN : 2*Fintype.card D≤Fintype.card (ClassicalWires D F Z))
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    eventMass (scheduleLaw (order:=order)) (fun x=>
      ((interiorSet (order:=order) c).card : ℝ)*((4 : ℝ)^(2*Fintype.card D)-1)/(4 : ℝ)^(2*Fintype.card D)+
        epsilon < (coherentBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      carrierPenalty (2*Fintype.card D)*
        ((((interiorSet (order:=order) c).card : ℝ)*((4 : ℝ)^(2*Fintype.card D)-1)/
          ((4 : ℝ)^(2*Fintype.card D))^2)/epsilon^2) := by
  let e := Fintype.equivFin D
  let I := interiorSet (order:=order) c
  let p := DiaryTuples.coherentTuple (F:=F) (Z:=Z) e (fun _=>0)
  let center : ℝ := (I.card : ℝ)*((4 : ℝ)^(2*Fintype.card D)-1)/(4 : ℝ)^(2*Fintype.card D)
  let P (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :=
    epsilon≤|((TupleSupport.unionSupport (2*Fintype.card D) I (gramTupleAction C p).val).card : ℝ)-center|
  have hi (x : PhysicalNormalizerChannel (ClassicalWires D F Z)×SuffixChannels order) :
      center+epsilon<(coherentBudget (sampledSchedule x.1 x.2) c : ℝ) →
        P (prefixChannel x.1 x.2 c) := by
    intro hx
    have hmin : coherentBudget (sampledSchedule x.1 x.2) c ≤
        (TupleSupport.unionSupport (2*Fintype.card D) I (gramTupleAction (prefixChannel x.1 x.2 c) p).val).card := by
      change coherentBudget (sampledSchedule x.1 x.2) c ≤
        (TupleSupport.unionSupport (2*Fintype.card D) (interiorSet (order:=order) c)
          (gramTupleAction (prefixChannel x.1 x.2 c)
            (DiaryTuples.coherentTuple (F:=F) e (fun _=>0))).val).card
      rw [DiaryTuples.coherent_prefix_union,original_coherent_budget]
      exact coherent_minimum_le _ c _
    have hr : (coherentBudget (sampledSchedule x.1 x.2) c : ℝ) ≤
        ((TupleSupport.unionSupport (2*Fintype.card D) I
          (gramTupleAction (prefixChannel x.1 x.2 c) p).val).card : ℝ) := by exact_mod_cast hmin
    have hd : epsilon≤((TupleSupport.unionSupport (2*Fintype.card D) I
        (gramTupleAction (prefixChannel x.1 x.2 c) p).val).card : ℝ)-center := by linarith
    exact hd.trans (le_abs_self _)
  have hm := SixBirdsBH.Limits.Refinement.eventMass_mono (scheduleLaw (order:=order)) hi
  change eventMass (scheduleLaw (order:=order))
    (fun x=>center+epsilon<(coherentBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      eventMass (scheduleLaw (order:=order)) (fun x=>P (prefixChannel x.1 x.2 c)) at hm
  calc
    _ ≤ eventMass (scheduleLaw (order:=order)) (fun x=>P (prefixChannel x.1 x.2 c)) := hm
    _ = eventMass uniformChannelLaw P := prefix_event_return c hc P
    _ ≤ _ := by
      simpa only [carrierPenalty] using hyperbolic_tuple_support_tail (Fintype.card D)
        (diarySites e) p hN I epsilon hepsilon

end OriginalPrefix
end SixBirdsBH.Limits.OptimizedBudget

