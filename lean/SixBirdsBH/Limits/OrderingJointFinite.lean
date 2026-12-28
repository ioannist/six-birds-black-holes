import SixBirdsBH.Limits.OrderingEvents
import SixBirdsBH.Limits.OrderingMarkedLaw

/-! Exact ORIGINAL finite joint timing CDF after integrating out the diary mark.

The SAME unmarked actual Lagrangian K supplies both cut ranks. The mark factor
is earned by subtracting annihilating nonzero functionals, and the unmarked
average is earned from the actual uniform physical-channel pushforward. No
conditional Markov, independence, counting formula for Lagrangians, or limit
law is assumed. All clocks include zero and terminal.
-/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.OrderingJointFinite
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingRank
open SixBirdsBH.Limits.OrderingSupport SixBirdsBH.Limits.OrderingMark
open SixBirdsBH.Limits.OrderingIsotropic SixBirdsBH.Limits.OrderingMarkedLaw
open SixBirdsBH.Limits.OrderingEvents

variable {W : Type*} [Fintype W] [DecidableEq W]

private instance markedNonempty [Nonempty W] : Nonempty (MarkedLagrangian W) :=
  ⟨sourceMarked (Classical.choice (inferInstance : Nonempty W))⟩

/-- Radiation-local vectors viewed as a genuine subspace of K itself. -/
def within (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    Submodule (ZMod 2) K.val := (supportedOn A).comap K.val.subtype

def localRank (K : IsoSubspace W (Fintype.card W)) (A : Finset W) : ℕ :=
  Module.finrank (ZMod 2) ↥(K.val ⊓ supportedOn A)

/-- Exact coordinate equivalence between the comap and the ambient
intersection. In particular their dimensions are not an additional premise. -/
def withinEquiv (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    within K A ≃ₗ[ZMod 2] ↥(K.val ⊓ supportedOn A) where
  toFun x := ⟨x.val.val,⟨x.val.property,x.property⟩⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem within_finrank (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    Module.finrank (ZMod 2) (within K A) = localRank K A :=
  (withinEquiv K A).finrank_eq

theorem localRank_le (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    localRank K A ≤ Fintype.card W :=
  (Submodule.finrank_mono (show K.val ⊓ supportedOn A ≤ K.val from inf_le_left)).trans_eq
    K.property.1

def restrictMark (K : IsoSubspace W (Fintype.card W)) (A : Finset W)
    (f : K.val →ₗ[ZMod 2] ZMod 2) : within K A →ₗ[ZMod 2] ZMod 2 :=
  f.domRestrict (within K A)

private theorem restrictMark_zero_iff (K : IsoSubspace W (Fintype.card W)) (A : Finset W)
    (f : K.val →ₗ[ZMod 2] ZMod 2) :
    restrictMark K A f = 0 ↔ ∀x∈within K A,f x=0 := by
  constructor
  · intro hf x hx
    exact congrArg (fun g : within K A →ₗ[ZMod 2] ZMod 2 => g ⟨x,hx⟩) hf
  · intro hf
    ext x
    exact hf x.val x.property

private def zeroRestrictionEquiv (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    {f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} // restrictMark K A f.val = 0} ≃
      {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0 ∧ ∀x∈within K A,f x=0} where
  toFun f := ⟨f.val.val,⟨f.val.property,(restrictMark_zero_iff K A f.val.val).mp f.property⟩⟩
  invFun f := ⟨⟨f.val,f.property.1⟩,(restrictMark_zero_iff K A f.val).mpr f.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact subtraction of the actual annihilating-mark family. In particular
zero marks are excluded on BOTH sides before subtraction. -/
theorem detecting_mark_card (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    Fintype.card {f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} //
      restrictMark K A f.val ≠ 0} =
      2^Fintype.card W-2^(Fintype.card W-localRank K A) := by
  have ha : Fintype.card
      {f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} // restrictMark K A f.val = 0} =
      2^(Fintype.card W-localRank K A)-1 := by
    rw [Fintype.card_congr (zeroRestrictionEquiv K A),
      annihilating_nonzero_functional_card,within_finrank]
  have ht := nonzero_functional_card K
  have hc := Fintype.card_subtype_compl
    (fun f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} => restrictMark K A f.val = 0)
  rw [ha,ht] at hc
  have hp : (2 : ℕ)^(Fintype.card W-localRank K A) ≤ 2^Fintype.card W :=
    Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.sub_le _ _)
  have hpos : 0 < (2 : ℕ)^(Fintype.card W-localRank K A) := by positivity
  calc
    _ = (2^Fintype.card W-1)-(2^(Fintype.card W-localRank K A)-1) := by
      simpa only [ne_eq] using hc
    _ = _ := by omega

/-- Uniform-nonzero-mark detection probability in an N-dimensional space.
The dimension supplied by each application is earned from its actual cut. -/
def markGain (N r : ℕ) : ℝ :=
  ((2 : ℝ)^N-2^(N-r))/((2 : ℝ)^N-1)

def detects (p : MarkedLagrangian W) (A : Finset W) : Prop :=
  restrictMark p.1 A p.2.val ≠ 0

private theorem indicator_sum {T : Type*} [Fintype T] (P : T → Prop) (v : ℝ) :
    (∑x,if P x then v else 0) = (Nat.card {x // P x} : ℝ)*v := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [← Finset.sum_filter]

private theorem mark_weight (K : IsoSubspace W (Fintype.card W)) (A : Finset W) :
    (Fintype.card {f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} //
      restrictMark K A f.val ≠ 0} : ℝ) *
        (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ =
      (Fintype.card (IsoSubspace W (Fintype.card W)) : ℝ)⁻¹ *
        markGain (Fintype.card W) (localRank K A) := by
  rw [detecting_mark_card,marked_card]
  have hp : (2 : ℕ)^(Fintype.card W-localRank K A) ≤ 2^Fintype.card W :=
    Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.sub_le _ _)
  have hone : 1 ≤ (2 : ℕ)^Fintype.card W := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_sub hone]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,markGain,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Integrating the actual mark out of a joint event leaves ONE K, shared
by the mark cut and any further unmarked predicate. -/
theorem marked_event_mean [Nonempty W] (A : Finset W)
    (B : IsoSubspace W (Fintype.card W) → Prop) :
    eventMass (FiniteLaw.uniform (MarkedLagrangian W)) (fun p => detects p A ∧ B p.1) =
      (Fintype.card (IsoSubspace W (Fintype.card W)) : ℝ)⁻¹ *
        ∑K : IsoSubspace W (Fintype.card W),
          if B K then markGain (Fintype.card W) (localRank K A) else 0 := by
  unfold eventMass
  simp only [FiniteLaw.uniform]
  let e : MarkedLagrangian W ≃
      (Σ K : IsoSubspace W (Fintype.card W),
        {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0}) := Equiv.refl _
  have hs :
      (∑ p : MarkedLagrangian W, if detects p A ∧ B p.1 then
        (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ else 0) =
      ∑ K : IsoSubspace W (Fintype.card W),
        ∑ f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0},
          if detects ⟨K,f⟩ A ∧ B K then
            (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ else 0 := by
    calc
      _ = ∑ p : (Σ K : IsoSubspace W (Fintype.card W),
          {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0}),
          if detects p A ∧ B p.1 then
            (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ else 0 := e.sum_comp _
      _ = _ := Fintype.sum_sigma _
  rw [hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hb : B K
  · simp only [hb,and_true,if_true,detects]
    calc
      _ = (Nat.card {f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} //
          restrictMark K A f.val ≠ 0} : ℝ) *
          (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ := by
        refine Eq.trans ?_ (indicator_sum
          (fun f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} =>
            restrictMark K A f.val ≠ 0) (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹)
        apply Finset.sum_congr rfl
        intro f _
        dsimp only
        by_cases hf : restrictMark K A f.val ≠ 0
        all_goals first | rfl | simp [hf]
      _ = (Fintype.card {f : {f : K.val →ₗ[ZMod 2] ZMod 2 // f ≠ 0} //
          restrictMark K A f.val ≠ 0} : ℝ) *
          (Fintype.card (MarkedLagrangian W) : ℝ)⁻¹ := by rw [Nat.card_eq_fintype_card]
      _ = _ := mark_weight K A
  · simp only [hb,and_false,if_false,Finset.sum_const_zero,mul_zero]

private theorem actual_marked_event [Nonempty W] (w : W)
    (P : MarkedLagrangian W → Prop) :
    eventMass (uniformChannelLaw (W:=W)) (fun C => P (actualMarked w C)) =
      eventMass (FiniteLaw.uniform (MarkedLagrangian W)) P := by
  calc
    _ = eventMass ((uniformChannelLaw (W:=W)).push (actualMarked w)) P :=
      (eventMass_push _ _ _).symm
    _ = _ := congrArg (fun mu : FiniteLaw (MarkedLagrangian W) => eventMass mu P)
      (actualMarked_uniform w)

variable {n : ℕ} {order : W ≃ Fin (n+1)}

/-- The exact uniform-unmarked mean, retaining SAME K at both clocks.
The raw actual subspace cardinality avoids an unnecessary counting dependency. -/
def unmarkedJointCDF (a b : EvaporationClock (n+1)) : ℝ :=
  (Fintype.card (IsoSubspace W (Fintype.card W)) : ℝ)⁻¹ *
    ∑K : IsoSubspace W (Fintype.card W),
      if localRank K (interiorSet (order:=order) b) ≤ 1 then
        markGain (Fintype.card W) (localRank K (radiationSet (order:=order) a)) else 0

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {physicalOrder : EarlyWires Z ≃ Fin (n+1)}

theorem actual_detects_iff (C : PhysicalNormalizerChannel (EarlyWires Z))
    (a : EvaporationClock (n+1)) :
    detects (actualMarked (.inl ()) C) (radiationSet (order:=physicalOrder) a) ↔
      radiationFunctional (order:=physicalOrder) C a ≠ 0 := by
  apply not_congr
  rw [restrictMark_zero_iff]
  constructor
  · intro hf
    ext v
    let x : transportedZ C := ⟨v.val,v.property.1⟩
    have hx : x ∈ within (actualMarked (.inl ()) C).1
        (radiationSet (order:=physicalOrder) a) := v.property.2
    have h := hf x hx
    change diaryFunctional C x = 0 at h
    exact h
  · intro hf x hx
    let v : ↥(transportedZ C ⊓ supportedOn (radiationSet (order:=physicalOrder) a)) :=
      ⟨x.val,⟨x.property,hx⟩⟩
    have h := congrArg (fun g => g v) hf
    change diaryFunctional C x = 0 at h
    exact h

private theorem actual_local_hole_rank (C : PhysicalNormalizerChannel (EarlyWires Z))
    (b : EvaporationClock (n+1)) :
    localRank (actualMarked (.inl ()) C).1 (interiorSet (order:=physicalOrder) b) =
      holeRank physicalOrder C b.val :=
  (holeRank_eq_finrank_intersection C b).symm

private theorem bool_mass {T : Type*} [Fintype T]
    (mu : FiniteLaw T) (f : T → Bool) :
    (mu.push f).mass (true : Bool) = eventMass mu (fun x => f x = true) := by
  unfold FiniteLaw.push eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = true <;> simp only [hx,ite_true,ite_false]

/-- ORIGINAL joint timing CDF, all clock pairs. This is a physical-source
return followed by an earned finite mark average, not a surrogate event law. -/
theorem original_joint_cdf (d : Unit → Bool) (f : Fin 0 → Bool)
    (a b : EvaporationClock (n+1)) :
    ((scheduleLaw (order:=physicalOrder)).push (fun x => decide
      (operationalCollapseTime (sampledSchedule x.1 x.2) ≤ a.val ∧
        classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f ≤ b.val))).mass true =
      unmarkedJointCDF (order:=physicalOrder) a b := by
  rw [original_joint_cdf_law d f a b]
  rw [bool_mass]
  simp only [decide_eq_true_eq]
  calc
    _ = eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C =>
        detects (actualMarked (.inl ()) C) (radiationSet (order:=physicalOrder) a) ∧
        localRank (actualMarked (.inl ()) C).1 (interiorSet (order:=physicalOrder) b) ≤ 1) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro C _
      dsimp only
      rw [actual_detects_iff,actual_local_hole_rank]
    _ = eventMass (FiniteLaw.uniform (MarkedLagrangian (EarlyWires Z)))
        (fun p => detects p (radiationSet (order:=physicalOrder) a) ∧
          localRank p.1 (interiorSet (order:=physicalOrder) b) ≤ 1) :=
      actual_marked_event (W:=EarlyWires Z) (.inl ())
        (fun p : MarkedLagrangian (EarlyWires Z) =>
          detects p (radiationSet (order:=physicalOrder) a) ∧
            localRank p.1 (interiorSet (order:=physicalOrder) b) ≤ 1)
    _ = unmarkedJointCDF (order:=physicalOrder) a b := by
      have h := marked_event_mean (W:=EarlyWires Z) (radiationSet (order:=physicalOrder) a)
        (fun K => localRank K (interiorSet (order:=physicalOrder) b) ≤ 1)
      refine h.trans ?_
      unfold unmarkedJointCDF
      apply congrArg (fun x : ℝ =>
        (Fintype.card (IsoSubspace (EarlyWires Z) (Fintype.card (EarlyWires Z))) : ℝ)⁻¹ * x)
      apply Finset.sum_congr rfl
      intro K _
      dsimp only
      by_cases hk : localRank K (interiorSet (order:=physicalOrder) b) ≤ 1
      all_goals first | rfl | simp [hk]

#print axioms withinEquiv
#print axioms within_finrank
#print axioms localRank_le
#print axioms detecting_mark_card
#print axioms marked_event_mean
#print axioms actual_detects_iff
#print axioms original_joint_cdf

end SixBirdsBH.Limits.OrderingJointFinite
