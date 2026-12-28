import SixBirdsBH.Limits.OrderingJointFinite
import SixBirdsBH.Limits.OrderingMarginalReturn

/-! Original strict ordering as an explicit finite crossing sum. The unique
first crossing and the SAME mark at its preceding cut are earned. This scalar
return does not replace the whole joint timing law in OrderingJointFinite. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Limits.OrderingStrictFinite
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingRank
open SixBirdsBH.Limits.OrderingSupport SixBirdsBH.Limits.OrderingMark
open SixBirdsBH.Limits.OrderingIsotropic SixBirdsBH.Limits.OrderingMarkedLaw
open SixBirdsBH.Limits.OrderingEvents SixBirdsBH.Limits.OrderingJointFinite
open SixBirdsBH.Limits.OrderingHistory SixBirdsBH.Limits.OrderingMarginalReturn
open SixBirdsBH.Limits.OrderingCutDistribution

variable {W : Type*} [Fintype W] [DecidableEq W]

private instance markedNonempty [Nonempty W] : Nonempty (MarkedLagrangian W) :=
  ⟨sourceMarked (Classical.choice (inferInstance : Nonempty W))⟩

theorem unmarked_mean [Nonempty W] (w : W) (B : IsoSubspace W (Fintype.card W)→Prop) :
    eventMass (FiniteLaw.uniform (MarkedLagrangian W)) (fun p=>B p.1)=
      (Fintype.card (IsoSubspace W (Fintype.card W)) : ℝ)⁻¹*
        ∑K : IsoSubspace W (Fintype.card W),if B K then 1 else 0 := by
  have hfull : supportedOn (Finset.univ : Finset W) = ⊤ := by
    ext v
    simp [supportedOn,zeroOn]
  have hr (K : IsoSubspace W (Fintype.card W)) :
      localRank K Finset.univ = Fintype.card W := by
    rw [localRank,hfull,inf_top_eq,K.property.1]
  have hd (p : MarkedLagrangian W) : detects p Finset.univ := by
    intro hz
    apply p.2.property
    ext x
    have hx : x ∈ within p.1 Finset.univ := by
      change x.val ∈ supportedOn (Finset.univ : Finset W)
      rw [hfull]
      trivial
    exact congrArg (fun g : within p.1 Finset.univ →ₗ[ZMod 2] ZMod 2 => g ⟨x,hx⟩) hz
  have hN : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w⟩
  have hn : (2 : ℝ)^Fintype.card W - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num) hN.ne'))
  have hg : markGain (Fintype.card W) (Fintype.card W) = 1 := by
    simp only [markGain,Nat.sub_self,pow_zero,div_self hn]
  have h := marked_event_mean (W:=W) (Finset.univ : Finset W) B
  have he (p : MarkedLagrangian W) : detects p Finset.univ ∧ B p.1 ↔ B p.1 :=
    and_iff_right (hd p)
  simpa only [he,hr,hg] using h

theorem constant_mark_factor (w : W) (A : Finset W)
    (B : IsoSubspace W (Fintype.card W)→Prop) (r : ℕ)
    (hr : ∀K,B K→localRank K A=r) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>
      detects (actualMarked w C) A ∧ B (actualMarked w C).1)=
      markGain (Fintype.card W) r*
        eventMass (uniformChannelLaw (W:=W)) (fun C=>B (actualMarked w C).1) := by
  letI : Nonempty W := ⟨w⟩
  letI : Nonempty (MarkedLagrangian W) := ⟨sourceMarked w⟩
  rw [←eventMass_push uniformChannelLaw (actualMarked w) (fun p=>detects p A ∧B p.1),
    actualMarked_uniform,marked_event_mean]
  rw [←eventMass_push uniformChannelLaw (actualMarked w) (fun p=>B p.1),actualMarked_uniform,
    unmarked_mean w]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro K _
  by_cases hb:B K
  · simp [hb,hr K hb,mul_comm,mul_left_comm]
  · simp [hb]

variable {n : ℕ} (order : W ≃ Fin (n+1))

private theorem terminal_rank (C : PhysicalNormalizerChannel W) : holeRank order C (n+1)=0 := by
  rw [holeRank_eq_finrank_intersection C (⟨n+1,by omega⟩ : EvaporationClock (n+1))]
  have hi : interiorSet (order:=order) (⟨n+1,by omega⟩ : EvaporationClock (n+1))=∅ := by
    ext w
    constructor
    · intro hw
      exact False.elim (not_le_of_gt (order w).isLt (Finset.mem_filter.mp hw).2)
    · intro hw
      exact False.elim (Finset.notMem_empty w hw)
  have hs : supportedOn (∅ : Finset W)=⊥ := by
    ext v
    constructor
    · intro hv
      apply Prod.ext <;> funext w
      · exact (hv w (by simp)).1
      · exact (hv w (by simp)).2
    · intro hv
      have he : v=0 := hv
      rw [he]
      exact Submodule.zero_mem _
  rw [hi,hs,inf_bot_eq,finrank_bot]

private theorem crossing_exists (C : PhysicalNormalizerChannel W) :
    ∃ k : ℕ, k ≤ n+1 ∧ holeRank order C k ≤ 1 :=
  ⟨n+1,le_rfl,by rw [terminal_rank]; omega⟩

private def firstCross (C : PhysicalNormalizerChannel W) : ℕ :=
  Nat.find (crossing_exists order C)

private theorem firstCross_spec (C : PhysicalNormalizerChannel W) :
    firstCross order C ≤ n+1 ∧ holeRank order C (firstCross order C) ≤ 1 :=
  Nat.find_spec (crossing_exists order C)

private theorem before_firstCross (C : PhysicalNormalizerChannel W) (c : ℕ)
    (hc : c < firstCross order C) : 1 < holeRank order C c := by
  have hb := (firstCross_spec order C).1
  by_contra hn
  have hle : firstCross order C ≤ c := Nat.find_min' (crossing_exists order C)
    ⟨by omega,by omega⟩
  omega

def crossing (C : PhysicalNormalizerChannel W) (c : Fin (n+1)) : Prop :=
  1<holeRank order C c.val ∧ holeRank order C (c.val+1)≤1

private theorem crossing_eq_first (C : PhysicalNormalizerChannel W) (c : Fin (n+1))
    (hc : crossing order C c) : c.val+1=firstCross order C := by
  have hf := firstCross_spec order C
  have hle : firstCross order C≤c.val+1 := Nat.find_min' (crossing_exists order C) ⟨by omega,hc.2⟩
  have hgt : c.val<firstCross order C := by
    have hc1 : 1 < holeRank order C c.val := hc.1
    by_contra hn
    have hfc : firstCross order C ≤ c.val := Nat.le_of_not_gt hn
    have hm := holeRank_antitone (order:=order) C
      ⟨firstCross order C,by omega⟩ ⟨c.val,by omega⟩ hfc
    change holeRank order C c.val ≤ holeRank order C (firstCross order C) at hm
    omega
  omega

private theorem crossing_unique (C : PhysicalNormalizerChannel W) (a b : Fin (n+1))
    (ha : crossing order C a) (hb : crossing order C b) : a=b := by
  have h := crossing_eq_first order C a ha
  have h' := crossing_eq_first order C b hb
  apply Fin.ext
  omega

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {physicalOrder : EarlyWires Z ≃ Fin (n+1)}

private theorem detects_mono (C : PhysicalNormalizerChannel (EarlyWires Z))
    (a b : EvaporationClock (n+1)) (hab : a.val≤b.val)
    (ha : radiationFunctional (order:=physicalOrder) C a≠0) :
    radiationFunctional (order:=physicalOrder) C b≠0 := by
  intro hb
  apply ha
  ext v
  have hv : v.val∈supportedOn (radiationSet (order:=physicalOrder) b) := by
    intro w hw
    apply v.property.2 w
    apply Finset.mem_compl.mpr
    intro ha
    apply Finset.mem_compl.mp hw
    simp only [radiationSet,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
    omega
  let u : ↥(transportedZ C ⊓ supportedOn (radiationSet (order:=physicalOrder) b)) :=
    ⟨v.val,v.property.1,hv⟩
  exact congrArg (fun f=>f u) hb

def strictEvent (C : PhysicalNormalizerChannel (EarlyWires Z)) : Prop :=
  ∃c : EvaporationClock (n+1),radiationFunctional (order:=physicalOrder) C c≠0 ∧
    1<holeRank physicalOrder C c.val

def detectedCrossing (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : Fin (n+1)) : Prop :=
  radiationFunctional (order:=physicalOrder) C ⟨c.val,by omega⟩≠0 ∧ crossing physicalOrder C c

/-- BOTH directions: earlier detection before saturation is equivalent to
detection at the unique preceding cut of the first rank crossing. -/
theorem strict_event_iff_crossing (C : PhysicalNormalizerChannel (EarlyWires Z)) :
    strictEvent (physicalOrder:=physicalOrder) C ↔ ∃c : Fin (n+1),detectedCrossing (physicalOrder:=physicalOrder) C c := by
  constructor
  · rintro ⟨a,ha,hd⟩
    have hf := firstCross_spec physicalOrder C
    have hlt : a.val<firstCross physicalOrder C := by
      by_contra hn
      have hfc : firstCross physicalOrder C ≤ a.val := Nat.le_of_not_gt hn
      have hm := holeRank_antitone (order:=physicalOrder) C
        ⟨firstCross physicalOrder C,by omega⟩ a hfc
      change holeRank physicalOrder C a.val ≤ holeRank physicalOrder C (firstCross physicalOrder C) at hm
      omega
    let c : Fin (n+1) := ⟨firstCross physicalOrder C-1,by omega⟩
    have hnext : c.val+1=firstCross physicalOrder C := by dsimp [c]; omega
    refine ⟨c,detects_mono C a ⟨c.val,by omega⟩ (by dsimp [c]; omega) ha,?_,?_⟩
    · exact before_firstCross physicalOrder C c.val (by omega)
    · rw [hnext]
      exact hf.2
  · rintro ⟨c,hr,hd,hnext⟩
    exact ⟨⟨c.val,by omega⟩,hr,hd⟩

private theorem strict_mass_partition :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (strictEvent (physicalOrder:=physicalOrder))=
      ∑c : Fin (n+1),eventMass uniformChannelLaw (fun C=>detectedCrossing (physicalOrder:=physicalOrder) C c) := by
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  dsimp only
  by_cases hs:strictEvent (physicalOrder:=physicalOrder) C
  · obtain ⟨c,hc⟩ := (strict_event_iff_crossing (physicalOrder:=physicalOrder) C).mp hs
    rw [if_pos hs]
    symm
    calc
      _ = (if detectedCrossing (physicalOrder:=physicalOrder) C c then uniformChannelLaw.mass C else 0) := by
        apply Finset.sum_eq_single c
        · intro b _ hbc
          have hn : ¬detectedCrossing (physicalOrder:=physicalOrder) C b := by
            intro hb
            exact hbc (crossing_unique physicalOrder C b c hb.2 hc.2)
          simp [hn]
        · simp
      _ = _ := by rw [if_pos hc]
  · have hn (c : Fin (n+1)) : ¬detectedCrossing (physicalOrder:=physicalOrder) C c := by
      intro hc
      exact hs ((strict_event_iff_crossing (physicalOrder:=physicalOrder) C).mpr ⟨c,hc⟩)
    simp [hs,hn]

private theorem radiation_rank_from_hole {V : Type*} [Fintype V] [DecidableEq V]
    (order : V ≃ Fin (n+1)) (C : PhysicalNormalizerChannel V) (c : EvaporationClock (n+1)) :
    radiationRank order C c.val=2*c.val+holeRank order C c.val-(n+1) := by
  have h := signedDeficit_eq_holeRank order C c.val (by omega)
  unfold signedDeficit at h
  omega

private def exitAt (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : Fin (n+1)) (d : ℕ) : Prop :=
  holeRank physicalOrder C c.val=d ∧ holeRank physicalOrder C (c.val+1)≤1

private theorem mark_exit_factor (c : Fin (n+1)) (d : ℕ) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
      radiationFunctional (order:=physicalOrder) C ⟨c.val,by omega⟩≠0 ∧ exitAt (physicalOrder:=physicalOrder) C c d)=
      markGain (n+1) (2*c.val+d-(n+1))*eventMass uniformChannelLaw (fun C=>exitAt (physicalOrder:=physicalOrder) C c d) := by
  let a : EvaporationClock (n+1) := ⟨c.val,by omega⟩
  let b : EvaporationClock (n+1) := ⟨c.val+1,by omega⟩
  let B : IsoSubspace (EarlyWires Z) (Fintype.card (EarlyWires Z))→Prop := fun K=>
    localRank K (interiorSet (order:=physicalOrder) a)=d ∧
    localRank K (interiorSet (order:=physicalOrder) b)≤1 ∧
    localRank K (radiationSet (order:=physicalOrder) a)=2*c.val+d-(n+1)
  have hr (K) (h:B K) : localRank K (radiationSet (order:=physicalOrder) a)=
      2*c.val+d-(n+1) := h.2.2
  have hb (C : PhysicalNormalizerChannel (EarlyWires Z)) : B (actualMarked (.inl ()) C).1 ↔exitAt (physicalOrder:=physicalOrder) C c d := by
    have hh : localRank (actualMarked (.inl ()) C).1 (interiorSet (order:=physicalOrder) a)=
        holeRank physicalOrder C a.val := (holeRank_eq_finrank_intersection C a).symm
    have hh' : localRank (actualMarked (.inl ()) C).1 (interiorSet (order:=physicalOrder) b)=
        holeRank physicalOrder C b.val := (holeRank_eq_finrank_intersection C b).symm
    have hx : localRank (actualMarked (.inl ()) C).1 (radiationSet (order:=physicalOrder) a)=
        radiationRank physicalOrder C a.val := (radiationRank_eq_finrank_intersection C a).symm
    dsimp only [B,exitAt]
    rw [hh,hh',hx]
    constructor
    · intro h; exact ⟨h.1,h.2.1⟩
    · intro h
      refine ⟨h.1,h.2,?_⟩
      simpa only [a,h.1] using radiation_rank_from_hole physicalOrder C a
  have h := constant_mark_factor (.inl () : EarlyWires Z)
    (radiationSet (order:=physicalOrder) a) B (2*c.val+d-(n+1)) hr
  simp_rw [actual_detects_iff,hb] at h
  have hN : Fintype.card (EarlyWires Z)=n+1 :=
    (Fintype.card_congr physicalOrder).trans (Fintype.card_fin _)
  rw [hN] at h
  exact h

private def wire (c : Fin (n+1)) : ↥(interiorSet (order:=physicalOrder) ⟨c.val,by omega⟩) :=
  ⟨physicalOrder.symm c,by simp [interiorSet]⟩

private theorem erase_wire (c : Fin (n+1)) :
    (interiorSet (order:=physicalOrder) ⟨c.val,by omega⟩).erase (wire (physicalOrder:=physicalOrder) c).val=
      interiorSet (order:=physicalOrder) ⟨c.val+1,by omega⟩ := by
  ext v
  have he : v=physicalOrder.symm c ↔ (physicalOrder v).val=c.val := by
    constructor
    · intro h; subst v; simp
    · intro h; apply physicalOrder.injective; apply Fin.ext
      simpa only [Equiv.apply_symm_apply] using h
  simp only [interiorSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,wire]
  simp only [ne_eq,he]
  omega

private theorem step_atom (c : Fin (n+1)) (d : ℕ) (j : Fin 3) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>
      holeRank physicalOrder C c.val=d ∧holeRank physicalOrder C (c.val+1)+j.val=d)=
      transitionProbability (n+1-c.val) d j.val*cutMass (n+1) c.val d := by
  have h := invariant_history_transition
    (interiorSet (order:=physicalOrder) ⟨c.val,by omega⟩) (wire (physicalOrder:=physicalOrder) c)
    (fun _=>True) (fun _ _=>Iff.rfl) d j.val
  rw [interiorSet_card,erase_wire] at h
  have hd (C : PhysicalNormalizerChannel (EarlyWires Z)) (a : EvaporationClock (n+1)) :
      cutDimension (interiorSet (order:=physicalOrder) a) C=holeRank physicalOrder C a.val :=
    (holeRank_eq_finrank_intersection C a).symm
  simp only [hd,true_and] at h
  rw [←cutRankMass,actual_cut_rank_mass physicalOrder c.val (by omega)] at h
  exact h

private theorem exit_two_mass (c : Fin (n+1)) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>exitAt (physicalOrder:=physicalOrder) C c 2)=
      cutMass (n+1) c.val 2*(1-p0 (n+1-c.val) 2) := by
  have h0 := step_atom (physicalOrder:=physicalOrder) c 2 (0 : Fin 3)
  simp only [Fin.val_zero,Nat.add_zero,transitionProbability,if_true] at h0
  have hp : eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>exitAt (physicalOrder:=physicalOrder) C c 2)+
      eventMass uniformChannelLaw (fun C=>holeRank physicalOrder C c.val=2 ∧
        holeRank physicalOrder C (c.val+1)=2)=cutRankMass physicalOrder c.val 2 := by
    unfold eventMass cutRankMass
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    have hl := hole_rank_one_step physicalOrder c.val c.isLt C
    by_cases hh:holeRank physicalOrder C c.val=2
    · by_cases hn:holeRank physicalOrder C (c.val+1)=2
      · simp [exitAt,hh,hn]
      · have hn' : holeRank physicalOrder C (c.val+1)≤1 := by omega
        simp [exitAt,hh,hn,hn']
    · simp [exitAt,hh]
  rw [actual_cut_rank_mass physicalOrder c.val (by omega),h0] at hp
  nlinarith

private theorem exit_three_mass (c : Fin (n+1)) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>exitAt (physicalOrder:=physicalOrder) C c 3)=
      cutMass (n+1) c.val 3*p2 (n+1-c.val) 3 := by
  have h := step_atom (physicalOrder:=physicalOrder) c 3 (2 : Fin 3)
  have he (C : PhysicalNormalizerChannel (EarlyWires Z)) :
      exitAt (physicalOrder:=physicalOrder) C c 3 ↔ holeRank physicalOrder C c.val=3 ∧holeRank physicalOrder C (c.val+1)+2=3 := by
    have hl := hole_rank_one_step physicalOrder c.val c.isLt C
    unfold exitAt
    omega
  simp only [show (2 : Fin 3).val=2 from rfl,transitionProbability] at h
  norm_num only [show ¬(2 : ℕ)=0 by decide,show ¬(2 : ℕ)=1 by decide,if_false,if_true] at h
  simp_rw [he]
  exact h.trans (mul_comm _ _)

private theorem crossing_mass_split (c : Fin (n+1)) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>detectedCrossing (physicalOrder:=physicalOrder) C c)=
      eventMass uniformChannelLaw (fun C=>radiationFunctional (order:=physicalOrder) C
        ⟨c.val,by omega⟩≠0 ∧exitAt (physicalOrder:=physicalOrder) C c 2)+
      eventMass uniformChannelLaw (fun C=>radiationFunctional (order:=physicalOrder) C
        ⟨c.val,by omega⟩≠0 ∧exitAt (physicalOrder:=physicalOrder) C c 3) := by
  unfold eventMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C _
  have hl := hole_rank_one_step physicalOrder c.val c.isLt C
  by_cases hh:holeRank physicalOrder C c.val=2
  · simp [detectedCrossing,crossing,exitAt,hh]
  by_cases hh':holeRank physicalOrder C c.val=3
  · simp [detectedCrossing,crossing,exitAt,hh',hh]
  have hn : ¬(1<holeRank physicalOrder C c.val ∧holeRank physicalOrder C (c.val+1)≤1) := by omega
  simp [detectedCrossing,crossing,exitAt,hh,hh',hn]

/-- Infeasible terms are omitted BEFORE evaluation of the rank mark. -/
def finiteStrictTerm (N c : ℕ) : ℝ :=
  (if feasible N c 2 then cutMass N c 2*(1-p0 (N-c) 2)*markGain N (2*c+2-N) else 0)+
  (if feasible N c 3 then cutMass N c 3*p2 (N-c) 3*markGain N (2*c+3-N) else 0)

private theorem crossing_mass (c : Fin (n+1)) :
    eventMass (uniformChannelLaw (W:=EarlyWires Z)) (fun C=>detectedCrossing (physicalOrder:=physicalOrder) C c)=
      finiteStrictTerm (n+1) c.val := by
  rw [crossing_mass_split,mark_exit_factor,mark_exit_factor,exit_two_mass,exit_three_mass]
  unfold finiteStrictTerm
  by_cases h2:feasible (n+1) c.val 2 <;> by_cases h3:feasible (n+1) c.val 3
  · simp only [if_pos h2,if_pos h3]; ring
  · have hz : cutMass (n+1) c.val 3=0 := by simp only [cutMass,if_neg h3]
    simp only [if_pos h2,if_neg h3,hz,mul_zero,zero_mul,add_zero]; ring
  · have hz : cutMass (n+1) c.val 2=0 := by simp only [cutMass,if_neg h2]
    simp only [if_neg h2,if_pos h3,hz,mul_zero,zero_mul,zero_add]; ring
  · have hz2 : cutMass (n+1) c.val 2=0 := by simp only [cutMass,if_neg h2]
    have hz3 : cutMass (n+1) c.val 3=0 := by simp only [cutMass,if_neg h3]
    simp only [if_neg h2,if_neg h3,hz2,hz3,mul_zero,zero_mul,add_zero]

private theorem bool_mass {T : Type*} [Fintype T] (mu : FiniteLaw T) (f : T → Bool) :
    (mu.push f).mass true = eventMass mu (fun x => f x = true) := by
  unfold FiniteLaw.push eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = true <;> simp [hx]

/-- ORIGINAL strict ordering probability, the exact finite d=2/3 crossing
sum. The source remains the original operational collapse and saturation
minima, with both inputs and every cut under the SAME retained schedule. -/
theorem original_strict_order_probability (d : Unit→Bool) (f : Fin 0→Bool) :
    ((scheduleLaw (order:=physicalOrder)).push (fun x=>decide
      (operationalCollapseTime (sampledSchedule x.1 x.2)<
        classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f))).mass true=
      ∑c : Fin (n+1),finiteStrictTerm (n+1) c.val := by
  rw [original_strict_order_law d f]
  rw [bool_mass]
  simp only [decide_eq_true_eq]
  change eventMass uniformChannelLaw (strictEvent (physicalOrder:=physicalOrder)) = _
  rw [strict_mass_partition]
  apply Finset.sum_congr rfl
  intro c _
  exact crossing_mass (physicalOrder:=physicalOrder) c

#print axioms unmarked_mean
#print axioms constant_mark_factor
#print axioms strict_event_iff_crossing
#print axioms original_strict_order_probability

end SixBirdsBH.Limits.OrderingStrictFinite
