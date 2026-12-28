import SixBirdsBH.Limits.OptimizedBudget.CoherentPairJoint
import SixBirdsBH.Limits.OptimizedBudget.DecoratedAntiPairTwo

/-! Rank-two joint hit bound for two ORIGINAL correction pairs under ONE
actual physical channel. Both radicals are recovered from the two targets.
The cross-Gram count and its 16-character bound are derived, not hypotheses. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentPairJointTwo
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Recovery.InputKernel.Witnesses
open CorrectionRanks CoherentPairJoint
variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem label_twice (v : BinaryLabel W) : v+v=0 := by
  apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _

def twoSecond (t : DecoratedAntiPairTwo W) : AntiPair W :=
  ⟨(t.val.1.val.1+t.val.2.1,t.val.1.val.2+t.val.2.2),by
    rcases t.property with ⟨ha,hb,hne,hab,hpa,hpb⟩
    have h21 := (pairing_symm t.val.2.1 t.val.1.val.2).trans hpa.2
    simp only [map_add,LinearMap.add_apply]
    rw [t.val.1.property,hpb.1,h21,hab]
    norm_num⟩

def twoTargets (t : DecoratedAntiPairTwo W) : AntiPair W × AntiPair W :=
  (t.val.1,twoSecond t)

private def twoRecover (pq : AntiPair W × AntiPair W) : BinaryLabel W × BinaryLabel W :=
  (pq.1.val.1+pq.2.val.1,pq.1.val.2+pq.2.val.2)

private theorem two_recover (t : DecoratedAntiPairTwo W) :
    twoRecover (twoTargets t)=t.val.2 := by
  apply Prod.ext <;> simp [twoRecover,twoTargets,twoSecond,←add_assoc,label_twice]

private theorem two_targets_injective : Function.Injective (twoTargets (W:=W)) := by
  intro t u h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun pq : AntiPair W × AntiPair W=>pq.1) h
  · simpa only [two_recover] using congrArg twoRecover h

private theorem two_cross (t : DecoratedAntiPairTwo W) :
    PairWalsh.CrossGram t.val.1.val (twoSecond t).val := by
  rcases t.property with ⟨ha,hb,hne,hab,hpa,hpb⟩
  have h21 := (pairing_symm t.val.1.val.2 t.val.1.val.1).trans t.val.1.property
  simp [PairWalsh.CrossGram,twoSecond,map_add,LinearMap.add_apply,
    pairing_self,t.val.1.property,h21,hpa.1,hpa.2,hpb.1,hpb.2]

private theorem cross_count_card (B : Finset (AntiPair W)) :
    (Fintype.card {pq : AntiPair W × AntiPair W // pq.1∈B ∧ pq.2∈B ∧
      PairWalsh.CrossGram pq.1.val pq.2.val} : ℝ)=PairWalsh.crossCount (fullTarget B) := by
  unfold PairWalsh.crossCount PairWalsh.pairSum fullTarget
  simp only [Finset.sum_image (fun p _ q _ h=>Subtype.val_injective h)]
  let e : {pq : AntiPair W × AntiPair W // pq.1∈B ∧ pq.2∈B ∧
      PairWalsh.CrossGram pq.1.val pq.2.val} ≃
      Σ p : B,{q : B // PairWalsh.CrossGram p.val.val q.val.val} :=
    { toFun := fun pq=>⟨⟨pq.val.1,pq.property.1⟩,
        ⟨⟨pq.val.2,pq.property.2.1⟩,pq.property.2.2⟩⟩
      invFun := fun pq=>⟨(pq.1.val,pq.2.val.val),pq.1.property,
        pq.2.val.property,pq.2.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  calc
    _ = ∑ p : B,∑ q : B,if PairWalsh.CrossGram p.val.val q.val.val then (1 : ℝ) else 0 := by
      rw [Fintype.card_congr e,Fintype.card_sigma]
      simp only [Fintype.card_subtype]
      push_cast
      simp only [Finset.card_filter,Nat.cast_sum,apply_ite,Nat.cast_one,Nat.cast_zero]
    _ = ∑ p : B,∑ q∈B,if PairWalsh.CrossGram p.val.val q.val then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_coe_sort B
        (fun q : AntiPair W=>if PairWalsh.CrossGram p.val.val q.val then (1 : ℝ) else 0)
    _ = _ := Finset.sum_coe_sort B (fun p : AntiPair W=>∑ q∈B,
      if PairWalsh.CrossGram p.val q.val then (1 : ℝ) else 0)

private def crossTargets (B : Finset (AntiPair W)) :=
  {pq : AntiPair W × AntiPair W // pq.1∈B ∧ pq.2∈B ∧
    PairWalsh.CrossGram pq.1.val pq.2.val}

private instance (B : Finset (AntiPair W)) : Fintype (crossTargets B) := by
  unfold crossTargets
  infer_instance

/-- The injection retains both entire target pairs and recovers the TWO
radicals by coordinate differences; no independent-image counting is used. -/
private theorem two_good_count (B : Finset (AntiPair W)) :
    (Fintype.card {t : DecoratedAntiPairTwo W // t.val.1∈B ∧ twoSecond t∈B} : ℝ)≤
      PairWalsh.crossCount (fullTarget B) := by
  let f : {t : DecoratedAntiPairTwo W // t.val.1∈B ∧ twoSecond t∈B} → crossTargets B :=
    fun t=>⟨twoTargets t.val,t.property.1,t.property.2,two_cross t.val⟩
  have hf : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    exact two_targets_injective (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective f hf
  have hr : (Fintype.card {t : DecoratedAntiPairTwo W // t.val.1∈B ∧ twoSecond t∈B} : ℝ)≤
      (Fintype.card (crossTargets B) : ℝ) := by exact_mod_cast hc
  exact hr.trans_eq (cross_count_card B)

private theorem two_second_action (C : PhysicalNormalizerChannel W) (t : DecoratedAntiPairTwo W) :
    twoSecond (decoratedAntiTwoAction C t)=antiAction C (twoSecond t) := by
  apply Subtype.ext
  simp [twoSecond,decoratedAntiTwoAction,antiAction,map_add]

private theorem two_joint_bound (c e f : W) (hce : c≠e) (hcf : c≠f) (hef : e≠f)
    (B : Finset (AntiPair W)) (t : DecoratedAntiPairTwo W) :
    eventMass uniformChannelLaw (fun C=>antiAction C t.val.1∈B ∧ antiAction C (twoSecond t)∈B)≤
      PairWalsh.crossCount (fullTarget B)/(Fintype.card (DecoratedAntiPairTwo W) : ℝ) := by
  have hp := eventMass_push uniformChannelLaw
    (fun C : PhysicalNormalizerChannel W=>decoratedAntiTwoAction C t)
    (fun u : DecoratedAntiPairTwo W=>u.val.1∈B ∧ twoSecond u∈B)
  change eventMass (decoratedAntiTwoLaw t) _ = _ at hp
  simp_rw [two_second_action] at hp
  change eventMass (decoratedAntiTwoLaw t) (fun u=>u.val.1∈B ∧ twoSecond u∈B)=
    eventMass uniformChannelLaw (fun C=>antiAction C t.val.1∈B ∧ antiAction C (twoSecond t)∈B) at hp
  rw [←hp,eventMass_constant _ _ _ (decoratedAntiTwoLaw_mass c e f hce hcf hef t),div_eq_mul_inv]
  simpa only [←Nat.card_eq_fintype_card] using
    mul_le_mul_of_nonneg_right (two_good_count B) (inv_nonneg.mpr
      (Nat.cast_nonneg (Fintype.card (DecoratedAntiPairTwo W))))

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

private theorem actual_two_source (d : D) (eta theta : CorrectionPair Z)
    (h : RankTwo (difference eta theta)) :
    ∃ t : DecoratedAntiPairTwo (ClassicalWires D F Z),
      t.val.1=correctedAntiPair (F:=F) d eta ∧ twoSecond t=correctedAntiPair (F:=F) d theta := by
  let p := correctedAntiPair (F:=F) d eta
  let q := correctedAntiPair (F:=F) d theta
  let delta := difference eta theta
  let a := blankCorrection (D:=D) (F:=F) delta.1
  let b := blankCorrection (D:=D) (F:=F) delta.2
  have hf := corrected_pair_radical_facts (F:=F) d eta theta
  change q.val.1=p.val.1+a ∧ q.val.2=p.val.2+b ∧
    labelPairing p.val.1 a=0 ∧ labelPairing p.val.2 a=0 ∧
    labelPairing p.val.1 b=0 ∧ labelPairing p.val.2 b=0 ∧ labelPairing a b=0 ∧
    (a≠0 ↔ delta.1≠0) ∧ (b≠0 ↔ delta.2≠0) ∧ (a≠b ↔ delta.1≠delta.2) at hf
  rcases hf with ⟨hx,hz,hxa,hza,hxb,hzb,hab,hna,hnb,hne⟩
  refine ⟨⟨(p,(a,b)),hna.mpr h.1,hnb.mpr h.2.1,hne.mpr h.2.2,hab,
    ⟨hxa,hza⟩,⟨hxb,hzb⟩⟩,rfl,?_⟩
  apply Subtype.ext
  exact Prod.ext hx.symm hz.symm

/-- Actual rank-two joint hit probability, via the physical FOUR-row orbit.
The ambient cross-Gram count may include dependent differences; this only
increases the upper bound and does not change actual orbit normalization. -/
theorem rank_two_joint_bound (c e f : ClassicalWires D F Z)
    (hce : c≠e) (hcf : c≠f) (hef : e≠f)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D) (eta theta : CorrectionPair Z)
    (h : RankTwo (difference eta theta)) :
    eventMass uniformChannelLaw (jointHit B d eta theta)≤
      PairWalsh.crossCount (fullTarget B)/
        (Fintype.card (DecoratedAntiPairTwo (ClassicalWires D F Z)) : ℝ) := by
  obtain ⟨t,hp,hq⟩ := actual_two_source (F:=F) d eta theta h
  have he := two_joint_bound c e f hce hcf hef B t
  simpa only [hp,hq,jointHit] using he

/-- The earned sixteen-character estimate, with actual three marginal fiber
energies and actual uniform-channel joint event. No Fourier bound is a field. -/
theorem rank_two_joint_walsh_bound (c e f : ClassicalWires D F Z)
    (hce : c≠e) (hcf : c≠f) (hef : e≠f)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D) (eta theta : CorrectionPair Z)
    (h : RankTwo (difference eta theta)) :
    eventMass uniformChannelLaw (jointHit B d eta theta)≤
      (((B.card : ℝ)^2+
        Real.sqrt (Fintype.card (BinaryLabel (ClassicalWires D F Z)) : ℝ)*
          (Real.sqrt (PairWalsh.fiberEnergy (fullTarget B) 0)+
           Real.sqrt (PairWalsh.fiberEnergy (fullTarget B) 1)+
           Real.sqrt (PairWalsh.fiberEnergy (fullTarget B) 2))^2+
        6*(Fintype.card (BinaryLabel (ClassicalWires D F Z)) : ℝ)*(B.card : ℝ))/16)/
        (Fintype.card (DecoratedAntiPairTwo (ClassicalWires D F Z)) : ℝ) := by
  apply (rank_two_joint_bound c e f hce hcf hef B d eta theta h).trans
  have hc : (fullTarget B).card=B.card := Finset.card_image_of_injective B Subtype.val_injective
  have hw := PairWalsh.cross_gram_count_bound (fullTarget B)
  rw [hc] at hw
  exact div_le_div_of_nonneg_right hw (Nat.cast_nonneg _)

end SixBirdsBH.Limits.OptimizedBudget.CoherentPairJointTwo
