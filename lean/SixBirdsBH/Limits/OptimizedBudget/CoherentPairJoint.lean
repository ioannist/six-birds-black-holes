import SixBirdsBH.Limits.OptimizedBudget.PairWalsh
import SixBirdsBH.Limits.OptimizedBudget.DecoratedAntiPair
import SixBirdsBH.Limits.OptimizedBudget.CorrectionRanks

/-! Joint hits of two ORIGINAL corrected diary pairs under ONE actual channel.
The three rank-one orientations are bounded by the ACTUAL marginal fiber
energies. The decorated sample space and its constant mass are earned by
physical Clifford synthesis; no independence or orbit premise is supplied. -/
noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentPairJoint
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Recovery.InputKernel.Witnesses
open CorrectionRanks
variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem label_twice (v : BinaryLabel W) : v+v=0 := by
  apply Prod.ext <;> funext w <;> exact CharTwo.add_self_eq_zero _

/-- The actual anti-pair target embedded in the full pair-label carrier. -/
def fullTarget (B : Finset (AntiPair W)) : Finset (PairBall.PairLabel W) := B.image Subtype.val

@[simp] theorem val_mem_fullTarget (B : Finset (AntiPair W)) (p : AntiPair W) :
    p.val ∈ fullTarget B ↔ p ∈ B := by
  simp only [fullTarget,Finset.mem_image]
  constructor
  · rintro ⟨q,hq,he⟩
    exact Subtype.val_injective he ▸ hq
  · intro hp
    exact ⟨p,hp,rfl⟩

/-- X-only, Z-only and diagonal changes preserve Z, X and X+Z respectively. -/
def sharedProjection (i : Fin 3) : Fin 3 := ![1,0,2] i

def oneSecond (i : Fin 3) (t : DecoratedAntiPair W) : AntiPair W :=
  ⟨![ (t.val.1.val.1+t.val.2,t.val.1.val.2),
      (t.val.1.val.1,t.val.1.val.2+t.val.2),
      (t.val.1.val.1+t.val.2,t.val.1.val.2+t.val.2)] i,by
    have hp := t.val.1.property
    have hx := t.property.2.1
    have hz := t.property.2.2
    have hux := (pairing_symm t.val.2 t.val.1.val.1).trans hx
    have huz := (pairing_symm t.val.2 t.val.1.val.2).trans hz
    fin_cases i <;> simp [map_add,LinearMap.add_apply,hp,hx,hz,hux,huz,pairing_self]⟩

def oneTargets (i : Fin 3) (t : DecoratedAntiPair W) : AntiPair W × AntiPair W :=
  (t.val.1,oneSecond i t)

private def oneRecover (i : Fin 3) (pq : AntiPair W × AntiPair W) : BinaryLabel W :=
  ![pq.1.val.1+pq.2.val.1,pq.1.val.2+pq.2.val.2,pq.1.val.1+pq.2.val.1] i

private theorem one_recover (i : Fin 3) (t : DecoratedAntiPair W) :
    oneRecover i (oneTargets i t)=t.val.2 := by
  fin_cases i <;>
    simp [oneRecover,oneTargets,oneSecond,←add_assoc,label_twice]

private theorem one_targets_injective (i : Fin 3) : Function.Injective (oneTargets (W:=W) i) := by
  intro t u h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun pq : AntiPair W × AntiPair W=>pq.1) h
  · simpa only [one_recover] using congrArg (oneRecover i) h

private theorem one_shared (i : Fin 3) (t : DecoratedAntiPair W) :
    PairWalsh.projection (sharedProjection i) t.val.1.val =
      PairWalsh.projection (sharedProjection i) (oneSecond i t).val := by
  fin_cases i
  · rfl
  · rfl
  · change t.val.1.val.1+t.val.1.val.2=
      (t.val.1.val.1+t.val.2)+(t.val.1.val.2+t.val.2)
    calc
      _=t.val.1.val.1+t.val.1.val.2+(t.val.2+t.val.2) := by rw [label_twice,add_zero]
      _=_ := by abel

/-- Finite fiber energy is literally the number of ordered target pairs
sharing that projection, including the diagonal. -/
private theorem fiber_energy_count (B : Finset (AntiPair W)) (a : Fin 3) :
    (Fintype.card {pq : AntiPair W × AntiPair W // pq.1∈B ∧ pq.2∈B ∧
      PairWalsh.projection a pq.1.val=PairWalsh.projection a pq.2.val} : ℝ)=
      PairWalsh.fiberEnergy (fullTarget B) a := by
  have he : PairWalsh.fiberEnergy (fullTarget B) a =
      ∑ p∈fullTarget B,∑ q∈fullTarget B,
        if PairWalsh.projection a p=PairWalsh.projection a q then (1 : ℝ) else 0 := by
    unfold PairWalsh.fiberEnergy PairWalsh.fiberCount
    calc
      _=(∑ p∈fullTarget B,∑ q∈fullTarget B,∑ x : BinaryLabel W,
          (if PairWalsh.projection a p=x then (1 : ℝ) else 0)*
          (if PairWalsh.projection a q=x then (1 : ℝ) else 0)) := by
        simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        exact Finset.sum_comm
      _=_ := by simp [ite_mul,mul_ite]
  rw [he]
  simp only [fullTarget,Finset.sum_image (fun p _ q _ h=>Subtype.val_injective h)]
  let e : {pq : AntiPair W × AntiPair W // pq.1∈B ∧ pq.2∈B ∧
      PairWalsh.projection a pq.1.val=PairWalsh.projection a pq.2.val} ≃
      Σ p : B,{q : B // PairWalsh.projection a p.val.val=PairWalsh.projection a q.val.val} :=
    { toFun := fun pq=>⟨⟨pq.val.1,pq.property.1⟩,
        ⟨⟨pq.val.2,pq.property.2.1⟩,pq.property.2.2⟩⟩
      invFun := fun pq=>⟨(pq.1.val,pq.2.val.val),pq.1.property,
        pq.2.val.property,pq.2.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  calc
    _ = ∑ p : B,∑ q : B,
        if PairWalsh.projection a p.val.val=PairWalsh.projection a q.val.val then (1 : ℝ) else 0 := by
      rw [Fintype.card_congr e,Fintype.card_sigma]
      simp only [Fintype.card_subtype]
      push_cast
      simp only [Finset.card_filter,Nat.cast_sum,apply_ite,Nat.cast_one,Nat.cast_zero]
    _ = ∑ p : B,∑ q∈B,
        if PairWalsh.projection a p.val.val=PairWalsh.projection a q.val then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_coe_sort B (fun q : AntiPair W=>
        if PairWalsh.projection a p.val.val=PairWalsh.projection a q.val then (1 : ℝ) else 0)
    _ = _ := Finset.sum_coe_sort B (fun p : AntiPair W=>∑ q∈B,
      if PairWalsh.projection a p.val=PairWalsh.projection a q.val then (1 : ℝ) else 0)

private def sharedTargets (B : Finset (AntiPair W)) (a : Fin 3) :=
  {pq : AntiPair W × AntiPair W // pq.1∈B ∧ pq.2∈B ∧
    PairWalsh.projection a pq.1.val=PairWalsh.projection a pq.2.val}

private instance (B : Finset (AntiPair W)) (a : Fin 3) : Fintype (sharedTargets B a) := by
  unfold sharedTargets
  infer_instance

/-- Actual decorated states inject into the two targets. The radical is
recovered from their changed coordinate, rather than counted independently. -/
private theorem one_good_count (B : Finset (AntiPair W)) (i : Fin 3) :
    (Fintype.card {t : DecoratedAntiPair W // t.val.1∈B ∧ oneSecond i t∈B} : ℝ)≤
      PairWalsh.fiberEnergy (fullTarget B) (sharedProjection i) := by
  let f : {t : DecoratedAntiPair W // t.val.1∈B ∧ oneSecond i t∈B} →
      sharedTargets B (sharedProjection i) := fun t=>
    ⟨oneTargets i t.val,t.property.1,t.property.2,one_shared i t.val⟩
  have hf : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    exact one_targets_injective i (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective f hf
  have hr : (Fintype.card {t : DecoratedAntiPair W // t.val.1∈B ∧ oneSecond i t∈B} : ℝ)≤
      (Fintype.card (sharedTargets B (sharedProjection i)) : ℝ) := by exact_mod_cast hc
  exact hr.trans_eq (fiber_energy_count B (sharedProjection i))

private theorem one_second_action (C : PhysicalNormalizerChannel W) (i : Fin 3)
    (t : DecoratedAntiPair W) :
    oneSecond i (decoratedAntiAction C t)=antiAction C (oneSecond i t) := by
  apply Subtype.ext
  fin_cases i <;> simp [oneSecond,decoratedAntiAction,antiAction,map_add]

/-- Uniformity here is the push of the actual physical channel law. -/
private theorem one_joint_bound (c e : W) (hce : c≠e) (B : Finset (AntiPair W))
    (i : Fin 3) (t : DecoratedAntiPair W) :
    eventMass uniformChannelLaw (fun C=>antiAction C t.val.1∈B ∧
      antiAction C (oneSecond i t)∈B)≤
      PairWalsh.fiberEnergy (fullTarget B) (sharedProjection i)/
        (Fintype.card (DecoratedAntiPair W) : ℝ) := by
  have hp := eventMass_push uniformChannelLaw
    (fun C : PhysicalNormalizerChannel W=>decoratedAntiAction C t)
    (fun u : DecoratedAntiPair W=>u.val.1∈B ∧ oneSecond i u∈B)
  change eventMass (decoratedAntiLaw t) _ = _ at hp
  simp_rw [one_second_action] at hp
  change eventMass (decoratedAntiLaw t) (fun u=>u.val.1∈B ∧ oneSecond i u∈B)=
    eventMass uniformChannelLaw (fun C=>antiAction C t.val.1∈B ∧
      antiAction C (oneSecond i t)∈B) at hp
  rw [←hp,eventMass_constant _ _ _ (decoratedAntiLaw_mass c e hce t),div_eq_mul_inv]
  simpa only [←Nat.card_eq_fintype_card] using
    mul_le_mul_of_nonneg_right (one_good_count B i) (inv_nonneg.mpr
      (Nat.cast_nonneg (Fintype.card (DecoratedAntiPair W))))

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Both corrected targets use the SAME physical channel, on the original
D/F/Z wires and original blank-only correction functions. -/
def jointHit (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D)
    (eta theta : CorrectionPair Z) (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) : Prop :=
  antiAction C (correctedAntiPair (F:=F) d eta)∈B ∧
    antiAction C (correctedAntiPair (F:=F) d theta)∈B

private def rankOneProperty (i : Fin 3) (delta : CorrectionPair Z) : Prop :=
  ![RankOneX delta,RankOneZ delta,RankOneDiagonal delta] i

/-- Existence is constructive from the actual pair/radical formulas. It has
no channel, image or target-membership premise. -/
private theorem actual_one_source (i : Fin 3) (d : D) (eta theta : CorrectionPair Z)
    (h : rankOneProperty i (difference eta theta)) :
    ∃ t : DecoratedAntiPair (ClassicalWires D F Z),
      t.val.1=correctedAntiPair (F:=F) d eta ∧ oneSecond i t=correctedAntiPair (F:=F) d theta := by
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
  fin_cases i
  · change RankOneX delta at h
    have hb : b=0 := by
      by_contra hn
      exact (hnb.mp hn) h.2
    refine ⟨⟨(p,a),hna.mpr h.1,hxa,hza⟩,rfl,?_⟩
    apply Subtype.ext
    exact Prod.ext hx.symm (by simpa [oneSecond,hb] using hz.symm)
  · change RankOneZ delta at h
    have ha : a=0 := by
      by_contra hn
      exact (hna.mp hn) h.1
    refine ⟨⟨(p,b),hnb.mpr h.2,hxb,hzb⟩,rfl,?_⟩
    apply Subtype.ext
    exact Prod.ext (by simpa [oneSecond,ha] using hx.symm) hz.symm
  · change RankOneDiagonal delta at h
    have hb : b=a := by simp only [b,a,h.2]
    refine ⟨⟨(p,a),hna.mpr h.1,hxa,hza⟩,rfl,?_⟩
    apply Subtype.ext
    exact Prod.ext hx.symm (by simpa [oneSecond,hb] using hz.symm)

private theorem actual_one_joint_bound (i : Fin 3)
    (c e : ClassicalWires D F Z) (hce : c≠e)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D) (eta theta : CorrectionPair Z)
    (h : rankOneProperty i (difference eta theta)) :
    eventMass uniformChannelLaw (jointHit B d eta theta)≤
      PairWalsh.fiberEnergy (fullTarget B) (sharedProjection i)/
        (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ) := by
  obtain ⟨t,hp,hq⟩ := actual_one_source (F:=F) i d eta theta h
  have he := one_joint_bound c e hce B i t
  simpa only [hp,hq,jointHit] using he

/-- X difference: the ACTUAL two targets share Z. -/
theorem rank_one_x_joint_bound (c e : ClassicalWires D F Z) (hce : c≠e)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D) (eta theta : CorrectionPair Z)
    (h : RankOneX (difference eta theta)) :
    eventMass uniformChannelLaw (jointHit B d eta theta)≤
      PairWalsh.fiberEnergy (fullTarget B) 1 /
        (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ) := by
  exact actual_one_joint_bound 0 c e hce B d eta theta h

/-- Z difference: the ACTUAL two targets share X. -/
theorem rank_one_z_joint_bound (c e : ClassicalWires D F Z) (hce : c≠e)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D) (eta theta : CorrectionPair Z)
    (h : RankOneZ (difference eta theta)) :
    eventMass uniformChannelLaw (jointHit B d eta theta)≤
      PairWalsh.fiberEnergy (fullTarget B) 0 /
        (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ) := by
  exact actual_one_joint_bound 1 c e hce B d eta theta h

/-- Diagonal difference: the ACTUAL two targets share X+Z. -/
theorem rank_one_diagonal_joint_bound (c e : ClassicalWires D F Z) (hce : c≠e)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (d : D) (eta theta : CorrectionPair Z)
    (h : RankOneDiagonal (difference eta theta)) :
    eventMass uniformChannelLaw (jointHit B d eta theta)≤
      PairWalsh.fiberEnergy (fullTarget B) 2 /
        (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ) := by
  exact actual_one_joint_bound 2 c e hce B d eta theta h

end SixBirdsBH.Limits.OptimizedBudget.CoherentPairJoint
