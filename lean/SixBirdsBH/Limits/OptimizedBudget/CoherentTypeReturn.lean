import SixBirdsBH.Limits.OptimizedBudget.CoherentPairVariance
import SixBirdsBH.Limits.OptimizedBudget.PairTypeFibers
import SixBirdsBH.Limits.OptimizedBudget.CoherentVarianceAlgebra

/-! The finite quantum upper bound for the ACTUAL parity-repaired type.
Target nonemptiness, support, projection energies, orbit sizes and all
joint-moment inputs are earned. Only finite size/clock hypotheses remain. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentTypeReturn
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open CoherentVarianceAlgebra

variable {W : Type*} [Fintype W] [DecidableEq W]

private theorem target_image_card (I : Finset W) (b : ℕ) :
    (PairType.pairSet I b).card=(PairType.target I b).card := by
  exact Finset.card_image_of_injective _ Subtype.val_injective

private theorem orbit_sizes (w : W) (hN : 3≤Fintype.card W) :
    (Fintype.card (AntiPair W) : ℝ)=antiSize (4^Fintype.card W) ∧
    (Fintype.card (DecoratedAntiPair W) : ℝ)=decoratedSize (4^Fintype.card W) ∧
    (Fintype.card (DecoratedAntiPairTwo W) : ℝ)=decoratedTwoSize (4^Fintype.card W) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hN
  have hv : 0<(4 : ℕ)^k := pow_pos (by decide) _
  have hd2 : (4^Fintype.card W/2 : ℕ)=32*4^k := by rw [hk,pow_add]; norm_num; omega
  have hd4 : (4^Fintype.card W/4 : ℕ)=16*4^k := by rw [hk,pow_add]; norm_num; omega
  have hd8 : (4^Fintype.card W/8 : ℕ)=8*4^k := by rw [hk,pow_add]; norm_num; omega
  have hp : 1≤(4 : ℕ)^Fintype.card W := Nat.one_le_pow _ _ (by decide)
  have hp4 : 1≤(4^Fintype.card W/4 : ℕ) := by rw [hd4]; omega
  have hp8 : 2≤(4^Fintype.card W/8 : ℕ) := by rw [hd8]; omega
  have ha : (Fintype.card (AntiPair W) : ℝ)=antiSize (4^Fintype.card W) := by
    rw [anti_pair_card, Nat.cast_mul,Nat.cast_sub hp,hd2]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,antiSize,hk,pow_add]
    norm_num
    <;> ring
  refine ⟨ha,?_,?_⟩
  · rw [decorated_anti_card w,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp,
      Nat.cast_sub hp4,hd2,hd4]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,decoratedSize,antiSize,hk,pow_add]
    norm_num
    <;> ring
  · rw [decorated_anti_two_card w,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_sub hp,Nat.cast_sub hp4,Nat.cast_sub hp8,hd2,hd4,hd8]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,decoratedTwoSize,antiSize,hk,pow_add]
    norm_num
    <;> ring

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Explicit clean finite envelope: every cardinality is of the constructed
target or one of its actual projections. No optimized-success field occurs. -/
def envelope (I : Finset (ClassicalWires D F Z)) (b : ℕ) : ℝ :=
  let q : ℝ := 4^Fintype.card (ClassicalWires D F Z)
  let R : ℝ := 2^Fintype.card Z
  let M : ℝ := (PairType.pairSet I b).card
  let P (a : Fin 3) : ℝ := (PairType.projectedImage I b a).card
  antiSize q/(R^2*M)+antiSize q*(R-1)/(R^2*(q/4-1))*(1/P 0+1/P 1+1/P 2)+
    (orbitFactor q-1)+orbitFactor q*(3*Real.sqrt q*(1/P 0+1/P 1+1/P 2)+6*q/M)

private theorem type_raw_le_envelope (I : Finset (ClassicalWires D F Z)) (b : ℕ)
    (hb : 15≤b) (hbh : b≤I.card) (hZ : 2≤Fintype.card Z) :
    (CoherentPairVariance.secondEnvelope (PairType.target I b)-
      (CoherentPairVariance.mean (PairType.target I b))^2)/
      (CoherentPairVariance.mean (PairType.target I b))^2≤envelope I b := by
  have hn : 3≤Fintype.card (ClassicalWires D F Z) := by
    have h := Finset.card_le_univ I
    omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<I.card by omega)
  have hs := orbit_sizes w hn
  have hR : (4 : ℕ)≤2^Fintype.card Z :=
    Nat.pow_le_pow_right (by decide : 1≤(2 : ℕ)) hZ
  have hq : 16<(4 : ℝ)^Fintype.card (ClassicalWires D F Z) := by
    have hq' : (64 : ℕ)≤4^Fintype.card (ClassicalWires D F Z) :=
      Nat.pow_le_pow_right (by decide : 1≤(4 : ℕ)) hn
    exact_mod_cast (lt_of_lt_of_le (by decide : (16 : ℕ)<64) hq')
  have hM : (0 : ℝ)<(PairType.pairSet I b).card := by
    exact_mod_cast Finset.card_pos.mpr ((PairType.target_nonempty I b hb hbh).image Subtype.val)
  have hP (a : Fin 3) : (0 : ℝ)<(PairType.projectedImage I b a).card := by
    apply Nat.cast_pos.mpr
    exact Finset.card_pos.mpr (((PairType.target_nonempty I b hb hbh).image Subtype.val).image _)
  have he (a : Fin 3) :
      PairWalsh.fiberEnergy (CoherentPairJoint.fullTarget (PairType.target I b)) a=
        ((PairType.pairSet I b).card : ℝ)^2/((PairType.projectedImage I b a).card : ℝ) :=
    PairType.fiber_energy_return I b hb hbh a
  have hraw : (CoherentPairVariance.secondEnvelope (PairType.target I b)-
      (CoherentPairVariance.mean (PairType.target I b))^2)/
      (CoherentPairVariance.mean (PairType.target I b))^2=
      rawEnvelope (4^Fintype.card (ClassicalWires D F Z)) (2^Fintype.card Z)
        ((PairType.pairSet I b).card : ℝ)
        (((PairType.pairSet I b).card : ℝ)^2/((PairType.projectedImage I b 0).card : ℝ))
        (((PairType.pairSet I b).card : ℝ)^2/((PairType.projectedImage I b 1).card : ℝ))
        (((PairType.pairSet I b).card : ℝ)^2/((PairType.projectedImage I b 2).card : ℝ)) := by
    unfold CoherentPairVariance.secondEnvelope CoherentPairVariance.mean
      CoherentPairVariance.walshNumerator rawEnvelope scalarSecond scalarMean rootSum
    simp only [he,hs.1,hs.2.1,hs.2.2,←target_image_card I b,binary_label_card,
      Nat.cast_mul,Nat.cast_sub (show 1≤2^Fintype.card Z by omega),
      Nat.cast_sub (show 2≤2^Fintype.card Z by omega),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    <;> ring
  rw [hraw]
  exact clean_no_hit_envelope _ _ _ _ _ _ hq (by exact_mod_cast hR) hM (hP 0) (hP 1) (hP 2)

variable [Unique D] {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

/-- Original positive-clock quantum budget bound with NO supplied target,
support, moment, projection-fiber or success-rate premise. -/
theorem original_type_failure_bound (d : D) (c : EvaporationClock (n+1))
    (hc : 0<c.val) (b : ℕ) (hb : 15≤b)
    (hbh : b≤(interiorSet (order:=order) c).card) (hZ : 2≤Fintype.card Z) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b<coherentBudget (sampledSchedule x.1 x.2) c)≤
      envelope (interiorSet (order:=order) c) b := by
  let I := interiorSet (order:=order) c
  change b≤I.card at hbh
  obtain ⟨w0,hw0,w1,hw1,w2,hw2,h01,h02,h12⟩ :=
    Finset.two_lt_card.mp (show 2<I.card by omega)
  exact (CoherentPairVariance.original_target_failure_bound w0 w1 w2 h01 h02 h12
    d c hc b (PairType.target I b) (PairType.target_nonempty I b hb hbh)
    (fun p hp=>(PairType.target_support I b hb hbh p hp).le)).trans
      (type_raw_le_envelope I b hb hbh hZ)

end SixBirdsBH.Limits.OptimizedBudget.CoherentTypeReturn
