import SixBirdsBH.Limits.OptimizedBudget.CoherentPairCount
import SixBirdsBH.Limits.OptimizedBudget.CoherentPairJointTwo
import SixBirdsBH.Limits.EarlyClassical.Return

/-! Earned finite coherent no-hit bounds under ONE actual physical channel.
Every rank-specific joint estimate is discharged by its actual decorated
orbit and weighted Walsh theorem. The final return uses the current prefix
of the original retained schedule and an independently supported target. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentPairVariance
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open CorrectionRanks CoherentPairJoint CoherentPairJointTwo
variable {W : Type*} [Fintype W] [DecidableEq W]

def walshNumerator (B : Finset (AntiPair W)) : ℝ :=
  (B.card : ℝ)^2+Real.sqrt (Fintype.card (BinaryLabel W) : ℝ)*
    (Real.sqrt (PairWalsh.fiberEnergy (fullTarget B) 0)+
     Real.sqrt (PairWalsh.fiberEnergy (fullTarget B) 1)+
     Real.sqrt (PairWalsh.fiberEnergy (fullTarget B) 2))^2+
    6*(Fintype.card (BinaryLabel W) : ℝ)*(B.card : ℝ)

private theorem fiber_nonneg (B : Finset (AntiPair W)) (i : Fin 3) :
    0≤PairWalsh.fiberEnergy (fullTarget B) i :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

private theorem walsh_numerator_nonneg (B : Finset (AntiPair W)) :
    0≤walshNumerator B := by unfold walshNumerator; positivity

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def mean (B : Finset (AntiPair (ClassicalWires D F Z))) : ℝ :=
  ((2^Fintype.card Z : ℕ) : ℝ)^2*(B.card : ℝ)/
    (Fintype.card (AntiPair (ClassicalWires D F Z)) : ℝ)

def secondEnvelope (B : Finset (AntiPair (ClassicalWires D F Z))) : ℝ :=
  ((2^Fintype.card Z : ℕ) : ℝ)^2*
    ((B.card : ℝ)/(Fintype.card (AntiPair (ClassicalWires D F Z)) : ℝ)+
      ((2^Fintype.card Z-1 : ℕ) : ℝ)*
        (PairWalsh.fiberEnergy (fullTarget B) 1 /
          (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ)+
         PairWalsh.fiberEnergy (fullTarget B) 0 /
          (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ)+
         PairWalsh.fiberEnergy (fullTarget B) 2 /
          (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ))+
      (((2^Fintype.card Z-1)*(2^Fintype.card Z-2) : ℕ) : ℝ)*
        ((walshNumerator B/16)/
          (Fintype.card (DecoratedAntiPairTwo (ClassicalWires D F Z)) : ℝ)))

/-- No joint-moment premise: all three rank-one and the rank-two bounds are
the previously constructed actual physical-channel orbit returns. -/
theorem count_second_upper (w0 w1 w2 : ClassicalWires D F Z)
    (hw01 : w0≠w1) (hw02 : w0≠w2) (hw12 : w1≠w2)
    (d : D) (B : Finset (AntiPair (ClassicalWires D F Z))) :
    (∑ C : PhysicalNormalizerChannel (ClassicalWires D F Z),
      uniformChannelLaw.mass C*(CoherentPairCount.count d B C)^2)≤secondEnvelope B := by
  have h := CoherentPairCount.event_count_second_le_by_rank uniformChannelLaw
    (fun C (eta : CorrectionPair Z)=>antiAction C (correctedAntiPair d eta)∈B)
    ((B.card : ℝ)/(Fintype.card (AntiPair (ClassicalWires D F Z)) : ℝ))
    (PairWalsh.fiberEnergy (fullTarget B) 1 /
      (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ))
    (PairWalsh.fiberEnergy (fullTarget B) 0 /
      (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ))
    (PairWalsh.fiberEnergy (fullTarget B) 2 /
      (Fintype.card (DecoratedAntiPair (ClassicalWires D F Z)) : ℝ))
    ((walshNumerator B/16)/
      (Fintype.card (DecoratedAntiPairTwo (ClassicalWires D F Z)) : ℝ))
    (fun eta=>CoherentPairCount.anti_target_probability w0 (correctedAntiPair d eta) B)
    (div_nonneg (fiber_nonneg B 1) (Nat.cast_nonneg _))
    (div_nonneg (fiber_nonneg B 0) (Nat.cast_nonneg _))
    (div_nonneg (fiber_nonneg B 2) (Nat.cast_nonneg _))
    (div_nonneg (div_nonneg (walsh_numerator_nonneg B) (by norm_num)) (Nat.cast_nonneg _))
    (fun eta theta h=>rank_one_x_joint_bound w0 w1 hw01 B d eta theta h)
    (fun eta theta h=>rank_one_z_joint_bound w0 w1 hw01 B d eta theta h)
    (fun eta theta h=>rank_one_diagonal_joint_bound w0 w1 hw01 B d eta theta h)
    (fun eta theta h=>rank_two_joint_walsh_bound w0 w1 w2 hw01 hw02 hw12 B d eta theta h)
  have hi : Fintype.card (CorrectionPair Z)=(2^Fintype.card Z)^2 := by
    simp only [CorrectionPair,Fintype.card_prod,Correction,Fintype.card_fun,ZMod.card,pow_two]
  simpa only [CoherentPairCount.count,secondEnvelope,walshNumerator,hi,Nat.cast_pow] using h

theorem mean_pos (d : D) (B : Finset (AntiPair (ClassicalWires D F Z)))
    (hb : B.Nonempty) : 0 < mean B := by
  letI : Nonempty (AntiPair (ClassicalWires D F Z)) := ⟨correctedAntiPair d (0,0)⟩
  have hA : (0 : ℝ)<Fintype.card (AntiPair (ClassicalWires D F Z)) := by
    exact_mod_cast Fintype.card_pos
  have hB : (0 : ℝ)<B.card := by exact_mod_cast Finset.card_pos.mpr hb
  unfold mean
  exact div_pos (mul_pos (sq_pos_of_pos (by positivity)) hB) hA

/-- The actual no-correction event has a finite variance envelope. Neither
the second moment nor this tail inequality is supplied as an input. -/
theorem no_hit_bound (w0 w1 w2 : ClassicalWires D F Z)
    (hw01 : w0≠w1) (hw02 : w0≠w2) (hw12 : w1≠w2)
    (d : D) (B : Finset (AntiPair (ClassicalWires D F Z))) (hb : B.Nonempty) :
    eventMass uniformChannelLaw (fun C=>CoherentPairCount.count d B C=0)≤
      (secondEnvelope B-(mean B)^2)/(mean B)^2 := by
  have hm : (∑ C : PhysicalNormalizerChannel (ClassicalWires D F Z),
      uniformChannelLaw.mass C*CoherentPairCount.count d B C)=mean B :=
    CoherentPairCount.count_mean d B
  have hz := zero_event_variance_bound uniformChannelLaw (CoherentPairCount.count d B)
    (mean B) (mean_pos d B hb) hm
  have hs := count_second_upper w0 w1 w2 hw01 hw02 hw12 d B
  exact hz.trans (div_le_div_of_nonneg_right (sub_le_sub_right hs _) (sq_nonneg _))

variable [Unique D] {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

/-- Return to the ACTUAL original budget. Support inclusion is a finite
target applicability condition, independently earned by the repaired type
construction; the original law and current prefix are unchanged. -/
theorem original_target_failure_bound (w0 w1 w2 : ClassicalWires D F Z)
    (hw01 : w0≠w1) (hw02 : w0≠w2) (hw12 : w1≠w2)
    (d : D) (c : EvaporationClock (n+1)) (hc : 0<c.val) (b : ℕ)
    (B : Finset (AntiPair (ClassicalWires D F Z))) (hb : B.Nonempty)
    (hB : ∀p∈B,(PairBall.unionSupport (interiorSet (order:=order) c) p.val).card≤b) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b<coherentBudget (sampledSchedule x.1 x.2) c)≤
        (secondEnvelope B-(mean B)^2)/(mean B)^2 := by
  have hm : eventMass (scheduleLaw (order:=order))
      (fun x=>b<coherentBudget (sampledSchedule x.1 x.2) c)≤
      eventMass (scheduleLaw (order:=order))
        (fun x=>CoherentPairCount.count d B (prefixChannel x.1 x.2 c)=0) := by
    apply eventMass_mono
    intro x hx
    have hno (eta : CorrectionPair Z) :
        antiAction (prefixChannel x.1 x.2 c) (correctedAntiPair d eta)∉B := by
      intro he
      have hs := hB _ he
      rw [pair_union_prefix_return] at hs
      have hle : coherentBudget (sampledSchedule x.1 x.2) c≤b :=
        (coherent_budget_le_iff_pair_support _ c d b).mpr ⟨eta.1,eta.2,hs⟩
      exact (Nat.not_lt_of_ge hle) hx
    simp [CoherentPairCount.count,eventCount,hno]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>CoherentPairCount.count d B C=0)
  rw [prefix_channel_marginal c hc] at hp
  apply hm.trans
  rw [←hp]
  exact no_hit_bound w0 w1 w2 hw01 hw02 hw12 d B hb

end SixBirdsBH.Limits.OptimizedBudget.CoherentPairVariance
