import SixBirdsBH.Limits.OrderingMark

/-! Direct original-source return for joint CDFs and strict time ordering.
Both events use one final channel, the actual diary mark, and the actual
hole-local rank. No counting, independence or limiting law is a premise.
-/
noncomputable section
namespace SixBirdsBH.Limits.OrderingEvents
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingRank
open SixBirdsBH.Limits.OrderingSupport SixBirdsBH.Limits.OrderingMark

variable {W : Type*} [Fintype W] [DecidableEq W]
  {n : ℕ} {order : W ≃ Fin (n+1)}

/-- On one actual channel, the nested hole support spaces lose rank. -/
theorem holeRank_antitone (C : PhysicalNormalizerChannel W)
    (a b : EvaporationClock (n+1)) (hab : a.val ≤ b.val) :
    holeRank order C b.val ≤ holeRank order C a.val := by
  rw [holeRank_eq_finrank_intersection C b, holeRank_eq_finrank_intersection C a]
  apply Submodule.finrank_mono
  intro v hv
  refine ⟨hv.1, ?_⟩
  intro w hw
  apply hv.2 w
  apply Finset.mem_compl.mpr
  intro hb
  apply Finset.mem_compl.mp hw
  simp only [interiorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  omega

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {physicalOrder : EarlyWires Z ≃ Fin (n+1)}

theorem sampled_recovery_time_le_iff
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (tail : SuffixChannels physicalOrder)
    (c : EvaporationClock (n+1)) :
    operationalCollapseTime (sampledSchedule C tail) ≤ c.val ↔
      radiationFunctional (order:=physicalOrder) (finalChannel C tail) c ≠ 0 :=
  (operationalBudget_zero_iff_after_collapse _ c).symm.trans
    (sampled_operational_zero_iff_mark C tail c)

theorem sampled_saturation_time_le_iff
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (tail : SuffixChannels physicalOrder)
    (d : Unit → Bool) (f : Fin 0 → Bool) (c : EvaporationClock (n+1)) :
    classicalSaturationTime (sampledSchedule C tail) (Nat.succ_pos n) d f ≤ c.val ↔
      holeRank physicalOrder (finalChannel C tail) c.val ≤ 1 := by
  constructor
  · intro hc
    have hs := classicalSaturationTime_spec (sampledSchedule C tail) (Nat.succ_pos n) d f
    let s : EvaporationClock (n+1) :=
      ⟨classicalSaturationTime (sampledSchedule C tail) (Nat.succ_pos n) d f, by omega⟩
    have hr : holeRank physicalOrder (finalChannel C tail) s.val ≤ 1 :=
      (sampled_classical_saturated_iff_holeRank C tail d f s).mp hs.2
    exact le_trans (holeRank_antitone (finalChannel C tail) s c hc) hr
  · intro hr
    apply saturationTime_le _ _ _ _ c.val (Nat.le_of_lt_succ c.isLt)
    exact (sampled_classical_saturated_iff_holeRank C tail d f c).mpr hr

/-- Every original joint CDF is an exact geometric event on ONE final draw. -/
theorem original_joint_cdf_law
    (d : Unit → Bool) (f : Fin 0 → Bool)
    (a b : EvaporationClock (n+1)) :
    (scheduleLaw (order:=physicalOrder)).push (fun x => decide
      (operationalCollapseTime (sampledSchedule x.1 x.2) ≤ a.val ∧
       classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f ≤ b.val)) =
      (uniformChannelLaw (W:=EarlyWires Z)).push (fun C => decide
        (radiationFunctional (order:=physicalOrder) C a ≠ 0 ∧
         holeRank physicalOrder C b.val ≤ 1)) := by
  simp_rw [sampled_recovery_time_le_iff, sampled_saturation_time_le_iff]
  rw [← final_channel_marginal (order:=physicalOrder), push_comp]
  rfl

theorem sampled_strict_order_iff
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (tail : SuffixChannels physicalOrder)
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    operationalCollapseTime (sampledSchedule C tail) <
      classicalSaturationTime (sampledSchedule C tail) (Nat.succ_pos n) d f ↔
    ∃ c : EvaporationClock (n+1),
      radiationFunctional (order:=physicalOrder) (finalChannel C tail) c ≠ 0 ∧
      1 < holeRank physicalOrder (finalChannel C tail) c.val := by
  constructor
  · intro h
    let c : EvaporationClock (n+1) := ⟨operationalCollapseTime (sampledSchedule C tail), by
      rw [← classical_collapse_times_equal]
      exact Nat.lt_succ_of_le (descriptiveCollapseTime_bound _)⟩
    refine ⟨c, (sampled_recovery_time_le_iff C tail c).mp (le_refl _), ?_⟩
    have hn : ¬ holeRank physicalOrder (finalChannel C tail) c.val ≤ 1 := by
      intro hr
      exact Nat.not_le_of_gt h ((sampled_saturation_time_le_iff C tail d f c).mpr hr)
    omega
  · rintro ⟨c, hr, hd⟩
    have hs : c.val < classicalSaturationTime (sampledSchedule C tail) (Nat.succ_pos n) d f := by
      by_contra hn
      have hh := (sampled_saturation_time_le_iff C tail d f c).mp (Nat.le_of_not_gt hn)
      omega
    exact lt_of_le_of_lt ((sampled_recovery_time_le_iff C tail c).mpr hr) hs

/-- Original exact-order failure, with no surrogate saturation predicate. -/
theorem original_strict_order_law
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    (scheduleLaw (order:=physicalOrder)).push (fun x => decide
      (operationalCollapseTime (sampledSchedule x.1 x.2) <
       classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f)) =
      (uniformChannelLaw (W:=EarlyWires Z)).push (fun C => decide
        (∃ c : EvaporationClock (n+1), radiationFunctional (order:=physicalOrder) C c ≠ 0 ∧
          1 < holeRank physicalOrder C c.val)) := by
  simp_rw [sampled_strict_order_iff]
  rw [← final_channel_marginal (order:=physicalOrder), push_comp]
  rfl

#print axioms holeRank_antitone
#print axioms sampled_recovery_time_le_iff
#print axioms sampled_saturation_time_le_iff
#print axioms original_joint_cdf_law
#print axioms sampled_strict_order_iff
#print axioms original_strict_order_law

end SixBirdsBH.Limits.OrderingEvents
