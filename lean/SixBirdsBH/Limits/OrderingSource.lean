import SixBirdsBH.Limits.EarlyClassical.Final

/-! The original recovery/saturation pair is a function of ONE final channel.

The auxiliary reference schedule is constructed with any fixed legal suffix.
Its head is the inverse left translate of the desired final channel. All
classical catalogue inputs share that schedule. No independence of cuts or
stopping times is asserted, and no interior-budget law is transported here.
-/
noncomputable section
namespace SixBirdsBH.Limits.OrderingSource
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation SixBirdsBH.Limits.EarlyClassical

variable {Z : Type*} [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : EarlyWires Z ≃ Fin (n+1)}

/-- Equal final channels give the same entire conditioned entropy path. -/
theorem same_final_entropy
    (C D : PhysicalNormalizerChannel (EarlyWires Z))
    (tail tail' : SuffixChannels order)
    (h : finalChannel C tail = finalChannel D tail')
    (d : Unit → Bool) (f : Fin 0 → Bool) (c : EvaporationClock (n+1)) :
    (sampledSchedule C tail).entropy (classicalScheduleInitial (Z:=Z) d f) c.val =
      (sampledSchedule D tail').entropy (classicalScheduleInitial (Z:=Z) d f) c.val := by
  have hp : actualPath (sampledSchedule C tail) (classicalScheduleInitial (Z:=Z) d f) =
      actualPath (sampledSchedule D tail') (classicalScheduleInitial (Z:=Z) d f) := by
    rw [sampled_path_return, sampled_path_return, h]
  have he := congrArg pathEntropy hp
  rw [original_entropy_path, original_entropy_path] at he
  exact congrFun he c

/-- Radiation-only recovery on the original catalogue is preserved pointwise.
The same final channel is fixed before the two compared diary inputs. -/
theorem same_final_descriptive_zero
    (C D : PhysicalNormalizerChannel (EarlyWires Z))
    (tail tail' : SuffixChannels order)
    (h : finalChannel C tail = finalChannel D tail')
    (c : EvaporationClock (n+1)) :
    descriptiveBudget (sampledSchedule C tail) c = 0 ↔
      descriptiveBudget (sampledSchedule D tail') c = 0 := by
  rw [descriptiveBudget_zero_iff, descriptiveBudget_zero_iff]
  have he :
      (fun l : (Unit → Bool) × (Fin 0 → Bool) =>
        classicalAccessDensity (sampledSchedule C tail) c ∅ l.1 l.2) =
      (fun l : (Unit → Bool) × (Fin 0 → Bool) =>
        classicalAccessDensity (sampledSchedule D tail') c ∅ l.1 l.2) := by
    funext l
    rw [sampled_classical_final_return, sampled_classical_final_return, h]
  change DescriptiveRecovery _ Prod.fst ↔ DescriptiveRecovery _ Prod.fst
  rw [he]

theorem same_final_descriptive_time
    (C D : PhysicalNormalizerChannel (EarlyWires Z))
    (tail tail' : SuffixChannels order)
    (h : finalChannel C tail = finalChannel D tail') :
    descriptiveCollapseTime (sampledSchedule C tail) =
      descriptiveCollapseTime (sampledSchedule D tail') := by
  apply Nat.le_antisymm
  · obtain ⟨ht, hz⟩ := descriptiveCollapseTime_spec (sampledSchedule D tail')
    exact descriptiveCollapseTime_le _ ⟨_, ht⟩
      ((same_final_descriptive_zero C D tail tail' h ⟨_, ht⟩).mpr hz)
  · obtain ⟨ht, hz⟩ := descriptiveCollapseTime_spec (sampledSchedule C tail)
    exact descriptiveCollapseTime_le _ ⟨_, ht⟩
      ((same_final_descriptive_zero C D tail tail' h ⟨_, ht⟩).mp hz)

theorem same_final_operational_time
    (C D : PhysicalNormalizerChannel (EarlyWires Z))
    (tail tail' : SuffixChannels order)
    (h : finalChannel C tail = finalChannel D tail') :
    operationalCollapseTime (sampledSchedule C tail) =
      operationalCollapseTime (sampledSchedule D tail') := by
  rw [← classical_collapse_times_equal, ← classical_collapse_times_equal]
  exact same_final_descriptive_time C D tail tail' h

theorem same_final_saturation_time
    (C D : PhysicalNormalizerChannel (EarlyWires Z))
    (tail tail' : SuffixChannels order)
    (h : finalChannel C tail = finalChannel D tail')
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    classicalSaturationTime (sampledSchedule C tail) (Nat.succ_pos n) d f =
      classicalSaturationTime (sampledSchedule D tail') (Nat.succ_pos n) d f := by
  apply Nat.le_antisymm
  · obtain ⟨ht, hs⟩ := classicalSaturationTime_spec
      (sampledSchedule D tail') (Nat.succ_pos n) d f
    apply saturationTime_le _ _ _ _ _ (Nat.le_of_lt ht)
    unfold Saturated
    rw [same_final_entropy C D tail tail' h d f ⟨_, by omega⟩]
    exact hs
  · obtain ⟨ht, hs⟩ := classicalSaturationTime_spec
      (sampledSchedule C tail) (Nat.succ_pos n) d f
    apply saturationTime_le _ _ _ _ _ (Nat.le_of_lt ht)
    unfold Saturated
    rw [same_final_entropy D C tail' tail h.symm d f ⟨_, by omega⟩]
    exact hs

/-- The finite pair uses the original physical operational and saturation
minima; its bounds are proved from the actual source, not supplied fields. -/
def jointTimes (S : LegalSchedule order) (d : Unit → Bool) (f : Fin 0 → Bool) :
    EvaporationClock (n+1) × EvaporationClock (n+1) :=
  (⟨operationalCollapseTime S, by
      rw [← classical_collapse_times_equal]
      exact Nat.lt_succ_of_le (descriptiveCollapseTime_bound S)⟩,
   ⟨classicalSaturationTime S (Nat.succ_pos n) d f, by
      have ht := (classicalSaturationTime_spec S (Nat.succ_pos n) d f).1
      omega⟩)

theorem same_final_joint_times
    (C D : PhysicalNormalizerChannel (EarlyWires Z))
    (tail tail' : SuffixChannels order)
    (h : finalChannel C tail = finalChannel D tail')
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    jointTimes (sampledSchedule C tail) d f =
      jointTimes (sampledSchedule D tail') d f := by
  apply Prod.ext <;> apply Fin.ext
  · exact same_final_operational_time C D tail tail' h
  · exact same_final_saturation_time C D tail tail' h d f

def referenceInput (tail : SuffixChannels order)
    (C : PhysicalNormalizerChannel (EarlyWires Z)) :
    PhysicalNormalizerChannel (EarlyWires Z) :=
  (channelLeftEquiv (suffixFinal tail)).symm C

theorem reference_final (tail : SuffixChannels order)
    (C : PhysicalNormalizerChannel (EarlyWires Z)) :
    finalChannel (referenceInput tail C) tail = C := by
  rw [actual_final_channel]
  exact (channelLeftEquiv (suffixFinal tail)).apply_symm_apply C

/-- An explicit schedule realizing a requested final channel, with any fixed
legal suffix. Its choice does not read either stopping time. -/
def referenceSchedule (tail : SuffixChannels order)
    (C : PhysicalNormalizerChannel (EarlyWires Z)) : LegalSchedule order :=
  sampledSchedule (referenceInput tail C) tail

def channelTimes (tail : SuffixChannels order)
    (C : PhysicalNormalizerChannel (EarlyWires Z))
    (d : Unit → Bool) (f : Fin 0 → Bool) :=
  jointTimes (referenceSchedule tail C) d f

theorem sampled_joint_return
    (C : PhysicalNormalizerChannel (EarlyWires Z))
    (tail referenceTail : SuffixChannels order)
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    jointTimes (sampledSchedule C tail) d f =
      channelTimes referenceTail (finalChannel C tail) d f := by
  exact same_final_joint_times C (referenceInput referenceTail (finalChannel C tail))
    tail referenceTail (reference_final referenceTail (finalChannel C tail)).symm d f

theorem channelTimes_suffix_independent (tail tail' : SuffixChannels order)
    (C : PhysicalNormalizerChannel (EarlyWires Z))
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    channelTimes tail C d f = channelTimes tail' C d f := by
  exact same_final_joint_times (referenceInput tail C) (referenceInput tail' C)
    tail tail' ((reference_final tail C).trans (reference_final tail' C).symm) d f

/-- Exact law of the WHOLE original pair. Both coordinates use one uniform
final channel. This includes every joint atom and every finite joint event. -/
theorem original_joint_law (referenceTail : SuffixChannels order)
    (d : Unit → Bool) (f : Fin 0 → Bool) :
    (scheduleLaw (order:=order)).push (fun x => jointTimes (sampledSchedule x.1 x.2) d f) =
      (uniformChannelLaw (W:=EarlyWires Z)).push
        (fun C => channelTimes referenceTail C d f) := by
  simp_rw [sampled_joint_return (referenceTail:=referenceTail)]
  rw [← final_channel_marginal (order:=order), push_comp]
  rfl

theorem original_joint_observation_law {B : Type*} [Fintype B] [DecidableEq B]
    (referenceTail : SuffixChannels order)
    (d : Unit → Bool) (f : Fin 0 → Bool)
    (observe : EvaporationClock (n+1) × EvaporationClock (n+1) → B) :
    (scheduleLaw (order:=order)).push (fun x => observe (jointTimes (sampledSchedule x.1 x.2) d f)) =
      (uniformChannelLaw (W:=EarlyWires Z)).push
        (fun C => observe (channelTimes referenceTail C d f)) := by
  have h := congrArg (fun μ => μ.push observe) (original_joint_law referenceTail d f)
  simpa only [push_comp, Function.comp_def] using h

#print axioms same_final_entropy
#print axioms same_final_descriptive_zero
#print axioms same_final_descriptive_time
#print axioms same_final_operational_time
#print axioms same_final_saturation_time
#print axioms same_final_joint_times
#print axioms reference_final
#print axioms sampled_joint_return
#print axioms channelTimes_suffix_independent
#print axioms original_joint_law
#print axioms original_joint_observation_law

end SixBirdsBH.Limits.OrderingSource
