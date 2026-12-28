import SixBirdsBH.Limits.OptimizedBudget.FirstMoment
import SixBirdsBH.Limits.RecoveryFailure.Original

/-! Optimized one-diary classical budget on the ACTUAL retained original
schedule. Formation labels retain their original uniform-source meaning;
only original blank-Z corrections are optimized. No final-channel replacement
of an interior-access event is made. Positive clocks and clock zero are separate. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.CosetOptimization
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- The whole corrected-axis family commutes internally, without any
probabilistic premise. This applies equally to logical X and logical Z. -/
theorem correctedAxisFor_pairing_zero (axis : Bool) (d : D)
    (eta theta : Z → ZMod 2) :
    labelPairing (correctedAxisFor (F:=F) axis d eta).val
      (correctedAxisFor (F:=F) axis d theta).val = 0 := by
  change labelPairing (diaryAxis axis d + InputKernel.Witnesses.blankCorrection eta)
    (diaryAxis axis d + InputKernel.Witnesses.blankCorrection theta) = 0
  rw [corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal axis d)
    (diaryAxis_blank_orthogonal axis d)
    (InputKernel.Witnesses.blankCorrection_mem eta)
    (InputKernel.Witnesses.blankCorrection_mem theta),pairing_self]

def axisSmall {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}
    (S : LegalSchedule order) (c : EvaporationClock n)
    (axis : Bool) (d : D) (b : ℕ) : Prop :=
  ∃ eta : Z → ZMod 2, (axisInteriorSupport S c axis d eta).card ≤ b

section OneDiary
variable [Unique D] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

private theorem classical_union_one_diary (S : LegalSchedule order)
    (c : EvaporationClock n) (d : D) (eta : D → Z → ZMod 2) :
    classicalUnion S c eta = axisInteriorSupport S c true d (eta d) := by
  ext w
  simp only [classicalUnion,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨d',hw⟩
    have hd : d' = d := Subsingleton.elim _ _
    simpa only [hd] using hw
  · intro hw
    exact ⟨d,hw⟩

/-- The budget event optimizes the ORIGINAL interior subset after seeing S.
For one diary its exact criterion is one corrected Z axis with small support. -/
theorem classical_budget_le_iff_axisSmall (S : LegalSchedule order)
    (c : EvaporationClock n) (d : D) (b : ℕ) :
    descriptiveBudget S c ≤ b ↔ axisSmall S c true d b := by
  rw [(original_classical_budgets S c).1]
  constructor
  · intro hb
    obtain ⟨eta,he⟩ := classical_minimum_attained S c
    refine ⟨eta d,?_⟩
    rw [←classical_union_one_diary S c d eta,he]
    exact hb
  · rintro ⟨eta,he⟩
    have hm := classical_minimum_le S c (fun _ : D => eta)
    rw [classical_union_one_diary S c d] at hm
    exact hm.trans he

theorem operational_budget_le_iff_axisSmall (S : LegalSchedule order)
    (c : EvaporationClock n) (d : D) (b : ℕ) :
    operationalBudget S c ≤ b ↔ axisSmall S c true d b := by
  rw [←classical_budgets_equal S c]
  exact classical_budget_le_iff_axisSmall S c d b

end OneDiary

section ActualPrefix
variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- This pointwise source/action identification is valid even at clock zero. -/
theorem axis_small_iff_prefix_ball
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (tail : SuffixChannels order)
    (c : EvaporationClock (n+1)) (axis : Bool) (d : D) (b : ℕ) :
    axisSmall (sampledSchedule C tail) c axis d b ↔
      correctedBallEvent (prefixChannel C tail c) (interiorSet (order:=order) c) b axis d := by
  unfold axisSmall correctedBallEvent
  apply exists_congr
  intro eta
  rw [mem_ball]
  have hn : labelImage (prefixChannel C tail c) (correctedAxisFor axis d eta).val ≠ 0 :=
    (singleAction (prefixChannel C tail c) (correctedAxisFor axis d eta)).property
  have hs : interiorSupport (interiorSet (order:=order) c)
      (labelImage (prefixChannel C tail c) (correctedAxisFor axis d eta).val) =
      axisInteriorSupport (sampledSchedule C tail) c axis d eta := by
    rw [prefix_label_image]
    rfl
  rw [hs]
  exact ⟨fun h => ⟨hn,h⟩,And.right⟩

theorem original_axis_ball_law (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (axis : Bool) (d : D) (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => axisSmall (sampledSchedule x.1 x.2) c axis d b) =
    eventMass uniformChannelLaw
      (fun C => correctedBallEvent C (interiorSet (order:=order) c) b axis d) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
      axisSmall (sampledSchedule x.1 x.2) c axis d b) =
      (fun x => correctedBallEvent (prefixChannel x.1 x.2 c)
        (interiorSet (order:=order) c) b axis d) := by
    funext x
    exact propext (axis_small_iff_prefix_ball x.1 x.2 c axis d b)
  rw [he]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x => prefixChannel x.1 x.2 c)
    (fun C => correctedBallEvent C (interiorSet (order:=order) c) b axis d)
  rw [prefix_channel_marginal c hc] at hp
  exact hp.symm

/-- SAME source and prefix, with no independence assumption: this is the
failure event used by second-moment existence bounds and coherent union bounds. -/
theorem original_axis_failure_law (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (axis : Bool) (d : D) (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => ¬axisSmall (sampledSchedule x.1 x.2) c axis d b) =
    eventMass uniformChannelLaw
      (fun C => ¬correctedBallEvent C (interiorSet (order:=order) c) b axis d) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
      ¬axisSmall (sampledSchedule x.1 x.2) c axis d b) =
      (fun x => ¬correctedBallEvent (prefixChannel x.1 x.2 c)
        (interiorSet (order:=order) c) b axis d) := by
    funext x
    exact propext (not_congr (axis_small_iff_prefix_ball x.1 x.2 c axis d b))
  rw [he]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x => prefixChannel x.1 x.2 c)
    (fun C => ¬correctedBallEvent C (interiorSet (order:=order) c) b axis d)
  rw [prefix_channel_marginal c hc] at hp
  exact hp.symm

/-- Exact optimized first moment at the original positive cut, in physical
N,t coordinates. It is a lower-tail UPPER bound, not a typical-profile claim. -/
theorem original_axis_ball_upper (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (axis : Bool) (d : D) (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => axisSmall (sampledSchedule x.1 x.2) c axis d b) ≤
      min 1 (((2^Fintype.card Z : ℕ) : ℝ) * (volume (n+1) c.val b : ℝ) /
        ((4^(n+1)-1 : ℕ) : ℝ)) := by
  rw [original_axis_ball_law c hc axis d b]
  have hu := corrected_ball_first_moment_volume (interiorSet (order:=order) c) b axis d
  have hN : Fintype.card (ClassicalWires D F Z) = n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr order
  have hcut : c.val ≤ n+1 := Nat.le_of_lt_succ c.isLt
  simpa only [hN,interiorSet_card,Nat.sub_sub_self hcut] using hu

variable [Unique D]

theorem original_classical_budget_lower_tail (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => descriptiveBudget (sampledSchedule x.1 x.2) c ≤ b) ≤
      min 1 (((2^Fintype.card Z : ℕ) : ℝ) * (volume (n+1) c.val b : ℝ) /
        ((4^(n+1)-1 : ℕ) : ℝ)) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
      descriptiveBudget (sampledSchedule x.1 x.2) c ≤ b) =
      (fun x => axisSmall (sampledSchedule x.1 x.2) c true (default : D) b) := by
    funext x
    exact propext (classical_budget_le_iff_axisSmall _ c (default : D) b)
  rw [he]
  exact original_axis_ball_upper c hc true (default : D) b

theorem original_operational_budget_lower_tail (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => operationalBudget (sampledSchedule x.1 x.2) c ≤ b) ≤
      min 1 (((2^Fintype.card Z : ℕ) : ℝ) * (volume (n+1) c.val b : ℝ) /
        ((4^(n+1)-1 : ℕ) : ℝ)) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
      operationalBudget (sampledSchedule x.1 x.2) c ≤ b) =
      (fun x => descriptiveBudget (sampledSchedule x.1 x.2) c ≤ b) := by
    funext x
    rw [classical_budgets_equal]
  rw [he]
  exact original_classical_budget_lower_tail c hc b

theorem one_diary_clock_zero
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (tail : SuffixChannels order) :
    descriptiveBudget (sampledSchedule C tail) 0 = 1 ∧
      operationalBudget (sampledSchedule C tail) 0 = 1 := by
  simpa using (original_clock_zero C tail).2

end ActualPrefix
end SixBirdsBH.Limits.OptimizedBudget
