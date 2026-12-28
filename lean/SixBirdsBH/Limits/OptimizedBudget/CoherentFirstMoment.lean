import SixBirdsBH.Limits.OptimizedBudget.Coherent
import SixBirdsBH.Limits.OptimizedBudget.PairBall

/-! Exact shared-support coherent event and its actual-current-prefix FIRST
moment. Both axes are images under ONE physical channel. Corrections use only
original blank Z. All inequalities are finite lower-tail UPPER bounds, not
an assumed profile, independent-axis law or final-channel interior transfer.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.CosetOptimization SixBirdsBH.Recovery.InputKernel.Witnesses
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem anti_pair_ball_probability (c : W) (p : AntiPair W) (I : Finset W) (b : ℕ) :
    eventMass uniformChannelLaw (fun C =>
      (PairBall.unionSupport I (antiAction C p).val).card ≤ b) =
      (Fintype.card {q : AntiPair W // (PairBall.unionSupport I q.val).card ≤ b} : ℝ) /
        (((4^Fintype.card W-1)*(4^Fintype.card W/2) : ℕ) : ℝ) := by
  have he : eventMass uniformChannelLaw (fun C =>
      (PairBall.unionSupport I (antiAction C p).val).card ≤ b) =
      eventMass (antiLaw p) (fun q : AntiPair W => (PairBall.unionSupport I q.val).card ≤ b) :=
    (eventMass_push uniformChannelLaw (fun C => antiAction C p)
      (fun q : AntiPair W => (PairBall.unionSupport I q.val).card ≤ b)).symm
  rw [he,eventMass_constant _ _ _ (antiLaw_mass c p),anti_pair_card,div_eq_mul_inv]
  simp only [←Nat.card_eq_fintype_card]

theorem anti_pair_ball_probability_upper (c : W) (p : AntiPair W)
    (I : Finset W) (b : ℕ) :
    eventMass uniformChannelLaw (fun C =>
      (PairBall.unionSupport I (antiAction C p).val).card ≤ b) ≤
      (PairBall.volume (Fintype.card W) (Fintype.card W-I.card) b : ℝ) /
        (((4^Fintype.card W-1)*(4^Fintype.card W/2) : ℕ) : ℝ) := by
  rw [anti_pair_ball_probability c p I b]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast PairBall.anti_pair_ball_volume_le I b
  · exact Nat.cast_nonneg _

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

/-- Actual corrected diary X/Z labels remain an anticommuting pair. -/
def correctedAntiPair (d : D) (eta : (Z → ZMod 2) × (Z → ZMod 2)) :
    AntiPair (ClassicalWires D F Z) :=
  ⟨((correctedAxisFor false d eta.1).val,(correctedAxisFor true d eta.2).val),by
    change labelPairing (diaryAxis false d + blankCorrection eta.1)
      (diaryAxis true d + blankCorrection eta.2) = 1
    rw [corrected_pairing _ _ _ _ (diaryAxis_blank_orthogonal false d)
      (diaryAxis_blank_orthogonal true d) (blankCorrection_mem eta.1) (blankCorrection_mem eta.2)]
    simp [diaryAxis,pairing_z_right,xLabel,Pi.single_apply]⟩

def coherentPairEvent (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (I : Finset (ClassicalWires D F Z)) (b : ℕ) (d : D) : Prop :=
  ∃ eta : (Z → ZMod 2) × (Z → ZMod 2),
    (PairBall.unionSupport I (antiAction C (correctedAntiPair d eta)).val).card ≤ b

/-- Union over actual correction PAIRS; no image independence is asserted. -/
theorem corrected_pair_first_moment (I : Finset (ClassicalWires D F Z))
    (b : ℕ) (d : D) :
    eventMass uniformChannelLaw (fun C => coherentPairEvent C I b d) ≤
      min 1 (((2^(2*Fintype.card Z) : ℕ) : ℝ) *
        (PairBall.volume (Fintype.card (ClassicalWires D F Z))
          (Fintype.card (ClassicalWires D F Z)-I.card) b : ℝ) /
        (((4^Fintype.card (ClassicalWires D F Z)-1)*
          (4^Fintype.card (ClassicalWires D F Z)/2) : ℕ) : ℝ)) := by
  apply le_min (event_mass_le_one _ _)
  have hu := finite_union_bound (uniformChannelLaw (W:=ClassicalWires D F Z))
    (fun C (eta : (Z → ZMod 2) × (Z → ZMod 2)) =>
      (PairBall.unionSupport I (antiAction C (correctedAntiPair d eta)).val).card ≤ b)
  change eventMass uniformChannelLaw (fun C => coherentPairEvent C I b d) ≤ _ at hu
  have hh (eta : (Z → ZMod 2) × (Z → ZMod 2)) :=
    anti_pair_ball_probability_upper (.inl d) (correctedAntiPair (F:=F) d eta) I b
  have hcard : Fintype.card ((Z → ZMod 2) × (Z → ZMod 2)) = 2^(2*Fintype.card Z) := by
    simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card,two_mul,pow_add]
  have hfinal := hu.trans (Finset.sum_le_sum (fun eta _ => hh eta))
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,mul_div_assoc] using hfinal

section OneDiary
variable [Unique D] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def coherentPairSmall (S : LegalSchedule order) (c : EvaporationClock n)
    (d : D) (b : ℕ) : Prop :=
  ∃ etaX etaZ : Z → ZMod 2,
    (axisInteriorSupport S c false d etaX ∪ axisInteriorSupport S c true d etaZ).card ≤ b

private theorem coherent_union_singleton (S : LegalSchedule order) (c : EvaporationClock n)
    (d : D) (eta : Bool → D → Z → ZMod 2) :
    coherentUnion S c eta =
      axisInteriorSupport S c false d (eta false d) ∪
        axisInteriorSupport S c true d (eta true d) := by
  ext w
  simp only [coherentUnion,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union]
  constructor
  · rintro ⟨⟨axis,d'⟩,hw⟩
    have hd : d' = d := Subsingleton.elim _ _
    cases axis
    · exact Or.inl (by simpa only [hd] using hw)
    · exact Or.inr (by simpa only [hd] using hw)
  · rintro (hw | hw)
    · exact ⟨(false,d),hw⟩
    · exact ⟨(true,d),hw⟩

/-- EXACT original coherent budget event, not merely separate axis bounds. -/
theorem coherent_budget_le_iff_pair_support (S : LegalSchedule order)
    (c : EvaporationClock n) (d : D) (b : ℕ) :
    coherentBudget S c ≤ b ↔ coherentPairSmall S c d b := by
  rw [original_coherent_budget]
  constructor
  · intro hb
    obtain ⟨eta,he⟩ := coherent_minimum_attained S c
    refine ⟨eta false d,eta true d,?_⟩
    rw [←coherent_union_singleton S c d eta,he]
    exact hb
  · rintro ⟨etaX,etaZ,hs⟩
    let eta : Bool → D → Z → ZMod 2 := fun axis _ => if axis then etaZ else etaX
    have hm := coherent_minimum_le S c eta
    rw [coherent_union_singleton S c d eta] at hm
    apply hm.trans
    simpa [eta] using hs

end OneDiary

section ActualPrefix
variable {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

theorem pair_union_prefix_return (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels order) (c : EvaporationClock (n+1))
    (d : D) (eta : (Z → ZMod 2) × (Z → ZMod 2)) :
    PairBall.unionSupport (interiorSet (order:=order) c)
      (antiAction (prefixChannel C tail c) (correctedAntiPair d eta)).val =
      axisInteriorSupport (sampledSchedule C tail) c false d eta.1 ∪
        axisInteriorSupport (sampledSchedule C tail) c true d eta.2 := by
  change (interiorSupport (interiorSet (order:=order) c)
      (labelImage (prefixChannel C tail c) (correctedAxisFor false d eta.1).val) ∪
    interiorSupport (interiorSet (order:=order) c)
      (labelImage (prefixChannel C tail c) (correctedAxisFor true d eta.2).val)) = _
  rw [prefix_label_image,prefix_label_image]
  rfl

variable [Unique D]

theorem coherent_pair_small_iff_prefix (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels order) (c : EvaporationClock (n+1)) (d : D) (b : ℕ) :
    coherentPairSmall (sampledSchedule C tail) c d b ↔
      coherentPairEvent (prefixChannel C tail c) (interiorSet (order:=order) c) b d := by
  constructor
  · rintro ⟨etaX,etaZ,h⟩
    refine ⟨(etaX,etaZ),?_⟩
    rw [pair_union_prefix_return]
    exact h
  · rintro ⟨eta,h⟩
    refine ⟨eta.1,eta.2,?_⟩
    rw [pair_union_prefix_return] at h
    exact h

/-- Actual sampled-once current-prefix law. The original schedule is retained. -/
theorem original_coherent_pair_law (c : EvaporationClock (n+1)) (hc : 0<c.val) (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => coherentBudget (sampledSchedule x.1 x.2) c ≤ b) =
    eventMass uniformChannelLaw
      (fun C => coherentPairEvent C (interiorSet (order:=order) c) b (default : D)) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
      coherentBudget (sampledSchedule x.1 x.2) c ≤ b) =
      (fun x => coherentPairEvent (prefixChannel x.1 x.2 c)
        (interiorSet (order:=order) c) b (default : D)) := by
    funext x
    exact propext ((coherent_budget_le_iff_pair_support _ c (default : D) b).trans
      (coherent_pair_small_iff_prefix x.1 x.2 c (default : D) b))
  rw [he]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x => prefixChannel x.1 x.2 c)
    (fun C => coherentPairEvent C (interiorSet (order:=order) c) b (default : D))
  rw [prefix_channel_marginal c hc] at hp
  exact hp.symm

theorem original_coherent_budget_lower_tail (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (b : ℕ) :
    eventMass (scheduleLaw (order:=order))
      (fun x => coherentBudget (sampledSchedule x.1 x.2) c ≤ b) ≤
      min 1 (((2^(2*Fintype.card Z) : ℕ) : ℝ) *
        (PairBall.volume (n+1) c.val b : ℝ) /
        (((4^(n+1)-1)*(4^(n+1)/2) : ℕ) : ℝ)) := by
  rw [original_coherent_pair_law c hc b]
  have hu := corrected_pair_first_moment (interiorSet (order:=order) c) b (default : D)
  have hN : Fintype.card (ClassicalWires D F Z) = n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr order
  have hcut : c.val ≤ n+1 := Nat.le_of_lt_succ c.isLt
  simpa only [hN,interiorSet_card,Nat.sub_sub_self hcut] using hu

end ActualPrefix
end SixBirdsBH.Limits.OptimizedBudget
