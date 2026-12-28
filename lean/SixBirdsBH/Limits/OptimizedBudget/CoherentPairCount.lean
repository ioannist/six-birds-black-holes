import SixBirdsBH.Limits.OptimizedBudget.CorrectionRanks
import SixBirdsBH.Limits.OptimizedBudget.SecondMoment

/-! Finite count algebra for the actual correction-pair index. Unlike the
one-axis calculation, joint probabilities have THREE distinct rank-one types
and a rank-two type. The finite assembly lemma keeps these inputs separate;
the actual decorated-orbit consumer supplies them independently. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget.CoherentPairCount
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open CorrectionRanks

theorem event_count_second_sum {T I : Type*} [Fintype T] [Fintype I]
    (law : FiniteLaw T) (E : T → I → Prop) :
    (∑ x,law.mass x*(eventCount E x)^2)=
      ∑ i : I,∑ j : I,eventMass law (fun x=>E x i ∧ E x j) := by
  have hp (x : T) (i j : I) :
      (if E x i then (1 : ℝ) else 0)*(if E x j then 1 else 0)=
        if E x i ∧ E x j then 1 else 0 := by
    by_cases hi:E x i <;> by_cases hj:E x j <;> simp [hi,hj]
  calc
    _ = ∑ i : I,∑ j : I,∑ x,law.mass x*(if E x i ∧ E x j then (1 : ℝ) else 0) := by
      unfold eventCount
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum,hp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold eventMass
      apply Finset.sum_congr rfl
      intro x _
      by_cases h:E x i ∧ E x j <;> simp [h]

private theorem indicator_nonneg (P : Prop) (a : ℝ) (ha : 0≤a) :
    0 ≤ (if P then a else 0) := by split_ifs <;> first | exact ha | exact le_rfl

private theorem sum_indicator {I : Type*} [Fintype I] (P : I → Prop) (a : ℝ) :
    (∑ i : I,if P i then a else 0)=(Nat.card {i : I // P i} : ℝ)*a := by
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype,Finset.sum_ite,nsmul_eq_mul]

/-- A finite assembly theorem: pointwise joint bounds and the ACTUAL index
rank counts imply the count's second moment. No variance/tail estimate or
independence hypothesis is supplied. The physical consumer earns each joint
bound using its corresponding actual decorated orbit. -/
theorem event_count_second_le_by_rank {T Z : Type*} [Fintype T]
    [Fintype Z] [DecidableEq Z] (law : FiniteLaw T)
    (E : T → CorrectionPair Z → Prop) (p jx jz jd jtwo : ℝ)
    (hsingle : ∀i,eventMass law (fun x=>E x i)=p)
    (hx : 0≤jx) (hz : 0≤jz) (hd : 0≤jd) (htwo : 0≤jtwo)
    (hX : ∀i j,RankOneX (difference i j) → eventMass law (fun x=>E x i ∧ E x j)≤jx)
    (hZ : ∀i j,RankOneZ (difference i j) → eventMass law (fun x=>E x i ∧ E x j)≤jz)
    (hD : ∀i j,RankOneDiagonal (difference i j) → eventMass law (fun x=>E x i ∧ E x j)≤jd)
    (hTwo : ∀i j,RankTwo (difference i j) → eventMass law (fun x=>E x i ∧ E x j)≤jtwo) :
    (∑ x,law.mass x*(eventCount E x)^2)≤
      (Fintype.card (CorrectionPair Z) : ℝ)*
        (p+((2^Fintype.card Z-1 : ℕ) : ℝ)*(jx+jz+jd)+
          (((2^Fintype.card Z-1)*(2^Fintype.card Z-2) : ℕ) : ℝ)*jtwo) := by
  have hp : 0≤p := by
    rw [←hsingle 0]
    exact event_mass_nonneg _ _
  let U (i j : CorrectionPair Z) : ℝ :=
    (if RankZero (difference i j) then p else 0)+
    (if RankOneX (difference i j) then jx else 0)+
    (if RankOneZ (difference i j) then jz else 0)+
    (if RankOneDiagonal (difference i j) then jd else 0)+
    (if RankTwo (difference i j) then jtwo else 0)
  have hpoint (i j : CorrectionPair Z) : eventMass law (fun x=>E x i ∧ E x j)≤U i j := by
    have h0n := indicator_nonneg (RankZero (difference i j)) p hp
    have hxn := indicator_nonneg (RankOneX (difference i j)) jx hx
    have hzn := indicator_nonneg (RankOneZ (difference i j)) jz hz
    have hdn := indicator_nonneg (RankOneDiagonal (difference i j)) jd hd
    have h2n := indicator_nonneg (RankTwo (difference i j)) jtwo htwo
    rcases (rank_partition (difference i j)).1 with h0 | h1 | h2
    · have he := (difference_zero_iff i j).mp h0
      have hevent : eventMass law (fun x=>E x i ∧ E x j)=p := by
        simpa only [he,and_self] using hsingle i
      dsimp only [U]
      rw [if_pos h0]
      linarith
    · rcases h1 with h1x | h1z | h1d
      · have hm := hX i j h1x
        dsimp only [U]
        rw [if_pos h1x]
        linarith
      · have hm := hZ i j h1z
        dsimp only [U]
        rw [if_pos h1z]
        linarith
      · have hm := hD i j h1d
        dsimp only [U]
        rw [if_pos h1d]
        linarith
    · have hm := hTwo i j h2
      dsimp only [U]
      rw [if_pos h2]
      linarith
  have hrow (i : CorrectionPair Z) :
      (∑ j : CorrectionPair Z,U i j)=
        p+((2^Fintype.card Z-1 : ℕ) : ℝ)*(jx+jz+jd)+
          (((2^Fintype.card Z-1)*(2^Fintype.card Z-2) : ℕ) : ℝ)*jtwo := by
    dsimp only [U]
    simp_rw [Finset.sum_add_distrib,sum_indicator]
    have hc := correction_rank_counts i
    simp only [←Nat.card_eq_fintype_card] at hc
    rw [hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.2]
    simp only [Nat.card_eq_fintype_card]
    norm_num only [Nat.cast_one]
    ring
  rw [event_count_second_sum]
  calc
    _ ≤ ∑ i : CorrectionPair Z,∑ j : CorrectionPair Z,U i j :=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hpoint i j))
    _ = _ := by simp_rw [hrow]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem anti_target_probability (c : W) (p : AntiPair W) (B : Finset (AntiPair W)) :
    eventMass uniformChannelLaw (fun C=>antiAction C p∈B)=
      (B.card : ℝ)/(Fintype.card (AntiPair W) : ℝ) := by
  have he := eventMass_push uniformChannelLaw (fun C=>antiAction C p)
    (fun q : AntiPair W=>q∈B)
  change eventMass (antiLaw p) (fun q=>q∈B)=_ at he
  rw [←he,eventMass_constant _ _ _ (antiLaw_mass c p),div_eq_mul_inv]
  have hc : Fintype.card {q : AntiPair W // q∈B}=B.card := Fintype.card_coe B
  simpa only [←Nat.card_eq_fintype_card] using
    congrArg (fun k : ℕ=>(k : ℝ)*(Fintype.card (AntiPair W) : ℝ)⁻¹) hc

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def count (d : D) (B : Finset (AntiPair (ClassicalWires D F Z)))
    (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) : ℝ :=
  eventCount (fun C (eta : CorrectionPair Z)=>antiAction C (correctedAntiPair d eta)∈B) C

theorem count_mean (d : D) (B : Finset (AntiPair (ClassicalWires D F Z))) :
    (∑ C : PhysicalNormalizerChannel (ClassicalWires D F Z),
      uniformChannelLaw.mass C*count d B C)=
      ((2^Fintype.card Z : ℕ) : ℝ)^2*(B.card : ℝ)/
        (Fintype.card (AntiPair (ClassicalWires D F Z)) : ℝ) := by
  have h := eventCount_mean uniformChannelLaw
    (fun C (eta : CorrectionPair Z)=>antiAction C (correctedAntiPair d eta)∈B) _
    (fun eta=>anti_target_probability (.inl d) (correctedAntiPair d eta) B)
  have hi : Fintype.card (CorrectionPair Z)=(2^Fintype.card Z)^2 := by
    simp only [CorrectionPair,Fintype.card_prod,Correction,Fintype.card_fun,ZMod.card,pow_two]
  simpa only [count,hi,Nat.cast_pow,mul_div_assoc] using h

end SixBirdsBH.Limits.OptimizedBudget.CoherentPairCount
