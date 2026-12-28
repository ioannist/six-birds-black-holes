import SixBirdsBH.Limits.OrderingJointFinite
import SixBirdsBH.Limits.OrderingMarginalReturn
import SixBirdsBH.Limits.OrderingProductLimit
import SixBirdsBH.Limits.EarlyClassical.Return
import SixBirdsBH.Limits.RecoveryFailure.Original
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform tails of ORIGINAL centered one-diary/no-formation stopping times.

The left recovery bound excludes the zero-radiation-rank atom using the actual
nonzero diary functional. Both remaining rank tails use the earned original
one-cut law and positive-product domination. Right recovery reuses the earned
original current-prefix bad-input union bound. No replacement rank process,
independence, supplied probability estimate, or tail-limit premise is used.
-/
noncomputable section
open scoped BigOperators Matrix Topology
open Filter
namespace SixBirdsBH.Limits.OrderingTightness
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.OriginalSaturation
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingRank
open SixBirdsBH.Limits.OrderingSupport SixBirdsBH.Limits.OrderingMark
open SixBirdsBH.Limits.OrderingEvents SixBirdsBH.Limits.OrderingMarginalReturn
open SixBirdsBH.Limits.OrderingCutDistribution SixBirdsBH.Limits.OrderingProductLimit

def productDenom : ℝ := A*C^2

private theorem productDenom_pos : 0 < productDenom := by
  exact mul_pos A_pos (sq_pos_of_pos C_pos)

def tailEnvelope (s : ℕ) : ℝ := (2+4/productDenom)*((2 : ℝ)⁻¹)^s

theorem tailEnvelope_tendsto : Tendsto tailEnvelope atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul
      (2+4/productDenom)
  simpa only [tailEnvelope,mul_zero] using h

private theorem geometric_range (s n : ℕ) :
    (∑d∈Finset.range n,if s≤d then ((2 : ℝ)⁻¹)^d else 0) =
      if s≤n then 2*(((2 : ℝ)⁻¹)^s-((2 : ℝ)⁻¹)^n) else 0 := by
  induction n with
  | zero => by_cases hs:s=0 <;> simp [hs]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hs:s≤n
    · have hs' : s≤n+1 := by omega
      simp only [if_pos hs,if_pos hs',pow_succ]
      ring
    · by_cases hs':s≤n+1
      · have he : s=n+1 := by omega
        simp [he]
      · simp only [if_neg hs,if_neg hs',zero_add]

private theorem geometric_range_le (s n : ℕ) :
    (∑d∈Finset.range n,if s≤d then ((2 : ℝ)⁻¹)^d else 0) ≤ 2*((2 : ℝ)⁻¹)^s := by
  rw [geometric_range]
  split_ifs
  · have hp : 0 ≤ ((2 : ℝ)⁻¹)^n := by positivity
    linarith
  · positivity

private theorem event_union {T : Type*} [Fintype T] (mu : FiniteLaw T)
    (P Q : T → Prop) : eventMass mu (fun x => P x ∨ Q x) ≤ eventMass mu P+eventMass mu Q := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp:P x <;> by_cases hq:Q x <;> simp [hp,hq,mu.nonneg x]

private theorem event_union_three {T : Type*} [Fintype T] (mu : FiniteLaw T)
    (P Q R : T → Prop) :
    eventMass mu (fun x => P x ∨ (Q x ∨ R x)) ≤
      eventMass mu P+(eventMass mu Q+eventMass mu R) := by
  calc
    _ ≤ eventMass mu P+eventMass mu (fun x => Q x ∨ R x) :=
      event_union mu P (fun x => Q x ∨ R x)
    _ ≤ _ := add_le_add le_rfl (event_union mu Q R)

private theorem rank_partition {T : Type*} [Fintype T] (mu : FiniteLaw T)
    (f : T → ℕ) (N : ℕ) (hf : ∀x,f x≤N) (P : ℕ → Prop) :
    eventMass mu (fun x => P (f x)) =
      ∑d∈Finset.range (N+1),if P d then eventMass mu (fun x => f x=d) else 0 := by
  have point (x : T) : (if P (f x) then mu.mass x else 0) =
      ∑d∈Finset.range (N+1),if P d ∧ f x=d then mu.mass x else 0 := by
    symm
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · intro h
      exact False.elim (h (Finset.mem_range.mpr (by have := hf x; omega)))
  unfold eventMass
  simp_rw [point]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd:P d
  · simp only [hd,true_and,if_true]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x=d <;> simp [hx]
  · simp [hd]

variable {W : Type*} [Fintype W] [DecidableEq W]
  {n : ℕ} {order : W ≃ Fin (n+1)}

private theorem hole_rank_bound (C : PhysicalNormalizerChannel W)
    (c : EvaporationClock (n+1)) : holeRank order C c.val ≤ n+1 := by
  rw [holeRank_eq_finrank_intersection C c]
  have h := Submodule.finrank_mono
    (show transportedZ C ⊓ supportedOn (interiorSet (order:=order) c) ≤ transportedZ C from inf_le_left)
  rw [transportedZ_finrank] at h
  have hc : Fintype.card W=n+1 := (Fintype.card_congr order).trans (Fintype.card_fin _)
  simpa only [hc] using h

theorem actual_rank_event (c : EvaporationClock (n+1)) (P : ℕ → Prop) :
    eventMass (uniformChannelLaw (W:=W)) (fun C => P (holeRank order C c.val)) =
      ∑d∈Finset.range (n+2),if P d then cutMass (n+1) c.val d else 0 := by
  rw [rank_partition uniformChannelLaw (fun C => holeRank order C c.val) (n+1)
    (fun C => hole_rank_bound C c) P]
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (fun z : ℝ => if P d then z else 0)
    (actual_cut_rank_mass order c.val (by omega) d)

private theorem cutMass_exponent_bound (N c d k : ℕ) (hk : k≤(c-(N-c-d))*d) :
    cutMass N c d ≤ ((2 : ℝ)⁻¹)^k/productDenom := by
  calc
    _ ≤ ((2 : ℝ)⁻¹)^((c-(N-c-d))*d)/productDenom := cutMass_le_geometric N c d
    _ ≤ _ := (div_le_div_iff_of_pos_right productDenom_pos).mpr
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ)≤(2 : ℝ)⁻¹) (by norm_num) hk)

variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {physicalOrder : EarlyWires Z ≃ Fin (n+1)}

private theorem recovery_le_return (c : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => operationalCollapseTime (sampledSchedule x.1 x.2)≤c.val) =
    eventMass uniformChannelLaw (fun C => radiationFunctional (order:=physicalOrder) C c≠0) := by
  calc
    _ = eventMass (scheduleLaw (order:=physicalOrder)) (fun x =>
        radiationFunctional (order:=physicalOrder) (finalChannel x.1 x.2) c≠0) := by
      unfold eventMass
      simp_rw [sampled_recovery_time_le_iff]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      by_cases hx : radiationFunctional (order:=physicalOrder) (finalChannel x.1 x.2) c≠0
      all_goals simp [hx]
    _ = eventMass ((scheduleLaw (order:=physicalOrder)).push (fun x => finalChannel x.1 x.2))
        (fun C => radiationFunctional (order:=physicalOrder) C c≠0) :=
      (eventMass_push (scheduleLaw (order:=physicalOrder))
        (fun x : PhysicalNormalizerChannel (EarlyWires Z) × SuffixChannels physicalOrder => finalChannel x.1 x.2)
        (fun C : PhysicalNormalizerChannel (EarlyWires Z) => radiationFunctional (order:=physicalOrder) C c≠0)).symm
    _ = _ := congrArg
      (fun mu : FiniteLaw (PhysicalNormalizerChannel (EarlyWires Z)) =>
        eventMass mu (fun C => radiationFunctional (order:=physicalOrder) C c≠0))
      (final_channel_marginal (order:=physicalOrder))

private theorem saturation_gt_return (d : Unit → Bool) (f : Fin 0 → Bool)
    (c : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => c.val<classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f) =
    eventMass uniformChannelLaw (fun C => 1<holeRank physicalOrder C c.val) := by
  have he (C : PhysicalNormalizerChannel (EarlyWires Z)) (tail : SuffixChannels physicalOrder) :
      c.val<classicalSaturationTime (sampledSchedule C tail) (Nat.succ_pos n) d f ↔
        1<holeRank physicalOrder (finalChannel C tail) c.val := by
    simpa only [not_le] using not_congr (sampled_saturation_time_le_iff C tail d f c)
  calc
    _ = eventMass (scheduleLaw (order:=physicalOrder)) (fun x =>
        1<holeRank physicalOrder (finalChannel x.1 x.2) c.val) := by
      unfold eventMass
      simp_rw [he]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only
      by_cases hx : 1<holeRank physicalOrder (finalChannel x.1 x.2) c.val
      all_goals simp [hx]
    _ = eventMass ((scheduleLaw (order:=physicalOrder)).push (fun x => finalChannel x.1 x.2))
        (fun C => 1<holeRank physicalOrder C c.val) :=
      (eventMass_push (scheduleLaw (order:=physicalOrder))
        (fun x : PhysicalNormalizerChannel (EarlyWires Z) × SuffixChannels physicalOrder => finalChannel x.1 x.2)
        (fun C : PhysicalNormalizerChannel (EarlyWires Z) => 1<holeRank physicalOrder C c.val)).symm
    _ = _ := congrArg
      (fun mu : FiniteLaw (PhysicalNormalizerChannel (EarlyWires Z)) =>
        eventMass mu (fun C => 1<holeRank physicalOrder C c.val))
      (final_channel_marginal (order:=physicalOrder))

private theorem recovery_positive_rank (C : PhysicalNormalizerChannel (EarlyWires Z))
    (c : EvaporationClock (n+1)) (hf : radiationFunctional (order:=physicalOrder) C c≠0) :
    0<radiationRank physicalOrder C c.val := by
  have hex : ∃v,radiationFunctional (order:=physicalOrder) C c v≠0 := by
    by_contra! h
    apply hf
    ext v
    exact h v
  obtain ⟨v,hv⟩ := hex
  have hn : v≠0 := by intro h; apply hv; rw [h,map_zero]
  rw [radiationRank_eq_finrank_intersection C c]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hn⟩

/-- Exact earned rank-tail upper bound for the ORIGINAL early recovery CDF.
The r=0 atom is excluded by an actual nonzero functional value. -/
theorem original_recovery_left_rank_bound (c : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => operationalCollapseTime (sampledSchedule x.1 x.2)≤c.val) ≤
      ∑d∈Finset.range (n+2),if n+2≤2*c.val+d then cutMass (n+1) c.val d else 0 := by
  rw [recovery_le_return]
  calc
    _ ≤ eventMass uniformChannelLaw (fun C => n+2≤2*c.val+holeRank physicalOrder C c.val) := by
      apply eventMass_mono
      intro C hf
      have hr := recovery_positive_rank C c hf
      have he := signedDeficit_eq_holeRank physicalOrder C c.val (by omega)
      unfold signedDeficit at he
      omega
    _ ≤ _ := by
      rw [actual_rank_event (order:=physicalOrder) c (fun d => n+2≤2*c.val+d)]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : n+2≤2*c.val+d <;> simp [hd]

theorem original_saturation_right_rank_sum (d : Unit → Bool) (f : Fin 0 → Bool)
    (c : EvaporationClock (n+1)) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => c.val<classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f) =
      ∑k∈Finset.range (n+2),if 1<k then cutMass (n+1) c.val k else 0 := by
  rw [saturation_gt_return]
  rw [actual_rank_event (order:=physicalOrder) c (fun k => 1<k)]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : 1<k <;> simp [hk]

/-- No source draw can saturate to the left of the centered half clock. -/
theorem original_saturation_ge_half (S : LegalSchedule physicalOrder) (M : ℕ)
    (hM : 2*M≤n+1) (d : Unit → Bool) (f : Fin 0 → Bool) :
    M≤classicalSaturationTime S (Nat.succ_pos n) d f := by
  have hs := classicalSaturationTime_spec S (Nat.succ_pos n) d f
  have hr := S.entropy_le_radiation (classicalScheduleInitial (Z:=Z) d f) _ (Nat.le_of_lt hs.1)
  unfold Saturated at hs
  have hn : n+1≤2*classicalSaturationTime S (Nat.succ_pos n) d f+1 := by
    exact_mod_cast (show ((n+1 : ℕ) : ℝ)≤
      2*(classicalSaturationTime S (Nat.succ_pos n) d f : ℝ)+1 by linarith [hs.2])
  omega

/-- Uniform finite left recovery tail, with all actual finite ranks retained. -/
theorem original_left_recovery_bound (M delta s : ℕ) (hN : n+1=2*M+delta)
    (hM : s≤M) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => operationalCollapseTime (sampledSchedule x.1 x.2)≤M-s) ≤
        2*((2 : ℝ)⁻¹)^s/productDenom := by
  let c : EvaporationClock (n+1) := ⟨M-s,by omega⟩
  have h := original_recovery_left_rank_bound (physicalOrder:=physicalOrder) c
  apply h.trans
  calc
    _ ≤ ∑d∈Finset.range (n+2),if s≤d then ((2 : ℝ)⁻¹)^d/productDenom else 0 := by
      apply Finset.sum_le_sum
      intro d _
      by_cases hd:n+2≤2*c.val+d
      · by_cases hf:feasible (n+1) c.val d
        · have hr : 1≤c.val-((n+1)-c.val-d) := by dsimp [c] at *; unfold feasible at hf; omega
          have hsd : s≤d := by dsimp [c] at hd; omega
          simp only [if_pos hd,if_pos hsd]
          exact cutMass_exponent_bound (n+1) c.val d d (by nlinarith)
        · rw [if_pos hd,cutMass,if_neg hf]
          split_ifs <;> positivity [productDenom_pos]
      · rw [if_neg hd]
        split_ifs <;> positivity [productDenom_pos]
    _ = (∑d∈Finset.range (n+2),if s≤d then ((2 : ℝ)⁻¹)^d else 0)/productDenom := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> simp
    _ ≤ _ := (div_le_div_iff_of_pos_right productDenom_pos).mpr (geometric_range_le s (n+2))

theorem original_right_saturation_bound (d : Unit → Bool) (f : Fin 0 → Bool)
    (M delta s : ℕ) (hN : n+1=2*M+delta) (hdelta : delta≤1) (hs : 1≤s) (hM : s≤M) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => M+s<classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f) ≤
        2*((2 : ℝ)⁻¹)^s/productDenom := by
  let c : EvaporationClock (n+1) := ⟨M+s,by omega⟩
  rw [show M+s=c.val from rfl,original_saturation_right_rank_sum d f c]
  calc
    _ ≤ ∑k∈Finset.range (n+2),((2 : ℝ)⁻¹)^(s+k)/productDenom := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk:1<k
      · by_cases hf:feasible (n+1) c.val k
        · have hr : s+k≤c.val-((n+1)-c.val-k) := by
            dsimp [c] at *
            unfold feasible at hf
            omega
          rw [if_pos hk]
          exact cutMass_exponent_bound (n+1) c.val k (s+k) (by nlinarith)
        · rw [if_pos hk,cutMass,if_neg hf]
          positivity [productDenom_pos]
      · rw [if_neg hk]
        positivity [productDenom_pos]
    _ = (((2 : ℝ)⁻¹)^s*(∑k∈Finset.range (n+2),((2 : ℝ)⁻¹)^k))/productDenom := by
      simp only [pow_add,Finset.mul_sum,Finset.sum_div]
    _ ≤ _ := by
      apply (div_le_div_iff_of_pos_right productDenom_pos).mpr
      have hsum : (∑k∈Finset.range (n+2),((2 : ℝ)⁻¹)^k)≤2 := by
        simpa only [Nat.zero_le,if_true,pow_zero,mul_one] using geometric_range_le 0 (n+2)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ)≤(2 : ℝ)⁻¹) s]

private theorem radiationSet_card (c : EvaporationClock (n+1)) :
    (radiationSet (order:=physicalOrder) c).card=c.val := by
  let e : Selected (radiationSet (order:=physicalOrder) c) ≃ Radiation physicalOrder c.val :=
    Equiv.subtypeEquivRight (fun w => by simp [radiationSet])
  exact (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr e).trans (radiation_card physicalOrder c.val (by omega)))

private theorem recovery_scalar_bound (N c s : ℕ) (hN : 0 < N) (hc : c≤N)
    (hs : N+s≤2*c) :
    (2 : ℝ)^N*((4^(N-c)-1)/(4^N-1)) ≤ 2*((2 : ℝ)⁻¹)^s := by
  have h4 : 4≤(4 : ℝ)^N := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ)≤4) hN
  have hden : 0<(4 : ℝ)^N-1 := by linarith
  have hexp : N+2*(N-c)+s≤2*N := by omega
  have hp : (2 : ℝ)^(N+2*(N-c)+s)≤2^(2*N) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hfour (j : ℕ) : (2 : ℝ)^(2*j)=4^j := by rw [pow_mul]; norm_num
  have hprod : (2 : ℝ)^N*4^(N-c)*2^s≤4^N := by
    simpa only [pow_add,hfour] using hp
  have hmid : (2 : ℝ)^N*4^(N-c)≤((2 : ℝ)⁻¹)^s*4^N := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ)<2^s)).mpr hprod
    simpa only [div_eq_mul_inv,← inv_pow,mul_comm] using h
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ (2 : ℝ)^N*4^(N-c) := by nlinarith [pow_pos (by norm_num : (0 : ℝ)<2) N]
    _ ≤ ((2 : ℝ)⁻¹)^s*4^N := hmid
    _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ)≤(2 : ℝ)⁻¹) s]

/-- This right recovery estimate comes from the accepted ACTUAL prefix/source
kernel union bound, including its arbitrary correlated source necessity. -/
theorem original_right_recovery_bound (M delta s : ℕ) (hN : n+1=2*M+delta)
    (hdelta : delta≤1) (hs : 1≤s) (hM : s≤M) :
    eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => M+s<operationalCollapseTime (sampledSchedule x.1 x.2)) ≤
        2*((2 : ℝ)⁻¹)^s := by
  let c : EvaporationClock (n+1) := ⟨M+s,by omega⟩
  have he (S : LegalSchedule physicalOrder) :
      c.val<operationalCollapseTime S ↔ ¬ClassicalSuccess S c ∅ := by
    rw [← not_le,← operationalBudget_zero_iff_after_collapse,
      ← classical_budgets_equal,descriptiveBudget_zero_iff]
  have hr := RecoveryFailure.original_classical_failure_upper (D:=Unit) (F:=Fin 0) (Z:=Z)
    (order:=physicalOrder) c (by dsimp [c]; omega) ∅
  have hr' := hr.trans (min_le_right 1 _)
  have hcard : Fintype.card (EarlyWires Z)=n+1 :=
    (Fintype.card_congr physicalOrder).trans (Fintype.card_fin _)
  have hraw : eventMass (scheduleLaw (order:=physicalOrder))
      (fun x => c.val<operationalCollapseTime (sampledSchedule x.1 x.2)) ≤
      (2 : ℝ)^(n+1)*(((4^(n+1-c.val)-1 : ℕ) : ℝ)/((4^(n+1)-1 : ℕ) : ℝ)) := by
    have hbound : eventMass (scheduleLaw (order:=physicalOrder))
        (fun x => ¬ClassicalSuccess (sampledSchedule x.1 x.2) c ∅) ≤
        (2 : ℝ)^(n+1)*(((4^(n+1-c.val)-1 : ℕ) : ℝ)/((4^(n+1)-1 : ℕ) : ℝ)) := by
      simpa [RecoveryFailure.complementFraction,accessSet_empty,hcard,radiationSet_card c] using hr'
    convert hbound using 1
    unfold eventMass
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    rw [he]
  have hpowN : 1≤(4 : ℕ)^(n+1) := Nat.one_le_pow _ _ (by decide)
  have hpowH : 1≤(4 : ℕ)^(n+1-c.val) := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hpowH,Nat.cast_sub hpowN,Nat.cast_pow,Nat.cast_pow] at hraw
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hraw
  exact hraw.trans (recovery_scalar_bound (n+1) c.val s (by omega) (by omega) (by dsimp [c]; omega))

def centered (M t : ℕ) : ℤ := (t : ℤ)-(M : ℤ)

/-- A single uniform finite bound controls BOTH original centered times.
It holds for every retained legal physical schedule draw and both catalogues;
the constant is independent of N, M, delta, source chart and diary values. -/
theorem original_joint_centered_tail (d : Unit → Bool) (f : Fin 0 → Bool)
    (M delta s : ℕ) (hN : n+1=2*M+delta) (hdelta : delta≤1) (hs : 1≤s) (hM : s≤M) :
    eventMass (scheduleLaw (order:=physicalOrder)) (fun x =>
      (s : ℤ)< |centered M (operationalCollapseTime (sampledSchedule x.1 x.2))| ∨
      (s : ℤ)< |centered M (classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f)|) ≤
        tailEnvelope s := by
  let mu := scheduleLaw (order:=physicalOrder)
  let L := fun x : PhysicalNormalizerChannel (EarlyWires Z) × SuffixChannels physicalOrder =>
    operationalCollapseTime (sampledSchedule x.1 x.2)≤M-s
  let R := fun x : PhysicalNormalizerChannel (EarlyWires Z) × SuffixChannels physicalOrder =>
    M+s<operationalCollapseTime (sampledSchedule x.1 x.2)
  let T := fun x : PhysicalNormalizerChannel (EarlyWires Z) × SuffixChannels physicalOrder =>
    M+s<classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f
  have hm : eventMass mu (fun x =>
      (s : ℤ)< |centered M (operationalCollapseTime (sampledSchedule x.1 x.2))| ∨
      (s : ℤ)< |centered M (classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f)|) ≤
      eventMass mu (fun x => L x ∨ (R x ∨ T x)) := by
    apply eventMass_mono
    intro x hx
    rcases hx with hx | hx
    · rcases lt_abs.mp hx with hp | hp
      · right; left
        dsimp [centered,R] at *
        omega
      · left
        dsimp [centered,L] at *
        omega
    · have hl := original_saturation_ge_half (sampledSchedule x.1 x.2) M (by omega) d f
      have hnon : (0 : ℤ)≤centered M
          (classicalSaturationTime (sampledSchedule x.1 x.2) (Nat.succ_pos n) d f) := by
        dsimp [centered]
        omega
      rw [abs_of_nonneg hnon] at hx
      right; right
      dsimp [centered,T] at *
      omega
  have hu : eventMass mu (fun x => L x ∨ (R x ∨ T x)) ≤
      eventMass mu L+(eventMass mu R+eventMass mu T) := by
    exact event_union_three mu L R T
  have hL := original_left_recovery_bound (physicalOrder:=physicalOrder) M delta s hN hM
  have hR := original_right_recovery_bound (physicalOrder:=physicalOrder) M delta s hN hdelta hs hM
  have hT := original_right_saturation_bound (physicalOrder:=physicalOrder) d f M delta s hN hdelta hs hM
  have hsum := add_le_add hL (add_le_add hR hT)
  calc
    _ ≤ eventMass mu L+(eventMass mu R+eventMass mu T) := hm.trans hu
    _ ≤ 2*((2 : ℝ)⁻¹)^s/productDenom+
        (2*((2 : ℝ)⁻¹)^s+2*((2 : ℝ)⁻¹)^s/productDenom) := hsum
    _ = tailEnvelope s := by unfold tailEnvelope; ring

section Varying
variable {Zi : ℕ → Type} [∀j,Fintype (Zi j)] [∀j,DecidableEq (Zi j)]
  {ni : ℕ → ℕ}

/-- Earned tightness for arbitrary varying ORIGINAL source carriers/orders.
Only the actual eventual parity/size identity is supplied, not a tail law.
The cutoff s is shared by every sufficiently large M and both coordinates. -/
theorem original_centered_tightness (delta : ℕ) (hdelta : delta≤1)
    (orders : ∀M,EarlyWires (Zi M) ≃ Fin (ni M+1))
    (hN : ∀ᶠM in atTop,ni M+1=2*M+delta)
    (d : ∀M,Unit → Bool) (f : ∀M,Fin 0 → Bool) :
    ∀epsilon : ℝ,0 < epsilon → ∃s : ℕ,1≤s ∧ ∀ᶠM in atTop,
      eventMass (scheduleLaw (order:=orders M)) (fun x =>
        (s : ℤ)< |centered M (operationalCollapseTime (sampledSchedule x.1 x.2))| ∨
        (s : ℤ)< |centered M (classicalSaturationTime (sampledSchedule x.1 x.2)
          (Nat.succ_pos (ni M)) (d M) (f M))|) < epsilon := by
  intro epsilon hepsilon
  have he := tailEnvelope_tendsto.eventually (gt_mem_nhds hepsilon)
  obtain ⟨s,hs,heps⟩ := ((eventually_ge_atTop 1).and he).exists
  refine ⟨s,hs,?_⟩
  filter_upwards [hN,eventually_ge_atTop s] with M hNM hM
  exact (original_joint_centered_tail (physicalOrder:=orders M) (d M) (f M)
    M delta s hNM hdelta hs hM).trans_lt heps

end Varying

#print axioms tailEnvelope_tendsto
#print axioms actual_rank_event
#print axioms original_recovery_left_rank_bound
#print axioms original_saturation_right_rank_sum
#print axioms original_saturation_ge_half
#print axioms original_left_recovery_bound
#print axioms original_right_saturation_bound
#print axioms original_right_recovery_bound
#print axioms original_joint_centered_tail
#print axioms original_centered_tightness

end SixBirdsBH.Limits.OrderingTightness

