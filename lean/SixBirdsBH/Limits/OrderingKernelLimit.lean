import SixBirdsBH.Limits.OrderingProductLimit
import SixBirdsBH.Limits.OrderingMarginalReturn

/-! Fixed-length kernels and exact two-cut returns for ONE final physical
channel. Finite kernels are explicit recursions, and their actual-law return
is derived from physical local averaging preserving the earlier rank event.
The limiting recursion is earned by finite sums/products of coefficient
limits; no Markov, independence, or limiting-law premise is supplied. -/
noncomputable section
open scoped BigOperators Topology Matrix CharTwo
open Filter
namespace SixBirdsBH.Limits.OrderingKernelLimit
open SixBirdsBH.Limits.OrderingIsotropic SixBirdsBH.Limits.OrderingHistory
open SixBirdsBH.Limits.OrderingCutDistribution SixBirdsBH.Limits.OrderingProductLimit
open SixBirdsBH.Limits.OrderingMarginalReturn

/-- Rank loss j in the large-hole limit. -/
def limitTransition (d j : ℕ) : ℝ :=
  if j=0 then (4 : ℝ)⁻¹^d else
  if j=1 then 3*((2 : ℝ)^d-1)/(4 : ℝ)^d else
  if j=2 then ((2 : ℝ)^d-1)*((2 : ℝ)^d-2)/(4 : ℝ)^d else 0

private theorem normalized_transition (h d j : ℕ) :
    transitionProbability h d j =
      if j=0 then (1-(4 : ℝ)^d*(4 : ℝ)⁻¹^h)/
        ((4 : ℝ)^d*(1-(4 : ℝ)⁻¹^h)) else
      if j=1 then 3*((2 : ℝ)^d-1)/((4 : ℝ)^d*(1-(4 : ℝ)⁻¹^h)) else
      if j=2 then ((2 : ℝ)^d-1)*((2 : ℝ)^d-2)/
        ((4 : ℝ)^d*(1-(4 : ℝ)⁻¹^h)) else 0 := by
  by_cases hh : h=0
  · subst h
    simp [transitionProbability,p0,p1,p2]
  have hp : (4 : ℝ)^h-1 ≠ 0 := by
    have : 1 < (4 : ℝ)^h := one_lt_pow₀ (by norm_num) hh
    linarith
  have hpow : (4 : ℝ)^h ≠ 0 := by positivity
  have hn : 1-(4 : ℝ)⁻¹^h ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hh))
  simp only [inv_pow] at hn
  unfold transitionProbability
  split_ifs <;> simp only [p0,p1,p2,inv_pow]
  all_goals field_simp [hp,hpow,hn] <;> ring

/-- Exact one-step large-hole limit for every rank-loss value, including
the zero values outside j=0,1,2. -/
theorem transitionProbability_limit (d j : ℕ) :
    Tendsto (fun h : ℕ => transitionProbability h d j) atTop
      (𝓝 (limitTransition d j)) := by
  have hz : Tendsto (fun h : ℕ => (4 : ℝ)⁻¹^h) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hden : Tendsto (fun h : ℕ => (4 : ℝ)^d*(1-(4 : ℝ)⁻¹^h)) atTop
      (𝓝 ((4 : ℝ)^d)) := by
    simpa only [sub_zero,mul_one] using
      (tendsto_const_nhds (x:=(4 : ℝ)^d)).mul
        ((tendsto_const_nhds (x:=(1 : ℝ))).sub hz)
  have hn0 : Tendsto (fun h : ℕ => 1-(4 : ℝ)^d*(4 : ℝ)⁻¹^h) atTop
      (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds (x:=(1 : ℝ))).sub (hz.const_mul ((4 : ℝ)^d))
  have h0 := hn0.div hden (by positivity)
  have h1 := (tendsto_const_nhds (x:=3*((2 : ℝ)^d-1))).div hden (by positivity)
  have h2 := (tendsto_const_nhds (x:=((2 : ℝ)^d-1)*((2 : ℝ)^d-2))).div hden
    (by positivity)
  simp only [mul_zero,sub_zero,mul_one,zero_mul,one_div,←inv_pow] at h0 h1 h2
  by_cases hj0 : j=0
  · simpa only [normalized_transition,limitTransition,hj0,if_true] using h0
  by_cases hj1 : j=1
  · simpa only [normalized_transition,limitTransition,hj0,hj1,if_false,if_true] using h1
  by_cases hj2 : j=2
  · simpa only [normalized_transition,limitTransition,hj0,hj1,hj2,if_false,if_true] using h2
  simpa only [normalized_transition,limitTransition,hj0,hj1,hj2,if_false] using
    (tendsto_const_nhds (x:=(0 : ℝ)))

theorem limitTransition_nonnegative (d j : ℕ) : 0 ≤ limitTransition d j := by
  have hp : 1 ≤ (2 : ℝ)^d := one_le_pow₀ (by norm_num)
  by_cases hd : d=0
  · subst d
    unfold limitTransition
    split_ifs <;> norm_num
  have hp2 : 2 ≤ (2 : ℝ)^d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ d)
  unfold limitTransition
  have hp1' : 0 ≤ (2 : ℝ)^d-1 := sub_nonneg.mpr hp
  have hp2' : 0 ≤ (2 : ℝ)^d-2 := sub_nonneg.mpr hp2
  split_ifs <;> positivity

theorem limitTransition_total (d : ℕ) :
    limitTransition d 0+limitTransition d 1+limitTransition d 2=1 := by
  have hp : (4 : ℝ)^d=((2 : ℝ)^d)^2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]
    congr 1
    omega
  simp only [limitTransition,if_true,show ¬(1 : ℕ)=0 by decide,
    show ¬(2 : ℕ)=0 by decide,show ¬(2 : ℕ)=1 by decide,if_false,inv_pow]
  rw [hp]
  field_simp
  <;> ring

/-- h is the starting hole size, L the number of emitted wires. The
physical applicability theorem below restricts L≤h. -/
def finiteKernel (h : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0,a,b => if b=a then 1 else 0
  | L+1,a,b =>
      finiteKernel h L a b*transitionProbability (h-L) b 0+
      finiteKernel h L a (b+1)*transitionProbability (h-L) (b+1) 1+
      finiteKernel h L a (b+2)*transitionProbability (h-L) (b+2) 2

def limitKernel : ℕ → ℕ → ℕ → ℝ
  | 0,a,b => if b=a then 1 else 0
  | L+1,a,b =>
      limitKernel L a b*limitTransition b 0+
      limitKernel L a (b+1)*limitTransition (b+1) 1+
      limitKernel L a (b+2)*limitTransition (b+2) 2

private theorem subtract_fixed_tendsto (L : ℕ) :
    Tendsto (fun h : ℕ => h-L) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop (b+L)).mono (fun h hh => by omega)

/-- All intermediate ranks in this recursion are on the SAME finite
rank-loss chain. No fresh channel is sampled at an intermediate cut. -/
theorem finiteKernel_limit (L a b : ℕ) :
    Tendsto (fun h : ℕ => finiteKernel h L a b) atTop (𝓝 (limitKernel L a b)) := by
  induction L generalizing a b with
  | zero => exact tendsto_const_nhds
  | succ L ih =>
    exact (((ih a b).mul ((transitionProbability_limit b 0).comp
      (subtract_fixed_tendsto L))).add
      ((ih a (b+1)).mul ((transitionProbability_limit (b+1) 1).comp
        (subtract_fixed_tendsto L)))).add
      ((ih a (b+2)).mul ((transitionProbability_limit (b+2) 2).comp
        (subtract_fixed_tendsto L)))

/-- Finite kernels never introduce ranks beyond the deterministic physical
loss interval. This is structural, even before physical applicability. -/
theorem finiteKernel_eq_zero_of_unreachable (h L a b : ℕ)
    (hab : a < b ∨ b+2*L < a) : finiteKernel h L a b=0 := by
  induction L generalizing b with
  | zero =>
    have hne : b≠a := by omega
    simp only [finiteKernel,if_neg hne]
  | succ L ih =>
    rw [finiteKernel,ih b (by omega),ih (b+1) (by omega),ih (b+2) (by omega)]
    ring

theorem limitKernel_eq_zero_of_unreachable (L a b : ℕ)
    (hab : a < b ∨ b+2*L < a) : limitKernel L a b=0 := by
  exact tendsto_nhds_unique (finiteKernel_limit L a b)
    (tendsto_const_nhds.congr' (Eventually.of_forall
      (fun h => (finiteKernel_eq_zero_of_unreachable h L a b hab).symm)))

theorem limitKernel_nonnegative (L a b : ℕ) : 0 ≤ limitKernel L a b := by
  induction L generalizing a b with
  | zero => dsimp only [limitKernel]; split_ifs <;> norm_num
  | succ L ih =>
    exact add_nonneg (add_nonneg (mul_nonneg (ih a b) (limitTransition_nonnegative b 0))
      (mul_nonneg (ih a (b+1)) (limitTransition_nonnegative (b+1) 1)))
      (mul_nonneg (ih a (b+2)) (limitTransition_nonnegative (b+2) 2))

/-- Scalar factor appearing in the actual two-cut law, with the first cut
in parity-centered local coordinates. -/
theorem local_two_cut_limit (r d L b : ℕ) :
    Tendsto (fun e : ℕ => cutMass (r+d+2*e) (r+e) d *
      finiteKernel (d+e) L d b) atTop
      (𝓝 ((C*(2 : ℝ)⁻¹^(r*d)/(cProd r*cProd d))*limitKernel L d b)) := by
  exact (local_cutMass_limit r d).mul ((finiteKernel_limit L d b).comp
    (tendsto_atTop_mono (fun e => by change e ≤ d+e; omega) tendsto_id))

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingSupport
open SixBirdsBH.Limits.OrderingRank
attribute [local instance] Classical.propDecidable

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {n : ℕ} (order : W ≃ Fin (n+1))

private def currentSet (c : ℕ) (hc : c≤n+1) : Finset W :=
  interiorSet (order:=order) ⟨c,by omega⟩

private def currentWire (c : ℕ) (hc : c<n+1) : ↥(currentSet order c (by omega)) :=
  ⟨order.symm ⟨c,hc⟩,by simp [currentSet,interiorSet]⟩

private theorem current_card (c : ℕ) (hc : c≤n+1) :
    (currentSet order c hc).card=n+1-c := interiorSet_card _

private theorem next_set (c : ℕ) (hc : c<n+1) :
    (currentSet order c (by omega)).erase (currentWire order c hc).val=
      currentSet order (c+1) (by omega) := by
  ext w
  have he : w=order.symm ⟨c,hc⟩ ↔ (order w).val=c := by
    constructor
    · intro h; subst w; simp
    · intro h; apply order.injective; apply Fin.ext; simpa using h
  simp only [currentSet,currentWire,interiorSet,Finset.mem_erase,Finset.mem_filter,
    Finset.mem_univ,true_and,ne_eq,he]
  omega

private theorem current_dimension (c : ℕ) (hc : c≤n+1) (C : PhysicalNormalizerChannel W) :
    cutDimension (currentSet order c hc) C=holeRank order C c :=
  (holeRank_eq_finrank_intersection C ⟨c,by omega⟩).symm

private theorem earlier_rank_invariant (c y : ℕ) (hcy : c≤y) (hy : y≤n+1)
    (B : PhysicalNormalizerChannel ↥(currentSet order y hy))
    (C : PhysicalNormalizerChannel W) :
    holeRank order (channelMul (liftChannel (currentSet order y hy) B) C) c=
      holeRank order C c := by
  have hsubset : currentSet order y hy⊆currentSet order c (by omega) := by
    intro w hw
    simp only [currentSet,interiorSet,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
    omega
  have h := cut_dimension_invariant (currentSet order y hy)
    (currentSet order c (by omega)) hsubset B C
  simpa only [current_dimension] using h

/-- Actual two-cut event mass under one uniform FINAL physical channel.
The original evolving source's ordering observables use this same channel. -/
def twoCutMass (c L a b : ℕ) : ℝ :=
  eventMass (uniformChannelLaw (W:=W)) (fun C =>
    holeRank order C c=a ∧ holeRank order C (c+L)=b)

private theorem two_cut_incoming (c L a b : ℕ) (hL : c+L<n+1) (j : Fin 3) :
    eventMass (uniformChannelLaw (W:=W)) (fun C =>
      holeRank order C c=a ∧ holeRank order C (c+L)=b+j.val ∧
      holeRank order C (c+L+1)=b) =
    transitionProbability (n+1-(c+L)) (b+j.val) j.val *
      twoCutMass order c L a (b+j.val) := by
  have h := invariant_history_transition (currentSet order (c+L) (by omega))
    (currentWire order (c+L) hL) (fun C => holeRank order C c=a)
    (fun B C => by dsimp only; rw [earlier_rank_invariant order c (c+L) (by omega) (by omega) B C])
    (b+j.val) j.val
  rw [current_card,next_set] at h
  have he (C : PhysicalNormalizerChannel W) :
      (holeRank order C c=a ∧ cutDimension (currentSet order (c+L) (by omega)) C=b+j.val ∧
        cutDimension (currentSet order (c+L+1) (by omega)) C+j.val=b+j.val) ↔
      (holeRank order C c=a ∧ holeRank order C (c+L)=b+j.val ∧
        holeRank order C (c+L+1)=b) := by
    simp only [current_dimension,Nat.add_right_cancel_iff]
  have he' (C : PhysicalNormalizerChannel W) :
      (holeRank order C c=a ∧ cutDimension (currentSet order (c+L) (by omega)) C=b+j.val) ↔
      (holeRank order C c=a ∧ holeRank order C (c+L)=b+j.val) := by
    rw [current_dimension]
  simpa only [he,he',twoCutMass] using h

private theorem twoCutMass_recurrence (c L a b : ℕ) (hL : c+L<n+1) :
    twoCutMass order c (L+1) a b =
      twoCutMass order c L a b*transitionProbability (n+1-(c+L)) b 0+
      twoCutMass order c L a (b+1)*transitionProbability (n+1-(c+L)) (b+1) 1+
      twoCutMass order c L a (b+2)*transitionProbability (n+1-(c+L)) (b+2) 2 := by
  have hp : twoCutMass order c (L+1) a b =
      eventMass (uniformChannelLaw (W:=W)) (fun C => holeRank order C c=a ∧
        holeRank order C (c+L)=b ∧ holeRank order C (c+L+1)=b)+
      eventMass (uniformChannelLaw (W:=W)) (fun C => holeRank order C c=a ∧
        holeRank order C (c+L)=b+1 ∧ holeRank order C (c+L+1)=b)+
      eventMass (uniformChannelLaw (W:=W)) (fun C => holeRank order C c=a ∧
        holeRank order C (c+L)=b+2 ∧ holeRank order C (c+L+1)=b) := by
    unfold twoCutMass eventMass
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro C _
    have hl := hole_rank_one_step order (c+L) hL C
    simp only [Nat.add_assoc] at hl ⊢
    by_cases ha : holeRank order C c=a
    · by_cases hb : holeRank order C (c+(L+1))=b
      · have hj : holeRank order C (c+L)=b ∨ holeRank order C (c+L)=b+1 ∨
            holeRank order C (c+L)=b+2 := by omega
        rcases hj with hj|hj|hj <;> simp [ha,hb,hj,Nat.add_assoc]
      · simp [ha,hb,Nat.add_assoc]
    · simp [ha]
  have h0 := two_cut_incoming order c L a b hL (0 : Fin 3)
  have h1 := two_cut_incoming order c L a b hL (1 : Fin 3)
  have h2 := two_cut_incoming order c L a b hL (2 : Fin 3)
  simp only [Fin.val_zero,Nat.add_zero] at h0
  norm_num only [Fin.val_one,show (2 : Fin 3).val=2 from rfl] at h1 h2
  rw [hp,h0,h1,h2]
  ring

/-- Exact actual finite joint-cut law. Conditional probabilities are never
divided by a starting event's mass, so zero-mass events remain included. -/
theorem actual_two_cut_rank_mass (c L a b : ℕ) (hL : c+L≤n+1) :
    twoCutMass order c L a b = cutMass (n+1) c a * finiteKernel (n+1-c) L a b := by
  induction L generalizing b with
  | zero =>
    have hc : c≤n+1 := by omega
    by_cases hb : b=a
    · subst b
      simp only [finiteKernel,if_true,mul_one]
      rw [←actual_cut_rank_mass order c hc a]
      unfold twoCutMass cutRankMass
      simp only [Nat.add_zero,and_self]
    · have he (C : PhysicalNormalizerChannel W) :
          ¬(holeRank order C c=a ∧ holeRank order C c=b) := by
        intro h
        exact hb (by simpa only [Nat.add_zero] using h.2.symm.trans h.1)
      simp [twoCutMass,eventMass,he,finiteKernel,hb]
  | succ L ih =>
    rw [twoCutMass_recurrence order c L a b (by omega),
      ih b (by omega),ih (b+1) (by omega),ih (b+2) (by omega),finiteKernel]
    have he : n+1-(c+L)=(n+1-c)-L := by omega
    rw [he]
    ring

#print axioms transitionProbability_limit
#print axioms limitTransition_nonnegative
#print axioms limitTransition_total
#print axioms finiteKernel_limit
#print axioms finiteKernel_eq_zero_of_unreachable
#print axioms limitKernel_eq_zero_of_unreachable
#print axioms limitKernel_nonnegative
#print axioms local_two_cut_limit
#print axioms actual_two_cut_rank_mass

end SixBirdsBH.Limits.OrderingKernelLimit
