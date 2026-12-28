import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryFinite
import SixBirdsBH.Limits.OptimizedBudget.BudgetConvergence
import SixBirdsBH.Limits.OptimizedBudget.VolumeRate

/-! Original high-formation profiles for EVERY fixed finite diary, including
an empty diary. The actual source has |F|/N->1, and its blank fraction is
DERIVED from the physical wire count. All threshold bounds use the same
positive current prefix of the original schedule law. No mean, count rate,
variance or probability limit is assumed at these physical exports.
Clock zero and end-clock tau=1 are separate accepted regimes. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open FixedDiaryRates
universe u
variable {D : Type u} [Fintype D] [DecidableEq D]
  {F Z : ℕ→Type u} [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires D (F j) (Z j)≃Fin (n j+1)}
include order

private theorem physical_card (j : ℕ) :
    Fintype.card (ClassicalWires D (F j) (Z j))=n j+1 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (order j)

private theorem fixed_blank_fraction
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    Tendsto (fun j=>(Fintype.card (Z j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun j=>((n j+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hD : Tendsto (fun j=>(Fintype.card D : ℝ)/(n j+1 : ℕ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (Fintype.card D : ℝ)
  have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1)).sub hD).sub hF
  simp only [sub_zero,sub_self] at hr
  apply hr.congr
  intro j
  have hsize : n j+1=Fintype.card D+Fintype.card (F j)+Fintype.card (Z j) := by
    rw [←physical_card (order:=order) j]
    simp [ClassicalWires,Fintype.card_sum,Nat.add_assoc]
  have hs : ((n j+1 : ℕ) : ℝ)=(Fintype.card D : ℝ)+Fintype.card (F j)+Fintype.card (Z j) := by
    exact_mod_cast hsize
  have hn : ((n j+1 : ℕ) : ℝ)≠0 := by positivity
  field_simp [hn]
  linarith

private def chosenRows (D : Type u) [Fintype D] (quantum : Bool) : ℕ :=
  if quantum then 2*Fintype.card D else Fintype.card D

private def chosenBudget (quantum : Bool) (j : ℕ) (S : LegalSchedule (order j))
    (c : EvaporationClock (n j+1)) : ℕ :=
  if quantum then coherentBudget S c else descriptiveBudget S c

private def tupleCenter (ell h : ℕ) : ℝ := (h : ℝ)*((4 : ℝ)^ell-1)/(4 : ℝ)^ell

private theorem chosen_lower (quantum : Bool) (j : ℕ)
    (c : EvaporationClock (n j+1)) (hc : 0<c.val) (hm : 0<Fintype.card D)
    (hN : chosenRows D quantum≤Fintype.card (ClassicalWires D (F j) (Z j)))
    (b : ℕ) (hh : 0<(interiorSet (order:=order j) c).card)
    (hb : b≤(interiorSet (order:=order j) c).card)
    (hfrac : (b : ℝ)/(interiorSet (order:=order j) c).card≤1-1/(4 : ℝ)^(chosenRows D quantum)) :
    eventMass (scheduleLaw (order:=order j))
      (fun x=>chosenBudget quantum j (sampledSchedule x.1 x.2) c≤b)≤
        lowerEntropyEnvelope (chosenRows D quantum) (interiorSet (order:=order j) c).card
          (Fintype.card (Z j)) b := by
  cases quantum
  · simpa only [chosenRows,chosenBudget,Bool.false_eq_true,if_false] using
      original_classical_lower_entropy (order:=order j) c hc hm hN b hh hb hfrac
  · simpa only [chosenRows,chosenBudget,if_true] using
      original_coherent_lower_entropy (order:=order j) c hc hm hN b hh hb hfrac

private theorem chosen_upper (quantum : Bool) (j : ℕ)
    (c : EvaporationClock (n j+1)) (hc : 0<c.val)
    (hN : chosenRows D quantum≤Fintype.card (ClassicalWires D (F j) (Z j)))
    (epsilon : ℝ) (he : 0<epsilon) :
    eventMass (scheduleLaw (order:=order j))
      (fun x=>tupleCenter (chosenRows D quantum) (interiorSet (order:=order j) c).card+epsilon<
        (chosenBudget quantum j (sampledSchedule x.1 x.2) c : ℝ))≤
      carrierPenalty (chosenRows D quantum)*
        (((interiorSet (order:=order j) c).card : ℝ)*((4 : ℝ)^(chosenRows D quantum)-1)/
          ((4 : ℝ)^(chosenRows D quantum))^2)/epsilon^2 := by
  cases quantum
  · simpa only [chosenRows,chosenBudget,Bool.false_eq_true,if_false,tupleCenter,mul_div_assoc] using
      original_classical_centered_upper_tail (order:=order j) c hc hN epsilon he
  · simpa only [chosenRows,chosenBudget,if_true,tupleCenter,mul_div_assoc] using
      original_coherent_centered_upper_tail (order:=order j) c hc hN epsilon he

private theorem fixed_profile_positive_diary (quantum : Bool) (hm : 0<Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀epsilon : ℝ,0<epsilon→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>epsilon < |(chosenBudget quantum j (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-1/(4 : ℝ)^(chosenRows D quantum))*(1-tau)|)) atTop (𝓝 0) := by
  let ell := chosenRows D quantum
  let H (j : ℕ) : ℕ := (interiorSet (order:=order j) (c j)).card
  have hell : 0<ell := by
    cases quantum
    · simpa [ell,chosenRows] using hm
    · simpa [ell,chosenRows] using Nat.mul_pos (by decide : 0<2) hm
  have ha : 0<1-tau := sub_pos.mpr htau
  have hQ : (1 : ℝ)<(4 : ℝ)^ell := by
    have hn : (4 : ℕ)≤4^ell := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(4 : ℕ)) (by omega : 1≤ell)
    have hr : (4 : ℝ)≤4^ell := by exact_mod_cast hn
    linarith
  have hQp : 0<(4 : ℝ)^ell := by positivity
  have hp0 : 0<1-1/(4 : ℝ)^ell := by
    have hi := (div_lt_one hQp).mpr hQ
    linarith
  have hp1 : 1-1/(4 : ℝ)^ell<1 := by
    have hi : 0<1/(4 : ℝ)^ell := by positivity
    linarith
  have hHle : ∀j,H j≤n j+1 := by
    intro j
    exact (Finset.card_le_univ _).trans_eq (physical_card (order:=order) j)
  have hH : Tendsto (fun j=>(H j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 (1-tau)) := by
    simpa only [H,interiorSet_card] using hole_fraction_limit (fun j=>n j+1)
      (fun j=>(c j).val) hN (fun j=>Nat.le_of_lt_succ (c j).isLt) tau ht
  have hHp : ∀ᶠ j in atTop,0<H j := by
    filter_upwards [hH.eventually (lt_mem_nhds ha)] with j hj
    by_contra hn
    have hz : H j=0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hj
  have hsize : ∀ᶠ j in atTop,ell≤Fintype.card (ClassicalWires D (F j) (Z j)) := by
    filter_upwards [hN.eventually_ge_atTop ell] with j hj
    simpa only [physical_card (order:=order) j] using hj
  have hz := fixed_blank_fraction (order:=order) hN hF
  refine budget_converges_from_floor_tails
    (fun j=>PhysicalNormalizerChannel (ClassicalWires D (F j) (Z j)) × SuffixChannels (order j))
    (fun j=>scheduleLaw (order:=order j))
    (fun j x=>chosenBudget quantum j (sampledSchedule x.1 x.2) (c j))
    (fun j=>n j+1) hN ((1-1/(4 : ℝ)^ell)*(1-tau)) (1-tau)
    (mul_pos hp0 ha).le (by simpa only [one_mul] using mul_lt_mul_of_pos_right hp1 ha) ?_ ?_
  · intro beta hbeta hbelow
    let b (j : ℕ) := Nat.floor (beta*((n j+1 : ℕ) : ℝ))
    have hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    have hfrac : beta/(1-tau)<1-1/(4 : ℝ)^ell := (div_lt_iff₀ ha).mpr hbelow
    have hratio : Tendsto (fun j=>(b j : ℝ)/(H j : ℝ)) atTop (𝓝 (beta/(1-tau))) := by
      have hr := hb.div hH (ne_of_gt ha)
      apply hr.congr'
      filter_upwards [hHp] with j hj
      have hNj : ((n j+1 : ℕ) : ℝ)≠0 := by positivity
      have hHj : (H j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hj
      change ((b j : ℝ)/(n j+1 : ℕ))/((H j : ℝ)/(n j+1 : ℕ))=(b j : ℝ)/(H j : ℝ)
      field_simp [hNj,hHj]
    have hs := lower_entropy_envelope_limit ell hell (fun j=>n j+1) H
      (fun j=>Fintype.card (Z j)) b tau beta hN hHle htau hH hz hb hbeta.1 hbelow
    apply squeeze_zero' (Eventually.of_forall (fun j=>eventMass_nonneg _ _)) _ hs
    filter_upwards [hHp,hsize,hratio.eventually (gt_mem_nhds hfrac)] with j hj hsj hfj
    have hHj : (0 : ℝ)<H j := by exact_mod_cast hj
    have hbj : b j≤H j := by
      have hr : (b j : ℝ)/(H j : ℝ)≤1 := hfj.le.trans hp1.le
      exact_mod_cast (div_le_one hHj).mp hr
    exact chosen_lower quantum j (c j) (hc j) hm hsj (b j) hj hbj hfj.le
  · intro beta hbeta habove
    let b (j : ℕ) := Nat.floor (beta*((n j+1 : ℕ) : ℝ))
    let rho : ℝ := (1-1/(4 : ℝ)^ell)*(1-tau)
    let delta : ℝ := (beta-rho)/2
    have hd : 0<delta := by dsimp [delta,rho]; linarith
    have hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp (tendsto_natCast_atTop_atTop.comp hN)
    have hcenter : Tendsto (fun j=>tupleCenter ell (H j)/(n j+1 : ℕ)) atTop (𝓝 rho) := by
      have he := hH.mul_const (1-1/(4 : ℝ)^ell)
      have hid : (1-tau)*(1-1/(4 : ℝ)^ell)=rho := by dsimp [rho]; ring
      rw [hid] at he
      apply he.congr
      intro j
      unfold tupleCenter
      field_simp [ne_of_gt hQp]
      <;> ring
    have hs := chebyshev_envelope_limit ell (fun j=>n j+1) H delta hN hHle hd
    apply squeeze_zero' (Eventually.of_forall (fun j=>eventMass_nonneg _ _)) _ hs
    filter_upwards [hsize,(hb.sub hcenter).eventually
      (lt_mem_nhds (show delta<beta-rho by dsimp [delta]; linarith))] with j hsj hj
    have hNj : (0 : ℝ)<(n j+1 : ℕ) := by positivity
    have hcb : tupleCenter ell (H j)+delta*((n j+1 : ℕ) : ℝ)≤(b j : ℝ) := by
      have hh : delta<((b j : ℝ)-tupleCenter ell (H j))/(n j+1 : ℕ) := by
        simpa only [Pi.sub_apply,sub_div] using hj
      have hg := (lt_div_iff₀ hNj).mp hh
      linarith
    have hmono := eventMass_mono (scheduleLaw (order:=order j))
      (fun x=>b j<chosenBudget quantum j (sampledSchedule x.1 x.2) (c j))
      (fun x=>tupleCenter ell (H j)+delta*((n j+1 : ℕ) : ℝ)<
        (chosenBudget quantum j (sampledSchedule x.1 x.2) (c j) : ℝ)) (by
        intro x hx
        have hxR : (b j : ℝ)<chosenBudget quantum j (sampledSchedule x.1 x.2) (c j) := by exact_mod_cast hx
        exact hcb.trans_lt hxR)
    have hf := chosen_upper (order:=order) quantum j (c j) (hc j) hsj
      (delta*((n j+1 : ℕ) : ℝ)) (mul_pos hd hNj)
    exact hmono.trans (by simpa only [chebyshevEnvelope,ell,H] using hf)

/-- Fixed actual D, arbitrary growing formation/blank carriers. All diary Z
logicals share ONE optimized subset. Empty D is earned by actual budget0. -/
theorem original_fixed_diary_classical_highformation_profile
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀epsilon : ℝ,0<epsilon→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>epsilon < |(descriptiveBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-1/(4 : ℝ)^Fintype.card D)*(1-tau)|)) atTop (𝓝 0) := by
  by_cases hm : Fintype.card D=0
  · letI : IsEmpty D := Fintype.card_eq_zero_iff.mp hm
    intro epsilon he
    have hzero (j : ℕ) (x : PhysicalNormalizerChannel (ClassicalWires D (F j) (Z j)) ×
        SuffixChannels (order j)) : descriptiveBudget (sampledSchedule x.1 x.2) (c j)=0 :=
      (DiaryTuples.empty_diary_budgets _ _).1
    simpa [hm,hzero,eventMass,not_lt_of_ge he.le] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0 : ℝ)) atTop (𝓝 0))
  · simpa only [chosenRows,chosenBudget,Bool.false_eq_true,if_false] using
      fixed_profile_positive_diary (order:=order) false (Nat.pos_of_ne_zero hm) c hc tau hN htau ht hF

/-- Same fixed-diary classical profile in the original operational semantics. -/
theorem original_fixed_diary_operational_highformation_profile
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀epsilon : ℝ,0<epsilon→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>epsilon < |(operationalBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-1/(4 : ℝ)^Fintype.card D)*(1-tau)|)) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using
    original_fixed_diary_classical_highformation_profile (order:=order) c hc tau hN htau ht hF

/-- Fixed actual D coherent profile. ALL 2|D| X/Z logicals share one optimized
union, retaining the original reference/formation criterion in the finite law. -/
theorem original_fixed_diary_coherent_highformation_profile
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀epsilon : ℝ,0<epsilon→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>epsilon < |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-1/(4 : ℝ)^(2*Fintype.card D))*(1-tau)|)) atTop (𝓝 0) := by
  by_cases hm : Fintype.card D=0
  · letI : IsEmpty D := Fintype.card_eq_zero_iff.mp hm
    intro epsilon he
    have hzero (j : ℕ) (x : PhysicalNormalizerChannel (ClassicalWires D (F j) (Z j)) ×
        SuffixChannels (order j)) : coherentBudget (sampledSchedule x.1 x.2) (c j)=0 :=
      (DiaryTuples.empty_diary_budgets _ _).2.2
    simpa [hm,hzero,eventMass,not_lt_of_ge he.le] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0 : ℝ)) atTop (𝓝 0))
  · simpa only [chosenRows,chosenBudget,if_true] using
      fixed_profile_positive_diary (order:=order) true (Nat.pos_of_ne_zero hm) c hc tau hN htau ht hF

end SixBirdsBH.Limits.OptimizedBudget
