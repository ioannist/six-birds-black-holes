import SixBirdsBH.Limits.OptimizedBudget.TupleLowerRates
import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryFinite

/-! Actual fixed-diary lower CDF thresholds at arbitrary formation fraction
kappa < 1. Blank and interior fractions are derived from the original wire
cardinality and current clock. All finite entropy-bound hypotheses hold
eventually, including for budget sequences with limiting ratio beta=0.
No upper profile, replacement ensemble or probability-limit premise occurs.
Clock zero, empty diaries and the terminal normalized clock remain separate.
-/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.TupleLowerProfile
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.FinalChannelSource SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open FixedDiaryRates TupleLowerRates
universe u
variable {D : Type u} [Fintype D] [DecidableEq D]
  {F Z : ℕ→Type u} [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires D (F j) (Z j)≃Fin (n j+1)}
include order

private theorem physical_card (j : ℕ) :
    Fintype.card (ClassicalWires D (F j) (Z j))=n j+1 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (order j)

/-- The fixed diary consumes a vanishing fraction; formation and blanks
retain their DISTINCT actual carriers throughout the derivation. -/
private theorem blank_fraction (kappa : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    Tendsto (fun j=>(Fintype.card (Z j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 (1-kappa)) := by
  have hi : Tendsto (fun j=>((n j+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hD : Tendsto (fun j=>(Fintype.card D : ℝ)/(n j+1 : ℕ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (Fintype.card D : ℝ)
  have hr := ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1 : ℝ)) atTop (𝓝 1)).sub hD).sub hF
  simp only [sub_zero] at hr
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

private theorem chosen_finite_lower (quantum : Bool) (j : ℕ)
    (c : EvaporationClock (n j+1)) (hc : 0 < c.val) (hm : 0 < Fintype.card D)
    (hN : chosenRows D quantum ≤ Fintype.card (ClassicalWires D (F j) (Z j)))
    (b : ℕ) (hh : 0 < (interiorSet (order:=order j) c).card)
    (hb : b ≤ (interiorSet (order:=order j) c).card)
    (hfrac : (b : ℝ)/(interiorSet (order:=order j) c).card ≤ 1-1/(4 : ℝ)^(chosenRows D quantum)) :
    eventMass (scheduleLaw (order:=order j))
      (fun x=>chosenBudget quantum j (sampledSchedule x.1 x.2) c ≤ b) ≤ lowerEntropyEnvelope (chosenRows D quantum) (interiorSet (order:=order j) c).card
          (Fintype.card (Z j)) b := by
  cases quantum
  · simpa only [chosenRows,chosenBudget,Bool.false_eq_true,if_false] using
      original_classical_lower_entropy (order:=order j) c hc hm hN b hh hb hfrac
  · simpa only [chosenRows,chosenBudget,if_true] using
      original_coherent_lower_entropy (order:=order j) c hc hm hN b hh hb hfrac

private theorem chosen_lower_cdf (quantum : Bool) (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ→ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0 ≤ beta) (hbelow : beta < tupleProfile (chosenRows D quantum) tau kappa) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>chosenBudget quantum j (sampledSchedule x.1 x.2) (c j) ≤ b j)) atTop (𝓝 0) := by
  let ell := chosenRows D quantum
  let H (j : ℕ) : ℕ := (interiorSet (order:=order j) (c j)).card
  have hell : 0 < ell := by
    cases quantum
    · simpa only [ell,chosenRows,Bool.false_eq_true,if_false] using hm
    · simpa only [ell,chosenRows,if_true] using Nat.mul_pos (by decide : 0 < 2) hm
  have ha : 0 < 1-tau := sub_pos.mpr htau
  have hpeak : 1-1/(4 : ℝ)^ell < 1 := by
    have hp : 0 < 1/(4 : ℝ)^ell := by positivity
    linarith
  have hfrac : beta/(1-tau) < 1-1/(4 : ℝ)^ell := by
    apply (div_lt_iff₀ ha).mpr
    exact hbelow.trans ((tuple_profile_range ell hell tau kappa htau hkappa).2)
  have hHle : ∀j,H j ≤ n j+1 := by
    intro j
    exact (Finset.card_le_univ _).trans_eq (physical_card (order:=order) j)
  have hH : Tendsto (fun j=>(H j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 (1-tau)) := by
    simpa only [H,interiorSet_card] using hole_fraction_limit (fun j=>n j+1)
      (fun j=>(c j).val) hN (fun j=>Nat.le_of_lt_succ (c j).isLt) tau ht
  have hHp : ∀ᶠ j in atTop,0 < H j := by
    filter_upwards [hH.eventually (lt_mem_nhds ha)] with j hj
    by_contra hn
    have hz : H j=0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hj
  have hsize : ∀ᶠ j in atTop,ell ≤ Fintype.card (ClassicalWires D (F j) (Z j)) := by
    filter_upwards [hN.eventually_ge_atTop ell] with j hj
    simpa only [physical_card (order:=order) j] using hj
  have hZ := blank_fraction (order:=order) kappa hN hF
  have hratio : Tendsto (fun j=>(b j : ℝ)/(H j : ℝ)) atTop (𝓝 (beta/(1-tau))) := by
    have hr := hb.div hH (ne_of_gt ha)
    apply hr.congr'
    filter_upwards [hHp] with j hj
    have hNj : ((n j+1 : ℕ) : ℝ)≠0 := by positivity
    have hHj : (H j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hj
    change ((b j : ℝ)/(n j+1 : ℕ))/((H j : ℝ)/(n j+1 : ℕ))=(b j : ℝ)/(H j : ℝ)
    field_simp [hNj,hHj]
  have henvelope := below_profile_envelope_limit ell hell (fun j=>n j+1) H
    (fun j=>Fintype.card (Z j)) b tau kappa beta hN hHle htau hkappa hH hZ hb hbeta hbelow
  apply squeeze_zero' (Eventually.of_forall (fun j=>event_mass_nonneg _ _)) _ henvelope
  filter_upwards [hHp,hsize,hratio.eventually (gt_mem_nhds hfrac)] with j hj hsj hfj
  have hHj : (0 : ℝ) < H j := by exact_mod_cast hj
  have hbj : b j ≤ H j := by
    have hr : (b j : ℝ)/(H j : ℝ) ≤ 1 := hfj.le.trans hpeak.le
    exact_mod_cast (div_le_one hHj).mp hr
  exact chosen_finite_lower quantum j (c j) (hc j) hm hsj (b j) hj hbj hfj.le

/-- Descriptive optimized budgets, with ALL diary Z rows sharing one subset. -/
theorem original_fixed_diary_classical_lower_cdf (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ→ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0 ≤ beta) (hbelow : beta < tupleProfile (Fintype.card D) tau kappa) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j) ≤ b j)) atTop (𝓝 0) := by
  simpa only [chosenRows,chosenBudget,Bool.false_eq_true,if_false] using
    chosen_lower_cdf (order:=order) false hm c hc b tau kappa beta hN htau hkappa ht hF hb hbeta hbelow

theorem original_fixed_diary_operational_lower_cdf (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ→ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0 ≤ beta) (hbelow : beta < tupleProfile (Fintype.card D) tau kappa) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>operationalBudget (sampledSchedule x.1 x.2) (c j) ≤ b j)) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using original_fixed_diary_classical_lower_cdf
    (order:=order) hm c hc b tau kappa beta hN htau hkappa ht hF hb hbeta hbelow

/-- Coherent optimized budgets retain the original joint reference/formation
criterion and all X/Z rows share the same physical access subset. -/
theorem original_fixed_diary_coherent_lower_cdf (hm : 0 < Fintype.card D)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0 < (c j).val)
    (b : ℕ→ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau < 1) (hkappa : kappa < 1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hF : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0 ≤ beta) (hbelow : beta < tupleProfile (2*Fintype.card D) tau kappa) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>coherentBudget (sampledSchedule x.1 x.2) (c j) ≤ b j)) atTop (𝓝 0) := by
  simpa only [chosenRows,chosenBudget,if_true] using
    chosen_lower_cdf (order:=order) true hm c hc b tau kappa beta hN htau hkappa ht hF hb hbeta hbelow

end SixBirdsBH.Limits.OptimizedBudget.TupleLowerProfile
