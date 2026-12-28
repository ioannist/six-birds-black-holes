import SixBirdsBH.Limits.OptimizedBudget.ClassicalThreshold
import SixBirdsBH.Limits.OptimizedBudget.PairMeanRate
import SixBirdsBH.Limits.OptimizedBudget.CoherentProfileRoot
import SixBirdsBH.Limits.OptimizedBudget.PairTypeRate
import SixBirdsBH.Limits.OptimizedBudget.CoherentTypeReturn
import SixBirdsBH.Limits.OptimizedBudget.CoherentEnvelopeLimit
import SixBirdsBH.Limits.OptimizedBudget.BudgetConvergence

/-! Both optimized COHERENT thresholds on the actual original one-diary
schedule. All means, target/image rates, scalar gaps, nonemptiness and finite
applicability are earned from physical size/time/formation/budget ratios.
The current prefix is retained; no replacement ensemble or probability limit
is supplied. Positive actual clocks include normalized time tau=0. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels

private theorem eventually_large_from_ratio (N a : ℕ → ℕ) (alpha : ℝ)
    (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun j => (a j : ℝ)/(N j : ℝ)) atTop (𝓝 alpha)) (hp : 0<alpha) (m : ℕ) :
    ∀ᶠ j in atTop,m≤a j := by
  have hm := ha.pos_mul_atTop hp (tendsto_natCast_atTop_atTop.comp hN)
  have hatop : Tendsto (fun j => (a j : ℝ)) atTop atTop := by
    apply hm.congr'
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    field_simp [hn]
    <;> rfl
  filter_upwards [hatop.eventually_ge_atTop (m : ℝ)] with j hj
  exact_mod_cast hj

universe u
variable {D F Z : ℕ → Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)] [∀j,Unique (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ → ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j) ≃ Fin (n j+1)}
include order

private theorem coherent_below_positive
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ → ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j => n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j => ((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j => (Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j => (b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbelow : beta<coherentProfile tau kappa) :
    Tendsto (fun j => eventMass (scheduleLaw (order:=order j))
      (fun x => coherentBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hcap := hbelow.trans (coherent_profile_range tau kappa htau hkappa).2
  have hfrac : beta/(1-tau)<15/16 := by
    apply (div_lt_iff₀ ha).mpr
    unfold coherentProfileCap at hcap
    linarith
  have hr := pairVolumeMean_log_rate (fun j => n j+1) (fun j => (c j).val)
    (fun j => Fintype.card (Z j)) b tau kappa beta hN (fun j => Nat.succ_pos _)
    (fun j => Nat.le_of_lt_succ (c j).isLt) htau ht
    (original_blank_fraction_limit (order:=order) kappa hN hk) hb (div_pos hbeta ha) hfrac
  have hnegative : pairProfileExponent tau kappa beta<0 := by
    simpa only [pairProfileExponent,coherentProfileExponent] using
      coherent_exponent_below_profile tau kappa beta htau hkappa hbeta.le hbelow
  have hm := mean_zero_of_negative_log_rate (fun j => n j+1)
    (fun j => pairVolumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _ hN
    (fun j => pairVolumeMean_pos _ _ _ _ (Nat.succ_pos _)) hr hnegative
  apply squeeze_zero _ _ hm
  · intro j
    exact event_mass_nonneg _ _
  · intro j
    simpa only [pairVolumeMean] using
      (original_coherent_budget_lower_tail (order:=order j) (c j) (hc j) (b j)).trans
        (min_le_right _ _)

/-- Actual CDF tends to zero below the coherent profile, INCLUDING beta=0.
Nonnegative beta is derived from the actual ratios; no lower-tail rate is assumed. -/
theorem original_coherent_threshold_below
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ → ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j => n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j => ((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j => (Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j => (b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbelow : beta<coherentProfile tau kappa) :
    Tendsto (fun j => eventMass (scheduleLaw (order:=order j))
      (fun x => coherentBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  have hb0 : 0≤beta := ge_of_tendsto' hb (fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let gamma := (beta+coherentProfile tau kappa)/2
  have hbg : beta<gamma := by dsimp [gamma]; linarith
  have hgp : 0<gamma := hb0.trans_lt hbg
  have hgr : gamma<coherentProfile tau kappa := by dsimp [gamma]; linarith
  have hfloor : Tendsto (fun j => (Nat.floor (gamma*((n j+1 : ℕ) : ℝ)) : ℝ)/(n j+1 : ℕ))
      atTop (𝓝 gamma) :=
    (tendsto_nat_floor_mul_div_atTop hgp.le).comp (tendsto_natCast_atTop_atTop.comp hN)
  have hu := coherent_below_positive (order:=order) c hc
    (fun j => Nat.floor (gamma*((n j+1 : ℕ) : ℝ))) tau kappa gamma hN htau hkappa ht hk
    hfloor hgp hgr
  apply squeeze_zero' (Eventually.of_forall (fun j => event_mass_nonneg _ _)) _ hu
  filter_upwards [hb.eventually (gt_mem_nhds hbg)] with j hj
  apply eventMass_mono
  intro x hx
  exact hx.trans (normalized_le_implies_le_floor _ _ gamma (Nat.succ_pos _) hj.le)

/-- Actual upper threshold from the parity-repaired joint type, all three
projection rates, both earned scalar gaps, and the original finite bound. -/
theorem original_coherent_threshold_above
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ → ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j => n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j => ((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j => (Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j => (b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (habove : coherentProfile tau kappa<beta) (hcap : beta<coherentProfileCap tau) :
    Tendsto (fun j => eventMass (scheduleLaw (order:=order j))
      (fun x => b j<coherentBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  let N := fun j => n j+1
  let z := fun j => Fintype.card (Z j)
  let I := fun j => interiorSet (order:=order j) (c j)
  let M : ℕ → ℝ := fun j => (PairType.pairSet (I j) (b j)).card
  let P : Fin 3 → ℕ → ℝ := fun a j => (PairType.projectedImage (I j) (b j) a).card
  let LJ := 4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau))
  let LP := 2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (4*beta/(5*(1-tau)))
  have hk0 : 0≤kappa := ge_of_tendsto' hk (fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have ha : 0<1-tau := sub_pos.mpr htau
  have hbeta : 0<beta := (coherent_profile_range tau kappa htau hkappa).1.trans_lt habove
  have hbetaTop : beta<15*(1-tau)/16 := hcap
  have hbhole : beta<1-tau := by unfold coherentProfileCap at hcap; linarith
  have hz := original_blank_fraction_limit (order:=order) kappa hN hk
  have hz2 : ∀ᶠ j in atTop,2≤z j :=
    eventually_large_from_ratio N z (1-kappa) hN hz (by linarith) 2
  have hb15 : ∀ᶠ j in atTop,15≤b j := eventually_large_from_ratio N b beta hN hb hbeta 15
  have hhole : Tendsto (fun j => ((I j).card : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)) := by
    have hh := hole_fraction_limit N (fun j => (c j).val) hN
      (fun j => Nat.le_of_lt_succ (c j).isLt) tau ht
    simpa only [I,interiorSet_card] using hh
  have hfit : ∀ᶠ j in atTop,b j≤(I j).card := by
    filter_upwards [(hhole.sub hb).eventually (lt_mem_nhds (sub_pos.mpr hbhole))] with j hj
    by_contra hn
    have hm : ((I j).card : ℝ)/(N j : ℝ)≤(b j : ℝ)/(N j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.lt_of_not_ge hn).le) (Nat.cast_nonneg _)
    linarith
  have hpos : ∀ᶠ j in atTop,0<M j ∧ ∀a,0<P a j := by
    filter_upwards [hb15,hfit] with j hj hbj
    have hB := (PairType.target_nonempty (I j) (b j) hj hbj).image Subtype.val
    constructor
    · change (0 : ℝ)<((PairType.pairSet (I j) (b j)).card : ℝ)
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
    · intro a
      change (0 : ℝ)<((PairType.projectedImage (I j) (b j) a).card : ℝ)
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hB.image (PairWalsh.projection a)))
  have hsize (j : ℕ) : Fintype.card (ClassicalWires (D j) (F j) (Z j))=N j := by
    simpa only [Fintype.card_fin,N] using Fintype.card_congr (order j)
  have hcomplement (j : ℕ) : (I j)ᶜ.card=(c j).val := by
    dsimp only [I]
    rw [Finset.card_compl,hsize,interiorSet_card]
    exact Nat.sub_sub_self (Nat.le_of_lt_succ (c j).isLt)
  have hNW : Tendsto (fun j => Fintype.card (ClassicalWires (D j) (F j) (Z j))) atTop atTop := by
    simpa only [hsize] using hN
  have htime : Tendsto (fun j => (((I j)ᶜ.card : ℕ) : ℝ)/
      (Fintype.card (ClassicalWires (D j) (F j) (Z j)) : ℝ)) atTop (𝓝 tau) := by
    simpa only [hcomplement,hsize] using ht
  have hbudget : Tendsto (fun j => (b j : ℝ)/
      (Fintype.card (ClassicalWires (D j) (F j) (Z j)) : ℝ)) atTop (𝓝 beta) := by
    simpa only [hsize] using hb
  have hM : Tendsto (fun j => Real.log (M j)/(N j : ℝ)) atTop (𝓝 LJ) := by
    simpa only [M,hsize,LJ] using
      PairType.pairSet_log_rate I b hNW tau beta htau htime hbudget hbeta hbetaTop
  have hP (a : Fin 3) : Tendsto (fun j => Real.log (P a j)/(N j : ℝ)) atTop (𝓝 LP) := by
    simpa only [P,hsize,LP] using
      PairType.projectedImage_log_rate I b hNW tau beta htau htime hbudget hbeta hbetaTop a
  have hG := coherent_exponent_above_profile tau kappa beta htau hkappa habove hcap.le
  have hJ : 2*(1+kappa)*Real.log 2<LJ := by
    unfold coherentProfileExponent at hG
    dsimp only [LJ]
    nlinarith
  have hMarg := coherent_positive_implies_marginal_positive tau kappa beta htau hbeta.le hcap.le hG
  have hL : (1+kappa)*Real.log 2<LP := by
    unfold profileExponent at hMarg
    have hchart : (4*beta/5)/(1-tau)=4*beta/(5*(1-tau)) := by
      field_simp [ne_of_gt ha]
      <;> ring
    rw [hchart] at hMarg
    dsimp only [LP]
    nlinarith
  have hscalar := CoherentEnvelopeLimit.scalar_envelope_limit N z M P kappa LJ LP
    hN hz hk0 hkappa hpos hM hP hJ hL
  have henv : Tendsto (fun j => CoherentTypeReturn.envelope (I j) (b j)) atTop (𝓝 0) := by
    apply hscalar.congr
    intro j
    unfold CoherentEnvelopeLimit.scalarEnvelope CoherentTypeReturn.envelope
    simp only [M,P,hsize,z]
  apply squeeze_zero' (Eventually.of_forall (fun j => event_mass_nonneg _ _)) _ henv
  filter_upwards [hb15,hfit,hz2] with j hj hbj hzj
  exact CoherentTypeReturn.original_type_failure_bound (default : D j) (c j) (hc j) (b j) hj hbj hzj

end SixBirdsBH.Limits.OptimizedBudget
