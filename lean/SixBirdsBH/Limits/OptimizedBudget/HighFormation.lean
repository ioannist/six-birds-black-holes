import SixBirdsBH.Limits.OptimizedBudget.ClassicalProfile
import SixBirdsBH.Limits.OptimizedBudget.SupportLimit
import SixBirdsBH.Limits.OptimizedBudget.PairMeanRate
import SixBirdsBH.Limits.OptimizedBudget.CoherentFirstMoment

/-! The original one-diary high-formation endpoint kappa=1. Optimization over
sublinearly many blanks does not change the macroscopic support densities:
classical 3(1-tau)/4 and coherent 15(1-tau)/16. Lower tails use the earned
first-moment exponents; upper tails use actual same-channel support moments.
Positive clocks stay separate from the unscrumbled clock-zero value. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels

theorem classical_exponent_one_negative (tau beta : ℝ) (htau : tau<1)
    (hb0 : 0≤beta) (hbeta : beta<profileCap tau) :
    profileExponent tau 1 beta<0 := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hp : beta/(1-tau)<(3/4 : ℝ) := by
    apply (div_lt_iff₀ ha).mpr
    unfold profileCap at hbeta
    nlinarith
  have hmem : beta/(1-tau)∈Set.Icc (0 : ℝ) (1-1/4) := by
    refine ⟨div_nonneg hb0 ha.le,?_⟩
    convert hp.le using 1 <;> norm_num
  have he := (Real.qaryEntropy_strictMonoOn (q:=4) (by norm_num)) hmem
    (show (3/4 : ℝ)∈Set.Icc (0 : ℝ) (1-1/4) by norm_num) hp
  rw [qary_four_peak,log_four_eq_two_log_two] at he
  have hm := mul_lt_mul_of_pos_left he ha
  unfold profileExponent
  nlinarith

universe u
variable {D F Z : ℕ→Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)] [∀j,Unique (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+1)}

theorem original_classical_highformation_below
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbelow : beta<profileCap tau) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hfrac : beta/(1-tau)<3/4 := by
    apply (div_lt_iff₀ ha).mpr
    unfold profileCap at hbelow
    nlinarith
  have hr := original_mean_log_rate (order:=order) c hc b tau 1 beta hN htau ht hk hb
    (div_pos hbeta ha) hfrac
  have hm := mean_zero_of_negative_log_rate (fun j=>n j+1)
    (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _ hN
    (fun j=>volumeMean_pos _ _ _ _ (Nat.succ_pos _) (hc j)) hr
    (classical_exponent_one_negative tau beta htau hbeta.le hbelow)
  exact original_classical_lower_tail_limit (order:=order) c hc b hm

theorem original_coherent_highformation_below
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbelow : beta<15*(1-tau)/16) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>coherentBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hfrac : beta/(1-tau)<15/16 := by
    apply (div_lt_iff₀ ha).mpr
    nlinarith
  have hr := pairVolumeMean_log_rate (fun j=>n j+1) (fun j=>(c j).val)
    (fun j=>Fintype.card (Z j)) b tau 1 beta hN (fun j=>Nat.succ_pos _)
    (fun j=>Nat.le_of_lt_succ (c j).isLt) htau ht
    (original_blank_fraction_limit (order:=order) 1 hN hk) hb (div_pos hbeta ha) hfrac
  have hm := mean_zero_of_negative_log_rate (fun j=>n j+1)
    (fun j=>pairVolumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _ hN
    (fun j=>pairVolumeMean_pos _ _ _ _ (Nat.succ_pos _)) hr
    (pair_exponent_one_negative tau beta htau hbeta.le hbelow)
  apply squeeze_zero _ _ hm
  · intro j
    exact event_mass_nonneg _ _
  · intro j
    exact (original_coherent_budget_lower_tail (order:=order j) (c j) (hc j) (b j)).trans
      (min_le_right _ _)

theorem original_classical_highformation_profile
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(descriptiveBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-tau)*3/4|)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  refine budget_converges_from_floor_tails
    (fun j=>PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) ×
      SuffixChannels (order j))
    (fun j=>scheduleLaw (order:=order j))
    (fun j x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j))
    (fun j=>n j+1) hN ((1-tau)*3/4) (1-tau) (by positivity) (by linarith) ?_ ?_
  · intro beta hbeta hbelow
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/
        (n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    apply original_classical_highformation_below (order:=order) c hc
      (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau beta hN htau ht hk hb hbeta.1
    unfold profileCap
    nlinarith
  · intro beta hbeta habove
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/
        (n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    exact original_classical_support_threshold_above (order:=order) c hc
      (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau beta hN ht hb habove

theorem original_operational_highformation_profile
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(operationalBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-tau)*3/4|)) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using
    original_classical_highformation_profile (order:=order) c hc tau hN htau ht hk

theorem original_coherent_highformation_profile
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-(1-tau)*15/16|)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  refine budget_converges_from_floor_tails
    (fun j=>PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) ×
      SuffixChannels (order j))
    (fun j=>scheduleLaw (order:=order j))
    (fun j x=>coherentBudget (sampledSchedule x.1 x.2) (c j))
    (fun j=>n j+1) hN ((1-tau)*15/16) (1-tau) (by positivity) (by linarith) ?_ ?_
  · intro beta hbeta hbelow
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/
        (n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    apply original_coherent_highformation_below (order:=order) c hc
      (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau beta hN htau ht hk hb hbeta.1
    nlinarith
  · intro beta hbeta habove
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/
        (n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    exact original_coherent_support_threshold_above (order:=order) c hc
      (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau beta hN ht hb habove

end SixBirdsBH.Limits.OptimizedBudget
