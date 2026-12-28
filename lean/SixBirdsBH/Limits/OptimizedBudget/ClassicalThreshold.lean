import SixBirdsBH.Limits.OptimizedBudget.MeanRate
import SixBirdsBH.Limits.OptimizedBudget.SourceLimits

/-! Actual optimized classical thresholds in the original one-diary source.
Only size/time/formation/budget scaling is supplied. The nonzero-volume mean
exponent, its sign and both probability limits are earned here. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
universe u
variable {D F Z : ℕ→Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)] [∀j,Unique (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+1)}
include order

theorem original_blank_fraction_limit (kappa : ℝ)
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    Tendsto (fun j=>(Fintype.card (Z j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 (1-kappa)) := by
  apply blank_fraction_limit (fun j=>n j+1) (fun j=>Fintype.card (F j))
    (fun j=>Fintype.card (Z j)) kappa hN (fun j=>Nat.succ_pos _) _ hk
  intro j
  have h := (Fintype.card_congr (order j)).symm
  simpa only [ClassicalWires,Fintype.card_sum,Fintype.card_unique,Fintype.card_fin,
    Nat.add_assoc] using h

theorem original_mean_log_rate
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<3/4) :
    Tendsto (fun j=>Real.log (volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j))/
      (n j+1 : ℕ)) atTop (𝓝 (profileExponent tau kappa beta)) := by
  exact volumeMean_log_rate (fun j=>n j+1) (fun j=>(c j).val)
    (fun j=>Fintype.card (Z j)) b tau kappa beta hN (fun j=>Nat.succ_pos _) hc
    (fun j=>Nat.le_of_lt_succ (c j).isLt) htau ht
    (original_blank_fraction_limit (order:=order) kappa hN hk) hb hbeta hbetaTop

theorem original_classical_threshold_below
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbelow : beta<classicalProfile tau kappa) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hcap := hbelow.trans (classical_profile_range tau kappa htau hkappa).2
  have hfrac : beta/(1-tau)<3/4 := by
    apply (div_lt_iff₀ ha).mpr
    unfold profileCap at hcap
    nlinarith
  have hr := original_mean_log_rate (order:=order) c hc b tau kappa beta hN htau ht hk hb
    (div_pos hbeta ha) hfrac
  have hm := mean_zero_of_negative_log_rate (fun j=>n j+1)
    (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _ hN
    (fun j=>volumeMean_pos _ _ _ _ (Nat.succ_pos _) (hc j)) hr
    (exponent_below_profile tau kappa beta htau hkappa hbeta.le hbelow)
  exact original_classical_lower_tail_limit (order:=order) c hc b hm

theorem original_classical_threshold_above
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (habove : classicalProfile tau kappa<beta) (hcap : beta<profileCap tau) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j<descriptiveBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hbeta : 0<beta :=
    (classical_profile_range tau kappa htau hkappa).1.trans_lt habove
  have hfrac : beta/(1-tau)<3/4 := by
    apply (div_lt_iff₀ ha).mpr
    unfold profileCap at hcap
    nlinarith
  have hr := original_mean_log_rate (order:=order) c hc b tau kappa beta hN htau ht hk hb
    (div_pos hbeta ha) hfrac
  have hm := mean_top_of_positive_log_rate (fun j=>n j+1)
    (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _ hN
    (fun j=>volumeMean_pos _ _ _ _ (Nat.succ_pos _) (hc j)) hr
    (exponent_above_profile tau kappa beta htau hkappa habove hcap.le)
  have hu : Tendsto (fun j=>2/volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)+
      3/((4 : ℝ)^(n j+1)-4)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using
      ((tendsto_inv_atTop_zero.comp hm).const_mul 2).add
        (finite_size_error_limit (fun j=>n j+1) hN)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0 : ℝ)) atTop (𝓝 0)) hu
    (Eventually.of_forall (fun j=>event_mass_nonneg _ _))
  filter_upwards [hN.eventually_ge_atTop 2] with j hn
  let w : ClassicalWires (D j) (F j) (Z j) := (order j).symm ⟨0,by omega⟩
  let z : ClassicalWires (D j) (F j) (Z j) := (order j).symm ⟨1,by omega⟩
  have hwz : w≠z := by
    intro h
    have hh := congrArg (fun v=>((order j) v).val) h
    simp [w,z] at hh
  have hsize : Fintype.card (ClassicalWires (D j) (F j) (Z j))=n j+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (order j)
  have hball : 0<(ball (interiorSet (order:=order j) (c j)) (b j)).card := by
    rw [ball_card_volume,hsize,interiorSet_card,
      Nat.sub_sub_self (Nat.le_of_lt_succ (c j).isLt)]
    exact volume_pos_of_positive_time _ _ _ (hc j)
  rw [volumeMean_eq_nat]
  exact original_classical_budget_upper_tail hn w z hwz (c j) (hc j) (b j) hball

end SixBirdsBH.Limits.OptimizedBudget
