import SixBirdsBH.Limits.OptimizedBudget.ClassicalThreshold

/-! Exponential finite failure envelopes away from the actual classical
threshold. The mean exponent is earned from physical scaling, not supplied.
The finite-size correction in the upper tail is retained explicitly. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget

theorem mean_eventually_le_exp (N : ℕ→ℕ) (mu : ℕ→ℝ) (gamma eta : ℝ)
    (hN : ∀j,0<N j) (hmu : ∀j,0 < mu j)
    (hr : Tendsto (fun j=>Real.log (mu j)/(N j : ℝ)) atTop (𝓝 gamma))
    (heta : gamma<eta) : ∀ᶠ j in atTop,mu j≤Real.exp (eta*(N j : ℝ)) := by
  filter_upwards [hr.eventually (gt_mem_nhds heta)] with j hj
  have hn : (0 : ℝ)<N j := by exact_mod_cast hN j
  have hl := (div_lt_iff₀ hn).mp hj
  calc
    mu j = Real.exp (Real.log (mu j)) := (Real.exp_log (hmu j)).symm
    _ ≤ Real.exp (eta*(N j : ℝ)) := Real.exp_le_exp.mpr hl.le

theorem mean_inv_eventually_le_exp (N : ℕ→ℕ) (mu : ℕ→ℝ) (gamma eta : ℝ)
    (hN : ∀j,0<N j) (hmu : ∀j,0 < mu j)
    (hr : Tendsto (fun j=>Real.log (mu j)/(N j : ℝ)) atTop (𝓝 gamma))
    (heta : eta<gamma) : ∀ᶠ j in atTop,1/mu j≤Real.exp (-(eta*(N j : ℝ))) := by
  filter_upwards [hr.eventually (lt_mem_nhds heta)] with j hj
  have hn : (0 : ℝ)<N j := by exact_mod_cast hN j
  have hl := (lt_div_iff₀ hn).mp hj
  calc
    1/mu j = Real.exp (-Real.log (mu j)) := by
      rw [Real.exp_neg,Real.exp_log (hmu j),one_div]
    _ ≤ Real.exp (-(eta*(N j : ℝ))) := Real.exp_le_exp.mpr (by linarith)

attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
universe u
variable {D F Z : ℕ→Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)] [∀j,Unique (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+1)}

/-- Below threshold the ACTUAL optimized lower tail decays exponentially. -/
theorem original_classical_lower_exponential_rate
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<3/4)
    (hneg : profileExponent tau kappa beta<0) :
    ∀ᶠ j in atTop,eventMass (scheduleLaw (order:=order j))
      (fun x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j)≤b j) ≤
        Real.exp ((profileExponent tau kappa beta/2)*((n j+1 : ℕ) : ℝ)) := by
  have hr := original_mean_log_rate (order:=order) c hc b tau kappa beta hN htau ht hk hb
    hbeta hbetaTop
  have he := mean_eventually_le_exp (fun j=>n j+1)
    (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _
    (profileExponent tau kappa beta/2) (fun j=>Nat.succ_pos _)
    (fun j=>volumeMean_pos _ _ _ _ (Nat.succ_pos _) (hc j)) hr (by linarith)
  filter_upwards [he] with j hj
  have hf := (original_classical_budget_lower_tail (order:=order j) (c j) (hc j) (b j)).trans
    (min_le_right _ _)
  rw [←volumeMean_eq_nat] at hf
  exact hf.trans hj

/-- Above threshold the ACTUAL optimized upper tail has an exponential
envelope, plus the exact original dimension correction. -/
theorem original_classical_upper_exponential_rate
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop) (htau : tau<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : 0<beta/(1-tau)) (hbetaTop : beta/(1-tau)<3/4)
    (hpos : 0<profileExponent tau kappa beta) :
    ∀ᶠ j in atTop,eventMass (scheduleLaw (order:=order j))
      (fun x=>b j<descriptiveBudget (sampledSchedule x.1 x.2) (c j)) ≤
        2*Real.exp (-((profileExponent tau kappa beta/2)*((n j+1 : ℕ) : ℝ)))+
          3/((4 : ℝ)^(n j+1)-4) := by
  have hr := original_mean_log_rate (order:=order) c hc b tau kappa beta hN htau ht hk hb
    hbeta hbetaTop
  have he := mean_inv_eventually_le_exp (fun j=>n j+1)
    (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)) _
    (profileExponent tau kappa beta/2) (fun j=>Nat.succ_pos _)
    (fun j=>volumeMean_pos _ _ _ _ (Nat.succ_pos _) (hc j)) hr (by linarith)
  filter_upwards [he,hN.eventually_ge_atTop 2] with j hj hn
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
  have hf := original_classical_budget_upper_tail hn w z hwz (c j) (hc j) (b j) hball
  rw [←volumeMean_eq_nat] at hf
  have htwo := mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ)≤2)
  have hrate : 2/volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j) ≤
      2*Real.exp (-((profileExponent tau kappa beta/2)*((n j+1 : ℕ) : ℝ))) := by
    simpa only [div_eq_mul_inv,one_mul] using htwo
  exact hf.trans (add_le_add hrate le_rfl)

end SixBirdsBH.Limits.OptimizedBudget
