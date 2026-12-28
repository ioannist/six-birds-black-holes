import SixBirdsBH.Limits.OptimizedBudget.OriginalSupportTail
import SixBirdsBH.Limits.OptimizedBudget.VolumeRate

/-! The finite current-prefix support bounds give actual budget upper tails
at every threshold above the uncorrected support density. No mean or tail
limit is a hypothesis. The same finite calculation handles both logical axes. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Limits.EarlyClassical

private theorem upper_tail_of_linear_concentration
    {A : ℕ→Type*} [∀j,Fintype (A j)] (p : ∀j,FiniteLaw (A j))
    (X : ∀j,A j→ℕ) (N b : ℕ→ℕ) (center : ℕ→ℝ) (C rho beta : ℝ)
    (hN : Tendsto N atTop atTop) (hp : ∀j,0<N j)
    (hc : Tendsto (fun j=>center j/(N j : ℝ)) atTop (𝓝 rho))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) (hgap : rho<beta)
    (hfinite : ∀(j : ℕ) (e : ℝ),0<e→eventMass (p j) (fun x=>center j+e<(X j x : ℝ))≤
      C*(N j : ℝ)/e^2) :
    Tendsto (fun j=>eventMass (p j) (fun x=>b j<X j x)) atTop (𝓝 0) := by
  let delta : ℝ := (beta-rho)/2
  have hd : 0<delta := by dsimp [delta]; linarith
  have he : Tendsto (fun j=>(C/delta^2)/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul
        (C/delta^2)
  apply squeeze_zero' (Eventually.of_forall (fun j=>eventMass_nonneg _ _)) _ he
  filter_upwards [(hb.sub hc).eventually
    (lt_mem_nhds (show delta<beta-rho by dsimp [delta]; linarith))] with j hj
  have hn : (0 : ℝ)<N j := by exact_mod_cast hp j
  have hcenter : center j+delta*(N j : ℝ)≤(b j : ℝ) := by
    have hh : delta<((b j : ℝ)-center j)/(N j : ℝ) := by
      simpa only [Pi.sub_apply,sub_div] using hj
    have hh' := (lt_div_iff₀ hn).mp hh
    linarith
  have hm := eventMass_mono (p j) (fun x=>b j<X j x)
    (fun x=>center j+delta*(N j : ℝ)<(X j x : ℝ)) (by
      intro x hx
      have hxR : (b j : ℝ)<X j x := by exact_mod_cast hx
      exact hcenter.trans_lt hxR)
  have hf := hfinite j (delta*(N j : ℝ)) (mul_pos hd hn)
  have hid : C*(N j : ℝ)/(delta*(N j : ℝ))^2=(C/delta^2)/(N j : ℝ) := by
    field_simp
    <;> ring
  exact hm.trans (by simpa only [hid] using hf)

attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
universe u
variable {D F Z : ℕ→Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)] [∀j,Unique (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+1)}

theorem original_classical_support_threshold_above
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : (1-tau)*3/4<beta) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j<descriptiveBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  have hh := hole_fraction_limit (fun j=>n j+1) (fun j=>(c j).val) hN
    (fun j=>Nat.le_of_lt_succ (c j).isLt) tau ht
  have hm : Tendsto (fun j=>(((n j+1-(c j).val : ℕ) : ℝ)*3/4)/(n j+1 : ℕ))
      atTop (𝓝 ((1-tau)*3/4)) := by
    rw [show (1-tau)*3/4=(1-tau)*(3/4 : ℝ) by ring]
    apply (hh.mul_const (3/4 : ℝ)).congr
    intro j
    dsimp only
    ring
  apply upper_tail_of_linear_concentration (fun j=>scheduleLaw (order:=order j))
    (fun j x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j)) (fun j=>n j+1) b
    (fun j=>((n j+1-(c j).val : ℕ) : ℝ)*3/4) (1/4) _ _ hN
    (fun j=>Nat.succ_pos _) hm hb hbeta
  intro j e he
  have hf := original_classical_support_upper_tail (order:=order j) (c j) (hc j) e he
  have hn : ((n j+1-(c j).val : ℕ) : ℝ)≤(n j+1 : ℕ) := by
    exact_mod_cast Nat.sub_le (n j+1) (c j).val
  have hv : (4/3 : ℝ)*(((n j+1-(c j).val : ℕ) : ℝ)*3/16)≤(1/4 : ℝ)*(n j+1 : ℕ) := by
    nlinarith
  exact hf.trans (div_le_div_of_nonneg_right hv (sq_nonneg e))

theorem original_coherent_support_threshold_above
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (tau beta : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j=>(b j : ℝ)/(n j+1 : ℕ)) atTop (𝓝 beta))
    (hbeta : (1-tau)*15/16<beta) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j<coherentBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  have hh := hole_fraction_limit (fun j=>n j+1) (fun j=>(c j).val) hN
    (fun j=>Nat.le_of_lt_succ (c j).isLt) tau ht
  have hm : Tendsto (fun j=>(((n j+1-(c j).val : ℕ) : ℝ)*15/16)/(n j+1 : ℕ))
      atTop (𝓝 ((1-tau)*15/16)) := by
    rw [show (1-tau)*15/16=(1-tau)*(15/16 : ℝ) by ring]
    apply (hh.mul_const (15/16 : ℝ)).congr
    intro j
    dsimp only
    ring
  apply upper_tail_of_linear_concentration (fun j=>scheduleLaw (order:=order j))
    (fun j x=>coherentBudget (sampledSchedule x.1 x.2) (c j)) (fun j=>n j+1) b
    (fun j=>((n j+1-(c j).val : ℕ) : ℝ)*15/16) (5/32) _ _ hN
    (fun j=>Nat.succ_pos _) hm hb hbeta
  intro j e he
  have hf := original_coherent_support_upper_tail (order:=order j) (c j) (hc j) e he
  have hn : ((n j+1-(c j).val : ℕ) : ℝ)≤(n j+1 : ℕ) := by
    exact_mod_cast Nat.sub_le (n j+1) (c j).val
  have hv : (8/3 : ℝ)*(((n j+1-(c j).val : ℕ) : ℝ)*15/256)≤(5/32 : ℝ)*(n j+1 : ℕ) := by
    nlinarith
  exact hf.trans (div_le_div_of_nonneg_right hv (sq_nonneg e))

end SixBirdsBH.Limits.OptimizedBudget
