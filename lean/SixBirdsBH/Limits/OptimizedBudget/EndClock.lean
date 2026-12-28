import SixBirdsBH.Limits.OptimizedBudget.VolumeRate
import SixBirdsBH.Evaporation.FinalChannelSource.Law

/-! End-clock profile for ALL original diary/formation/blank sizes.
Full physical access already earns deterministic budgets at most the actual
remaining hole size. This is transported to the actual varying schedule laws;
no one-diary hypothesis, formation-fraction restriction, success premise or
probability estimate is supplied. Clock-zero instances are not reinterpreted. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
universe u
variable {D F Z : ℕ→Type u}
  [∀j,Fintype (D j)] [∀j,DecidableEq (D j)]
  [∀j,Fintype (F j)] [∀j,DecidableEq (F j)]
  [∀j,Fintype (Z j)] [∀j,DecidableEq (Z j)]
  {n : ℕ→ℕ} {order : ∀j,ClassicalWires (D j) (F j) (Z j)≃Fin (n j+1)}

/-- Uniform over EVERY actual legal schedule, not merely almost surely.
The existing full-hole recovery theorems provide each deterministic inequality. -/
theorem end_clock_uniform_budget_bound (c : ∀j,EvaporationClock (n j+1))
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hc : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀eps : ℝ,0<eps→∀ᶠj in atTop,∀S : LegalSchedule (order j),
      (descriptiveBudget S (c j) : ℝ)/(n j+1 : ℕ)<eps ∧
      (operationalBudget S (c j) : ℝ)/(n j+1 : ℕ)<eps ∧
      (coherentBudget S (c j) : ℝ)/(n j+1 : ℕ)<eps := by
  intro eps heps
  have hh : Tendsto (fun j=>((n j+1-(c j).val : ℕ) : ℝ)/(n j+1 : ℕ))
      atTop (𝓝 0) := by
    simpa only [sub_self] using hole_fraction_limit (fun j=>n j+1) (fun j=>(c j).val)
      hN (fun j=>by dsimp only; exact Nat.le_of_lt_succ (c j).isLt) 1 hc
  filter_upwards [hh.eventually (gt_mem_nhds heps)] with j hj
  intro S
  have hd : (descriptiveBudget S (c j) : ℝ)/(n j+1 : ℕ)≤
      ((n j+1-(c j).val : ℕ) : ℝ)/(n j+1 : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast descriptiveBudget_bound S (c j))
      (Nat.cast_nonneg _)
  have ho : operationalBudget S (c j)≤n j+1-(c j).val := by
    rw [←classical_budgets_equal S (c j)]
    exact descriptiveBudget_bound S (c j)
  have hoR : (operationalBudget S (c j) : ℝ)/(n j+1 : ℕ)≤
      ((n j+1-(c j).val : ℕ) : ℝ)/(n j+1 : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast ho) (Nat.cast_nonneg _)
  have hq : (coherentBudget S (c j) : ℝ)/(n j+1 : ℕ)≤
      ((n j+1-(c j).val : ℕ) : ℝ)/(n j+1 : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast coherentBudget_bound S (c j))
      (Nat.cast_nonneg _)
  exact ⟨hd.trans_lt hj,hoR.trans_lt hj,hq.trans_lt hj⟩

private theorem no_nonnegative_abs_deviation (x N : ℕ) (eps : ℝ)
    (h : (x : ℝ)/(N : ℝ)<eps) : ¬(eps < |(x : ℝ)/(N : ℝ)|) := by
  have hx : 0≤(x : ℝ)/(N : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hx]
  exact not_lt.mpr h.le

private theorem eventMass_zero {A : Type*} [Fintype A] (p : FiniteLaw A) (P : A→Prop)
    (h : ∀a,¬P a) : eventMass p P=0 := by
  classical
  simp [eventMass,h]

/-- The actual original schedule-law deviation events are eventually EMPTY,
so their three probabilities are exactly zero, not merely asymptotically small. -/
theorem original_end_clock_eventually_zero (c : ∀j,EvaporationClock (n j+1))
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hc : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀eps : ℝ,0<eps→∀ᶠj in atTop,
      eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(descriptiveBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)|)=0 ∧
      eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(operationalBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)|)=0 ∧
      eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)|)=0 := by
  intro eps heps
  filter_upwards [end_clock_uniform_budget_bound (order:=order) c hN hc eps heps] with j hj
  refine ⟨?_,?_,?_⟩
  · apply eventMass_zero
    intro x
    exact no_nonnegative_abs_deviation _ _ eps (hj (sampledSchedule x.1 x.2)).1
  · apply eventMass_zero
    intro x
    exact no_nonnegative_abs_deviation _ _ eps (hj (sampledSchedule x.1 x.2)).2.1
  · apply eventMass_zero
    intro x
    exact no_nonnegative_abs_deviation _ _ eps (hj (sampledSchedule x.1 x.2)).2.2

/-- Descriptive, operational and full Ref/E_F coherent budgets converge to0
under the SAME actual law at each size, uniformly in arbitrary formation size. -/
theorem original_end_clock_in_probability (c : ∀j,EvaporationClock (n j+1))
    (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (hc : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 1)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(descriptiveBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)|))
        atTop (𝓝 0) ∧
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(operationalBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)|))
        atTop (𝓝 0) ∧
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(coherentBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/(n j+1 : ℕ)|))
        atTop (𝓝 0) := by
  intro eps heps
  have hz := original_end_clock_eventually_zero (order:=order) c hN hc eps heps
  refine ⟨?_,?_,?_⟩
  · exact (tendsto_congr' (hz.mono fun j hj=>hj.1)).mpr tendsto_const_nhds
  · exact (tendsto_congr' (hz.mono fun j hj=>hj.2.1)).mpr tendsto_const_nhds
  · exact (tendsto_congr' (hz.mono fun j hj=>hj.2.2)).mpr tendsto_const_nhds

end SixBirdsBH.Limits.OptimizedBudget
