import SixBirdsBH.Limits.OptimizedBudget.ClassicalThreshold
import SixBirdsBH.Limits.OptimizedBudget.BudgetConvergence

/-! The original one-diary optimized classical budget profile, in probability.
The finite law is the original retained-schedule law at each size. Formation
may grow with ANY limiting fraction kappa<1. Positive actual clocks are kept
separate from the unscrumbled clock-zero value, even when normalized time is0.
No scalar mean, probability limit or replacement ensemble is a premise. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget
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

theorem original_classical_profile_in_probability
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(descriptiveBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-classicalProfile tau kappa|)) atTop (𝓝 0) := by
  have hr := classical_profile_range tau kappa htau hkappa
  refine budget_converges_from_floor_tails
    (fun j=>PhysicalNormalizerChannel (ClassicalWires (D j) (F j) (Z j)) ×
      SuffixChannels (order j))
    (fun j=>scheduleLaw (order:=order j))
    (fun j x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j))
    (fun j=>n j+1) hN (classicalProfile tau kappa) (profileCap tau) hr.1 hr.2 ?_ ?_
  · intro beta hbeta hbelow
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/
        (n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    exact original_classical_threshold_below (order:=order) c hc
      (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta hN htau hkappa
      ht hk hb hbeta.1 hbelow
  · intro beta hbeta habove
    have hb : Tendsto (fun j=>(Nat.floor (beta*((n j+1 : ℕ) : ℝ)) : ℝ)/
        (n j+1 : ℕ)) atTop (𝓝 beta) :=
      (tendsto_nat_floor_mul_div_atTop hbeta.1.le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    exact original_classical_threshold_above (order:=order) c hc
      (fun j=>Nat.floor (beta*((n j+1 : ℕ) : ℝ))) tau kappa beta hN htau hkappa
      ht hk hb habove hbeta.2

theorem original_operational_profile_in_probability
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val)
    (tau kappa : ℝ) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (htau : tau<1) (hkappa : kappa<1)
    (ht : Tendsto (fun j=>((c j).val : ℝ)/(n j+1 : ℕ)) atTop (𝓝 tau))
    (hk : Tendsto (fun j=>(Fintype.card (F j) : ℝ)/(n j+1 : ℕ)) atTop (𝓝 kappa)) :
    ∀eps : ℝ,0<eps→
      Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
        (fun x=>eps < |(operationalBudget (sampledSchedule x.1 x.2) (c j) : ℝ)/
          (n j+1 : ℕ)-classicalProfile tau kappa|)) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using
    original_classical_profile_in_probability (order:=order) c hc tau kappa hN htau hkappa ht hk

end SixBirdsBH.Limits.OptimizedBudget
