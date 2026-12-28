import SixBirdsBH.Limits.OptimizedBudget.MeanGrowth

/-! Limits returned through the ACTUAL original sampled-once source. The
finite sample spaces may change with size. Mean decay/growth is an explicit
scalar hypothesis here, to be earned by the entropy-rate consumer; the
optimized subset is never replaced by a fixed access cut. -/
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

theorem original_classical_lower_tail_limit
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (hm : Tendsto (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j))
      atTop (𝓝 0)) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>descriptiveBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  apply squeeze_zero _ _ hm
  · intro j
    exact event_mass_nonneg _ _
  · intro j
    rw [volumeMean_eq_nat]
    exact (original_classical_budget_lower_tail (order:=order j) (c j) (hc j) (b j)).trans
      (min_le_right _ _)

theorem original_operational_lower_tail_limit
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (hm : Tendsto (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j))
      atTop (𝓝 0)) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>operationalBudget (sampledSchedule x.1 x.2) (c j)≤b j)) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using
    original_classical_lower_tail_limit (order:=order) c hc b hm

theorem original_classical_upper_tail_limit
    (hn : ∀j,2≤n j+1) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (w z : ∀j,ClassicalWires (D j) (F j) (Z j)) (hwz : ∀j,w j≠z j)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (hb : ∀j,0<(ball (interiorSet (order:=order j) (c j)) (b j)).card)
    (hm : Tendsto (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j))
      atTop atTop) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j<descriptiveBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp hm
  have he := finite_size_error_limit (fun j=>n j+1) hN
  have hu : Tendsto (fun j=>2/volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j)+
      3/((4 : ℝ)^(n j+1)-4)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using (hi.const_mul 2).add he
  apply squeeze_zero _ _ hu
  · intro j
    exact event_mass_nonneg _ _
  · intro j
    rw [volumeMean_eq_nat]
    exact original_classical_budget_upper_tail (hn j) (w j) (z j) (hwz j)
      (c j) (hc j) (b j) (hb j)

theorem original_operational_upper_tail_limit
    (hn : ∀j,2≤n j+1) (hN : Tendsto (fun j=>n j+1) atTop atTop)
    (w z : ∀j,ClassicalWires (D j) (F j) (Z j)) (hwz : ∀j,w j≠z j)
    (c : ∀j,EvaporationClock (n j+1)) (hc : ∀j,0<(c j).val) (b : ℕ→ℕ)
    (hb : ∀j,0<(ball (interiorSet (order:=order j) (c j)) (b j)).card)
    (hm : Tendsto (fun j=>volumeMean (n j+1) (c j).val (Fintype.card (Z j)) (b j))
      atTop atTop) :
    Tendsto (fun j=>eventMass (scheduleLaw (order:=order j))
      (fun x=>b j<operationalBudget (sampledSchedule x.1 x.2) (c j))) atTop (𝓝 0) := by
  simpa only [classical_budgets_equal] using
    original_classical_upper_tail_limit (order:=order) hn hN w z hwz c hc b hb hm

end SixBirdsBH.Limits.OptimizedBudget
