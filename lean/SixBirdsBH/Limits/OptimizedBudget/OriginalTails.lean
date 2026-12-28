import SixBirdsBH.Limits.OptimizedBudget.AxisFailure
import SixBirdsBH.Limits.OptimizedBudget.Coherent

/-! Actual finite optimized-budget upper tails on one retained original
schedule, complementary to the optimized first-moment lower tails. Both logical
axes have the same proved marginal bound; independence is never assumed. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.UniformNormalizerChannels
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D] [Unique D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n + 1)}

theorem original_classical_budget_upper_tail (hn : 2 ≤ n + 1)
    (w z : ClassicalWires D F Z) (hwz : w ≠ z)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 0 < (ball (interiorSet (order:=order) c) b).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x => b < descriptiveBudget (sampledSchedule x.1 x.2) c) ≤
      2 / (((2 ^ Fintype.card Z : ℕ) : ℝ) * (volume (n + 1) c.val b : ℝ) /
        ((4 ^ (n + 1) - 1 : ℕ) : ℝ)) + 3 / ((4 : ℝ) ^ (n + 1) - 4) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
      b < descriptiveBudget (sampledSchedule x.1 x.2) c) =
      (fun x => ¬ axisSmall (sampledSchedule x.1 x.2) c true (default : D) b) := by
    funext x
    apply propext
    rw [← classical_budget_le_iff_axisSmall]
    omega
  rw [he]
  exact original_axis_failure_bound hn w z hwz c hc b true (default : D) hb

theorem original_operational_budget_upper_tail (hn : 2 ≤ n + 1)
    (w z : ClassicalWires D F Z) (hwz : w ≠ z)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 0 < (ball (interiorSet (order:=order) c) b).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x => b < operationalBudget (sampledSchedule x.1 x.2) c) ≤
      2 / (((2 ^ Fintype.card Z : ℕ) : ℝ) * (volume (n + 1) c.val b : ℝ) /
        ((4 ^ (n + 1) - 1 : ℕ) : ℝ)) + 3 / ((4 : ℝ) ^ (n + 1) - 4) := by
  simpa only [classical_budgets_equal] using
    original_classical_budget_upper_tail hn w z hwz c hc b hb

theorem original_coherent_budget_upper_tail (hn : 2 ≤ n + 1)
    (w z : ClassicalWires D F Z) (hwz : w ≠ z)
    (c : EvaporationClock (n + 1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 0 < (ball (interiorSet (order:=order) c) b).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x => 2 * b < coherentBudget (sampledSchedule x.1 x.2) c) ≤
      4 / (((2 ^ Fintype.card Z : ℕ) : ℝ) * (volume (n + 1) c.val b : ℝ) /
        ((4 ^ (n + 1) - 1 : ℕ) : ℝ)) + 6 / ((4 : ℝ) ^ (n + 1) - 4) := by
  have h := coherent_budget_tail_le_of_axis_tail_bounds
    (scheduleLaw (order:=order)) (fun x => sampledSchedule x.1 x.2) (fun _ => c) b
    (fun _ => 2 / (((2 ^ Fintype.card Z : ℕ) : ℝ) * (volume (n + 1) c.val b : ℝ) /
      ((4 ^ (n + 1) - 1 : ℕ) : ℝ)) + 3 / ((4 : ℝ) ^ (n + 1) - 4))
    (fun axis => original_axis_failure_bound hn w z hwz c hc b axis (default : D) hb)
  convert h using 1 <;> ring

end SixBirdsBH.Limits.OptimizedBudget
