import SixBirdsBH.Limits.OptimizedBudget.CounterLimit

/-! The concrete counterfamily is an admitted growing low-formation regime,
not merely a reindexed collection of fixed-size experiments. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.CounterFamily

theorem physical_size_grows :
    Tendsto (fun r => Fintype.card (Physical r)) atTop atTop := by
  have hle : ∀ r : ℕ, r + 1 ≤ Fintype.card (Physical r) := by
    intro r
    rw [(size_and_time r).1]
    omega
  exact tendsto_atTop_mono hle (tendsto_add_atTop_nat 1)

theorem low_formation_ratio :
    Tendsto (fun r => ((Fintype.card Diary + Fintype.card Formation : ℕ) : ℝ) /
      (Fintype.card (Physical r) : ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun r => (Fintype.card (Physical r) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp physical_size_grows
  have h := tendsto_inv_atTop_zero.comp hN
  simpa only [Diary, Formation, Fintype.card_fin, add_zero, Nat.cast_one, one_div] using h

end SixBirdsBH.Limits.OptimizedBudget.CounterFamily

#print axioms SixBirdsBH.Limits.OptimizedBudget.CounterFamily.physical_size_grows
#print axioms SixBirdsBH.Limits.OptimizedBudget.CounterFamily.low_formation_ratio
