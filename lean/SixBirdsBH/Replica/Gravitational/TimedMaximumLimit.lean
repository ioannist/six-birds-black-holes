import SixBirdsBH.Replica.Gravitational.TimedMaximumGrid
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

variable {μ : Measure World} [IsProbabilityMeasure μ] {X : ℝ → World → ℝ}
  {F : Filtration ℝ (inferInstance : MeasurableSpace World)}
  {T B : ℝ}

theorem integrable_worst (hX : ∀ t, Test μ (X t)) (hT : 0 ≤ T)
    (hg : ∀ᵐ w ∂μ, Good X T B w) :
    Integrable (fun w => (worst X T w)^2) μ := by
  have hm : AEMeasurable (worst X T) μ := aemeasurable_of_tendsto_metrizable_ae'
    (f := fun n => peak X (grid T n) T)
    (fun n => (peak_test hX (grid T n) T).1.aemeasurable)
    (hg.mono fun _ hw => hw.limit hT)
  refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (B^2) ?_
  filter_upwards [hg] with w hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hw.range hT).1 (hw.range hT).2 2

theorem maximal (hM : Martingale X F μ) (hX : ∀ t, Test μ (X t))
    (hT : 0 ≤ T) (hg : ∀ᵐ w ∂μ, Good X T B w) :
    (∫ w, (worst X T w)^2 ∂μ) ≤ 4 * ∫ w, (X T w)^2 ∂μ := by
  have htend : Tendsto (fun n => ∫ w, (peak X (grid T n) T w)^2 ∂μ) atTop
      (𝓝 (∫ w, (worst X T w)^2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B^2)
      (fun n => (peak_test hX (grid T n) T).sq.1.aestronglyMeasurable)
      (integrable_const _) ?_ (hg.mono fun _ hw => (hw.limit hT).pow 2)
    intro n
    filter_upwards [hg] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (peak_nonneg _ _ _ _) ((hw.sample hT n).trans (hw.range hT).2) 2
  exact le_of_tendsto htend (Eventually.of_forall fun n => doob hM hX (grid T n) T
    (fun _ h => (grid_range hT n h).2))

#print axioms integrable_worst
#print axioms maximal
end SixBirdsBH.Replica.Gravitational.TimedDrops
