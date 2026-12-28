import SixBirdsBH.Replica.Gravitational.MarkedOrder

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
/-- Uniform errors are used only on the count cutoff. For a fixed
count the two physical limits are always in their prescribed order. -/
theorem approximate {x : ℕ → ℕ × ℕ → ℝ} {a e : ℕ → ℝ} {y : ℕ × ℕ → ℝ}
    (hx : ∀ k, Tendsto (x k) ordered (𝓝 (a k))) (he : Tendsto e atTop (𝓝 0))
    (hy : ∀ k, 0 < k → ∀ p, |y p - x k p| ≤ e k) :
    ∃ B, Tendsto a atTop (𝓝 B) ∧ Tendsto y ordered (𝓝 B) := by
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (1:ℕ)).and (he.eventually_lt_const (half_pos hε)))
    refine ⟨N,fun i hi j hj => ?_⟩
    obtain ⟨hi',hu⟩ := hN i hi
    obtain ⟨hj',hv⟩ := hN j hj
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (b := e i + e j) ?_ ((add_lt_add hu hv).trans_eq (add_halves ε))
    refine le_of_tendsto (((hx i).sub (hx j)).abs) (.of_forall fun p => ?_)
    exact (abs_sub_le _ (y p) _).trans (add_le_add
      (by rw [abs_sub_comm]; exact hy _ hi' _) (hy _ hj' _))
  obtain ⟨B,hB⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨B,hB,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨k,hk,h1,h2⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((he.eventually_lt_const h3).and (Metric.tendsto_nhds.mp hB _ h3))).exists
  filter_upwards [Metric.tendsto_nhds.mp (hx k) _ h3] with p hp
  have hv : dist (y p) (x k p) ≤ e k := by rw [Real.dist_eq]; exact hy k hk p
  linarith [dist_triangle (y p) (x k p) B,dist_triangle (x k p) (a k) B]

theorem mean_dist (μ : Measure W) [IsProbabilityMeasure μ] {f g : W → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ w, f w ∂μ) - ∫ w, g w ∂μ| ≤ ∫ w, |f w - g w| ∂μ := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

#print axioms approximate
#print axioms mean_dist
end SixBirdsBH.Replica.Gravitational.MarkedLimit
