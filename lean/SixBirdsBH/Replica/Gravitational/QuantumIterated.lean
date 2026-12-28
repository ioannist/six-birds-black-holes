import SixBirdsBH.Replica.Gravitational.MarkedReturn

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
/-- The extra inner-limit hypothesis is essential. For instance
(-1)^j / (i+1) satisfies the ordered estimate with limit zero. -/
theorem take_inner {u : ℕ × ℕ → ℝ} {v : ℕ → ℝ}
    (hu : Tendsto u ordered (𝓝 L))
    (hv : ∀ i, Tendsto (fun j => u (i,j)) atTop (𝓝 (v i))) :
    Tendsto v atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hu _ (half_pos hε)
  rw [ordered,eventually_curry_iff] at he
  filter_upwards [he] with i hi
  obtain ⟨j,hj,hj'⟩ := (hi.and (Metric.tendsto_nhds.mp (hv i) _ (half_pos hε))).exists
  rw [dist_comm] at hj'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hj' hj).trans_eq (add_halves ε))

#print axioms take_inner
end SixBirdsBH.Replica.Gravitational.MarkedLimit
