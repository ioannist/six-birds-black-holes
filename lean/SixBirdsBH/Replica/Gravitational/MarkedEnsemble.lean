import SixBirdsBH.Replica.Gravitational.MarkedObserver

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
open RecordKernel
namespace Setup
variable (s : Setup) (c : Mesh s.T)

variable (b : Meter H)

theorem sizes_test (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (k : ℕ) :
    Tendsto (fun p : ℕ × Sample => s.finiteValue b k p.1 p.2)
      (physicalDraws s.h s.ha s.n) (𝓝 (s.nativeValue b k)) := by
  have ht := prior_heads bey s.ha s.hn hr s.hT s.hΦ s.hβ s.hm
    s.g s.hΩ b.init b.write b.score k
  refine ht.congr' ?_
  filter_upwards [(sizes (law s.h s.ha) s.hn).eventually (eventually_ge_atTop 2)] with p hp
  change 2 ≤ p.1 at hp
  unfold finiteValue B physical
  rw [if_pos hp]
  rfl

theorem single_order (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (k : ℕ) :
    Tendsto (s.onSizes fun d j => ∫ w,
      |s.P (c.δ j) (s.one c b k j) d w - s.nativeValue b k| ∂s.μ d)
      ordered (𝓝 0) := by
  have hout := to_mean (μ := s.μ) (fun d => (s.finite_data c b k d).1)
    (fun d => (s.finite_data c b k d).2) (s.sizes_test b bey hr k)
  refine reach (u := fun i j => ∫ w,
      |s.P (c.δ j) (s.one c b k j) (s.n i) w - s.nativeValue b k| ∂s.μ (s.n i))
      (.of_forall fun i => ?_) hout
  refine tendsto_integral_of_dominated_convergence (fun _ => 3 * ‖b.score‖ + |s.nativeValue b k|)
    (fun j => (((s.data (s.one_borel c b k j) _ _).2.sub
      measurable_const).abs).aestronglyMeasurable) (integrable_const _) ?_
    (.of_forall fun w => ((s.one_clock c b k (s.n i) w).sub_const _).abs)
  intro j
  refine .of_forall fun w => ?_
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (add_le_add
    (s.bounded (norm_nonneg _) (s.one_bound c b k j) (c.pos j) _ _).2 le_rfl)

end Setup

#print axioms Setup.sizes_test
#print axioms Setup.single_order
end SixBirdsBH.Replica.Gravitational.MarkedLimit
