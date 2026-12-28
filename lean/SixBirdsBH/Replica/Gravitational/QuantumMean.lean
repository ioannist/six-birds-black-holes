import SixBirdsBH.Replica.Gravitational.QuantumTest
import SixBirdsBH.Replica.Gravitational.QuantumBorn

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
variable {Z : ℕ → Type*} [∀ k, MetricSpace (Z k)] [∀ k, CompactSpace (Z k)]
  (b : ∀ k, Meter (Z k))

/-- Physical continuous clock on the same averaged finite register.
It depends on the horizon but is independent of the approximating mesh. -/
def continuousBorn (d : ℕ) (w : Sample) :=
  ∑ k ∈ Finset.range d, Inner.expected (s.E d w) (s.B d w) s.g s.Ω
    (s.π d w) (b k) s.T k

def tickMean (d : ℕ) := ∫ w, s.continuousBorn b d w ∂s.μ d

theorem finite_draw (d : ℕ) (w : Sample) :
    Tendsto (fun j => s.Q (c.δ j) (s.full c b j) d w)
      atTop (𝓝 (s.continuousBorn b d w)) := by
  simp_rw [s.finite_quantum c b]
  exact tendsto_finset_sum _ (fun k _ => Inner.one_tick_limit (s.E d w) (s.B d w)
    s.g s.Ω (s.π d w) (b k) c k)

theorem finite_mean (hF : 0 ≤ F) (hb : ∀ k, ‖(b k).score‖ ≤ F) (d : ℕ) :
    Tendsto (fun j => ∫ w, s.Q (c.δ j) (s.full c b j) d w ∂s.μ d)
      atTop (𝓝 (s.tickMean b d)) := by
  exact tendsto_integral_of_dominated_convergence (fun _ => F)
    (fun j => (s.data (s.part_borel c b (c.N j+1) j) _ _).1.aestronglyMeasurable)
    (integrable_const _) (fun j => .of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact (s.bounded hF (s.all_bound c b hF hb (c.N j+1) j) (c.pos j) d w).1)
    (.of_forall fun w => s.finite_draw c b d w)

end Setup

#print axioms Setup.finite_draw
#print axioms Setup.finite_mean
end SixBirdsBH.Replica.Gravitational.MarkedLimit
