import SixBirdsBH.Replica.Gravitational.QuantumConvergence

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
namespace Inner
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ) (π : ListOf D) (b : Meter H)

/-- The finite-size continuous expectation keeps the whole collective
operation on every degenerate eigenspace. -/
def expected (T : ℝ) (k : ℕ) :=
  ∑ i, π i * exactCount E B g Ω i T b.write b.score k (T,b.init (E i),1)

theorem one_tick_limit (c : Mesh T) (k : ℕ) :
    Tendsto (fun j => jointBorn E B g Ω (c.δ j) π
      (fun e => inspect T (c.δ j) b.write b.score (c.N j) k (b.init e)))
      atTop (𝓝 (expected E B g Ω π b T k)) := by
  have ht : Tendsto (fun j => (c.N j : ℝ) * c.δ j) atTop (𝓝 T) := by
    exact tendsto_const_nhds.congr (fun j => (c.time j).symm)
  unfold jointBorn expected
  refine tendsto_finset_sum _ (fun i _ => Tendsto.const_mul _ ?_)
  refine (count_limit E B g Ω i T b.write b.score k c.pos c.tends ht
    tendsto_const_nhds tendsto_const_nhds).congr ?_
  intro j
  exact identity _ _ _ _ _ _ _
end Inner

#print axioms Inner.one_tick_limit
end SixBirdsBH.Replica.Gravitational.MarkedLimit
