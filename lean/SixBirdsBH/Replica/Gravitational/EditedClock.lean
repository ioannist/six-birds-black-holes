import SixBirdsBH.Replica.Gravitational.EditedCut

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable {R : ℝ} {j : ℕ}


variable (s : Setup) (v : Side) (c : Mesh s.T)

variable (f : Payoffs)

def continuousAt (d : ℕ) (w : World) :=
  ∑ k ∈ Finset.range d, Inner.expected (level s v d w) (link s v d w) s.g s.Ω
    (prior s v d w) (bookOf s f k) s.T k

def nextMean (d : ℕ) := ∫ w, continuousAt s v f d w ∂μ s d

theorem finite_clock (d : ℕ) (w : World) :
    Tendsto (fun j => readout s v (c.δ j) (s.full c (bookOf s f) j) d w)
      atTop (𝓝 (continuousAt s v f d w)) := by
  let b := bookOf s f
  have he (j) : readout s v (c.δ j) (s.full c b j) d w =
      ∑ k ∈ Finset.range d, readout s v (c.δ j) (s.one c (b k) k j) d w := by
    have hu := Inner.restrict_born (level s v d w) (link s v d w) s.g s.Ω (c.δ j)
      (prior s v d w) (s.full c b j) (s.part c b d j)
      (fun e z h => by rw [Setup.full_eq,Setup.part_eq,if_pos h])
    unfold readout
    rw [hu]
    exact Inner.born_sum _ _ _ _ _ _ (fun k => s.one c (b k) k j) d
  refine (tendsto_finset_sum (Finset.range d) (fun k _ =>
    Inner.one_tick_limit (level s v d w) (link s v d w) s.g s.Ω
      (prior s v d w) (b k) c k)).congr (fun j => (he j).symm)

theorem inner (d : ℕ) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    Tendsto (entire s v c f d) atTop (𝓝 (nextMean s v f d)) := by
  exact tendsto_integral_of_dominated_convergence (fun _ => F)
    (fun j => (measure_result s v (s.part_borel c (bookOf s f) (c.N j+1) j)
      (c.δ j) d).aestronglyMeasurable)
    (integrable_const _) (fun j => .of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact bound s v hF (s.all_bound c _ hF (book_norm s f hF hf) (c.N j+1) j)
        (c.pos j) d w)
    (.of_forall fun w => finite_clock s v c f d w)

#print axioms continuousAt
#print axioms nextMean
#print axioms finite_clock
#print axioms inner
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
