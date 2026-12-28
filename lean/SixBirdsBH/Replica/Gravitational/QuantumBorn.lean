import SixBirdsBH.Replica.Gravitational.QuantumRank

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
variable (E : ListOf D) (B : Coupling D) (g Ω : ℝ)

theorem born_sum (δ : ℝ) (π : ListOf D) (u : ℕ → ℝ → Tape m → ℝ) (K : ℕ) :
    jointBorn E B g Ω δ π (fun e r => ∑ k ∈ Finset.range K, u k e r) =
      ∑ k ∈ Finset.range K, jointBorn E B g Ω δ π (u k) := by
  unfold jointBorn bohrQuantumRecordExpectation
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem restrict_born (δ : ℝ) (π : ListOf D) (u v : ℝ → Tape m → ℝ)
    (huv : ∀ e r, events r < D → u e r = v e r) :
    jointBorn E B g Ω δ π u = jointBorn E B g Ω δ π v := by
  unfold jointBorn
  refine Finset.sum_congr rfl fun i _ => congrArg (fun x => π i * x) ?_
  rw [← identity,← identity]
  unfold run
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_one]
  by_cases h : seq E B g Ω δ y j i = 0
  · simp [h]
  rw [huv _ _ (cutoff E B g Ω y i j h)]

end Inner

namespace Setup
variable (s : Setup) (c : Mesh s.T)
variable {Z : ℕ → Type*} [∀ k, MetricSpace (Z k)] [∀ k, CompactSpace (Z k)]
  (b : ∀ k, Meter (Z k))
omit [∀ k, CompactSpace (Z k)] in
theorem finite_quantum (d j : ℕ) (w : Sample) :
    s.Q (c.δ j) (s.full c b j) d w =
      ∑ k ∈ Finset.range d, s.Q (c.δ j) (s.one c (b k) k j) d w := by
  have he := Inner.restrict_born (s.E d w) (s.B d w) s.g s.Ω (c.δ j) (s.π d w)
    (s.full c b j) (s.part c b d j)
    (fun e r h => by rw [full_eq,part_eq,if_pos h])
  unfold Q
  rw [he]
  exact Inner.born_sum _ _ _ _ _ _ (fun k => s.one c (b k) k j) d
end Setup

#print axioms Inner.born_sum
#print axioms Inner.restrict_born
#print axioms Setup.finite_quantum
end SixBirdsBH.Replica.Gravitational.MarkedLimit
