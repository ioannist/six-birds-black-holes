import SixBirdsBH.Replica.Gravitational.EditedObserve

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

theorem signed (δ : ℝ) (d : ℕ) (w : World) (f g h : ℝ → Tape m → ℝ) (u : ℝ) :
    readout s v δ (fun e z => f e z - g e z + u*h e z) d w =
      readout s v δ f d w - readout s v δ g d w + u*readout s v δ h d w := by
  unfold readout jointBorn bohrQuantumRecordExpectation
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem residual (d j : ℕ) (w : World)
    (f g h : ℝ → Tape (c.N j) → ℝ) (hF : 0 ≤ F)
    (ht : ∀ e z, (f e z = g e z ∧ h e z = 1) ∨ (|f e z| ≤ F ∧ g e z = 0 ∧ h e z = 0)) :
    |readout s v (c.δ j) f d w - readout s v (c.δ j) g d w| ≤
      F - F*readout s v (c.δ j) h d w := by
  have he (u : ℝ) (hu : |u| = F) :
      |readout s v (c.δ j) f d w - readout s v (c.δ j) g d w +
        u*readout s v (c.δ j) h d w| ≤ F := by
    rw [←signed]
    refine bound s v hF (fun e z => ?_) (c.pos j) d w
    rcases ht e z with ⟨hf,hh⟩|⟨hf,hg,hh⟩
    · simp [hf,hh,hu]
    simpa [hg,hh] using hf
  have hp := (abs_le.mp (he F (abs_of_nonneg hF))).2
  have hn := (abs_le.mp (he (-F) (by rw [abs_neg,abs_of_nonneg hF]))).1
  rw [abs_le]
  constructor <;> linarith

#print axioms signed
#print axioms residual
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
