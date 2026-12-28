import SixBirdsBH.Replica.Gravitational.QuantumMean
import SixBirdsBH.Replica.Gravitational.QuantumIterated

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


/-- Actual averaged expectation for every finite size d, including
sizes not on the final subsequence. -/
def rawAt (f : Payoffs) (d j : ℕ) :=
  ∫ w, s.Q (c.δ j) (rawTest s.T (c.δ j) (m := c.N j) f) d w ∂s.μ d

theorem raw_inner (f : Payoffs) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) (d : ℕ) :
    Tendsto (s.rawAt c f d) atTop (𝓝 (s.tickMean (s.books f) d)) := by
  refine (s.finite_mean c (s.books f) hF (s.book_bound f hF hf) d).congr ?_
  intro j
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  unfold Q jointBorn
  refine Finset.sum_congr rfl fun i _ => congrArg (fun y => s.π d w i * y) ?_
  unfold bohrQuantumRecordExpectation
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  rw [s.measure_slots c f j (s.energy_range w i) _ (s.frequency_range w u)]

/-- The limiting value at each finite d is the coherent expectation.
Only the next (size) limit is identified with the Mehler expansion. -/
theorem literal (bey : BeyTheorem24) (hr : DeterministicRows s.h s.R s.n)
    (f : Payoffs) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    (∀ d, Tendsto (s.rawAt c f d) atTop (𝓝 (s.tickMean (s.books f) d))) ∧
    ∃ B, Tendsto (s.prediction (s.books f)) atTop (𝓝 B) ∧
      Tendsto (fun i => s.tickMean (s.books f) (s.n i)) atTop (𝓝 B) := by
  have he := s.raw_inner c f hF hf
  obtain ⟨B,hp,hu⟩ := s.recorded_limit c f bey hr hF hf
  exact ⟨he,B,hp,take_inner hu (fun i => he (s.n i))⟩

def energyAtClock (f : C(ℝ,ℝ)) (d j : ℕ) :=
  ∫ w, s.Q (c.δ j) (fun e (r : Tape (c.N j)) => f (trajectory e r (Fin.last (c.N j))))
      d w ∂s.μ d

theorem literal_energy (bey : BeyTheorem24) (hr : DeterministicRows s.h s.R s.n)
    (f : C(ℝ,ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |f x| ≤ F) :
    (∀ d, Tendsto (s.energyAtClock c f d) atTop (𝓝 (s.tickMean (s.books (finalTest f)) d))) ∧
    ∃ B, Tendsto (s.prediction (s.books (finalTest f))) atTop (𝓝 B) ∧
      Tendsto (fun i => s.tickMean (s.books (finalTest f)) (s.n i)) atTop (𝓝 B) := by
  have he : s.energyAtClock c f = s.rawAt c (finalTest f) := by
    funext d j
    have hu : rawTest s.T (c.δ j) (m := c.N j) (finalTest f) =
        (fun e r => f (trajectory e r (Fin.last (c.N j)))) := by
      funext e r
      exact end_read _ _ _ _ _
    rw [energyAtClock,rawAt,hu]
  rw [he]
  exact s.literal c bey hr (finalTest f) hF (fun k z => hf _)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Actions s.l Y}

/-- Literal iterated limits on the clipped source. The same row witnesses
as in the ordered estimate suffice. No extra assumption on fixed-D limits,
level multiplicities, or agreement with a scalar chain at finite D. -/
theorem literal_from_words (bey : BeyTheorem24)
    (nativeSource : Native s.h A)
    (orderedSlots : ∀ j, Monotone (oldGrid s.l s.R (s.n j)))
    (words : SourceWords s.h s.R s.n A.mass) :
    Tendsto (s.prediction (s.books total)) atTop (𝓝 1) ∧
    (∀ (f : Payoffs) (M : ℝ), 0 ≤ M → (∀ k x, |f k x| ≤ M) →
      (∀ d, Tendsto (s.rawAt c f d) atTop (𝓝 (s.tickMean (s.books f) d))) ∧
      ∃ B, Tendsto (s.prediction (s.books f)) atTop (𝓝 B) ∧
        Tendsto (fun i => s.tickMean (s.books f) (s.n i)) atTop (𝓝 B)) ∧
    (∀ (f : C(ℝ,ℝ)) (M : ℝ), 0 ≤ M → (∀ x, |f x| ≤ M) →
      (∀ d, Tendsto (s.energyAtClock c f d) atTop (𝓝 (s.tickMean (s.books (finalTest f)) d))) ∧
      ∃ B, Tendsto (s.prediction (s.books (finalTest f))) atTop (𝓝 B) ∧
        Tendsto (fun i => s.tickMean (s.books (finalTest f)) (s.n i)) atTop (𝓝 B)) := by
  have hr := nativeSource.rows s.hn orderedSlots words
  exact ⟨s.no_loss c bey hr,fun f _ => s.literal c bey hr f,
    fun f _ => s.literal_energy c bey hr f⟩

end Setup

#print axioms Setup.raw_inner
#print axioms Setup.literal
#print axioms Setup.literal_energy
#print axioms Setup.literal_from_words
end SixBirdsBH.Replica.Gravitational.MarkedLimit
