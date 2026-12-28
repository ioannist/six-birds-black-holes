import SixBirdsBH.Replica.Gravitational.EditedWhole
import SixBirdsBH.Replica.Gravitational.EditedClock
import SixBirdsBH.Replica.Gravitational.EditedRaw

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

def terminal (φ : C(ℝ,ℝ)) (d j : ℕ) :=
  ∫ w, readout s v (c.δ j) (fun e (z : Tape (c.N j)) =>
    φ (trajectory e z (Fin.last (c.N j)))) d w ∂μ s d

/-- The same prediction for all three laws. Each uses its own Gibbs
normalization and the same additional slope distribution. The inner
limit at every size retains the coherent, operation-valued clock. -/
theorem joint (bey : BeyTheorem24)
    (hr : DeterministicRows s.h s.R s.n) (hF : 0 ≤ F) (hf : ∀ k x, |f k x| ≤ F) :
    ∃ B, Tendsto (s.prediction (s.books f)) atTop (𝓝 B) ∧
      ∀ a : Side, (∀ d, Tendsto (raw s a c f d) atTop (𝓝 (nextMean s a f d))) ∧
        Tendsto (s.onSizes (raw s a c f)) ordered (𝓝 B) ∧
        Tendsto (fun i => nextMean s a f (s.n i)) atTop (𝓝 B) := by
  obtain ⟨B,hp,ho⟩ := s.recorded_limit c f bey hr hF hf
  refine ⟨B,hp,fun a => ?_⟩
  have he := (whole_zero s a c f bey hr hF hf).add (ho.congr' (untouched s c f).symm)
  rw [zero_add] at he
  have ha : Tendsto (s.onSizes (entire s a c f)) ordered (𝓝 B) :=
    he.congr (fun _ => sub_add_cancel _ _)
  rw [←raw_eq]
  exact ⟨fun d => inner s a c f d hF hf,ha,
    take_inner ha (fun i => inner s a c f (s.n i) hF hf)⟩

theorem population (bey : BeyTheorem24) (hr : DeterministicRows s.h s.R s.n)
    (φ : C(ℝ,ℝ)) (hF : 0 ≤ F) (hf : ∀ x, |φ x| ≤ F) :
    ∃ B, Tendsto (s.prediction (s.books (finalTest φ))) atTop (𝓝 B) ∧
      ∀ a : Side, (∀ d, Tendsto (terminal s a c φ d) atTop
        (𝓝 (nextMean s a (finalTest φ) d))) ∧
        Tendsto (s.onSizes (terminal s a c φ)) ordered (𝓝 B) ∧
        Tendsto (fun i => nextMean s a (finalTest φ) (s.n i)) atTop (𝓝 B) := by
  have he (a) : terminal s a c φ = raw s a c (finalTest φ) := by
    funext d j
    have hu : rawTest s.T (c.δ j) (m:=c.N j) (finalTest φ) =
        (fun e z => φ (trajectory e z (Fin.last (c.N j)))) := by
      funext e z
      exact end_read _ _ _ _ _
    rw [terminal,raw,hu]
  simp_rw [he]
  exact joint s c _ bey hr hF fun k z => hf _

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Actions s.l Y}

theorem from_words (bey : BeyTheorem24) (nativeSource : Native s.h A)
    (order : ∀ j, Monotone (oldGrid s.l s.R (s.n j)))
    (words : SourceWords s.h s.R s.n A.mass) :
    Tendsto (s.prediction (s.books Setup.total)) atTop (𝓝 1) ∧
    (∀ (f : Payoffs) (M : ℝ), 0 ≤ M → (∀ k x, |f k x| ≤ M) →
      ∃ B, Tendsto (s.prediction (s.books f)) atTop (𝓝 B) ∧
        ∀ a : Side, (∀ d, Tendsto (raw s a c f d) atTop (𝓝 (nextMean s a f d))) ∧
          Tendsto (s.onSizes (raw s a c f)) ordered (𝓝 B) ∧
          Tendsto (fun i => nextMean s a f (s.n i)) atTop (𝓝 B)) ∧
    (∀ (φ : C(ℝ,ℝ)) (M : ℝ), 0 ≤ M → (∀ x, |φ x| ≤ M) →
      ∃ B, Tendsto (s.prediction (s.books (finalTest φ))) atTop (𝓝 B) ∧
        ∀ a : Side, (∀ d, Tendsto (terminal s a c φ d) atTop
          (𝓝 (nextMean s a (finalTest φ) d))) ∧
          Tendsto (s.onSizes (terminal s a c φ)) ordered (𝓝 B) ∧
          Tendsto (fun i => nextMean s a (finalTest φ) (s.n i)) atTop (𝓝 B)) := by
  have hr := nativeSource.rows s.hn order words
  exact ⟨s.no_loss c bey hr,fun f _ => joint s c f bey hr,fun φ _ => population s c bey hr φ⟩

#print axioms terminal
#print axioms joint
#print axioms population
#print axioms from_words
end SixBirdsBH.Replica.Gravitational.MarkedLimit.Edited
