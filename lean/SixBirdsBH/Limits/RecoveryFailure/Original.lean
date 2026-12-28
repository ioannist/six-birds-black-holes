import SixBirdsBH.Limits.RecoveryFailure.Kernel
import SixBirdsBH.Limits.RecoveryFailure.Prefix

/-! UNCHECKED until focused receipt. Original sampled-once schedule FAILURE
upper bounds at POSITIVE cuts, using the ACTUAL current prefix, not final-channel
transfer for interior access. Fixed J is chosen before the schedule draw. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryFailure
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Recovery.InputKernel
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

/-- Pointwise equivalence uses the actual compiled prefix, including clock0;
only the later probabilistic transfer requires positive clock. -/
theorem original_quantum_failure_iff (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) :
    ¬CoherentSuccess (sampledSchedule C tail) c J ↔
      BadQEvent (prefixChannel C tail c) (accessSet (order:=order) c J) := by
  have h1 := noBadQ_iff_coherent_success (sampledSchedule C tail) c J
  have h2 := noBadQ_iff_not_bad_event ((sampledSchedule C tail).compiled c.val)
    (accessSet (order:=order) c J) (prefixChannel C tail c) (prefix_label_image C tail c)
  tauto

theorem original_classical_failure_iff (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels order) (c : EvaporationClock (n+1))
    (J : Finset (ClassicalWires D F Z)) :
    ¬ClassicalSuccess (sampledSchedule C tail) c J ↔
      BadCEvent (prefixChannel C tail c) (accessSet (order:=order) c J) := by
  have h1 := noBadC_iff_classical_success (sampledSchedule C tail) c J
  have h2 := noBadC_iff_not_bad_event ((sampledSchedule C tail).compiled c.val)
    (accessSet (order:=order) c J) (prefixChannel C tail c) (prefix_label_image C tail c)
  tauto

/-- Exact failure-event return for the original source and retained original
schedule. Not an entropy-only Markov law or a hidden-schedule decoder. -/
theorem original_quantum_failure_law (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>¬CoherentSuccess (sampledSchedule x.1 x.2) c J)=
    eventMass uniformChannelLaw (fun C=>BadQEvent C (accessSet (order:=order) c J)) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order=>
      ¬CoherentSuccess (sampledSchedule x.1 x.2) c J)=
      (fun x=>BadQEvent (prefixChannel x.1 x.2 c) (accessSet (order:=order) c J)) := by
    funext x
    exact propext (original_quantum_failure_iff x.1 x.2 c J)
  rw [he]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>BadQEvent C (accessSet (order:=order) c J))
  rw [prefix_channel_marginal c hc] at hp
  exact hp.symm

theorem original_classical_failure_law (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>¬ClassicalSuccess (sampledSchedule x.1 x.2) c J)=
    eventMass uniformChannelLaw (fun C=>BadCEvent C (accessSet (order:=order) c J)) := by
  have he : (fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order=>
      ¬ClassicalSuccess (sampledSchedule x.1 x.2) c J)=
      (fun x=>BadCEvent (prefixChannel x.1 x.2 c) (accessSet (order:=order) c J)) := by
    funext x
    exact propext (original_classical_failure_iff x.1 x.2 c J)
  rw [he]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>BadCEvent C (accessSet (order:=order) c J))
  rw [prefix_channel_marginal c hc] at hp
  exact hp.symm

theorem original_quantum_failure_upper (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>¬CoherentSuccess (sampledSchedule x.1 x.2) c J)≤
      min 1 (((4^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)-Fintype.card D+Fintype.card F) : ℕ) *
        complementFraction (accessSet (order:=order) c J)) := by
  rw [original_quantum_failure_law c hc J]
  have h := static_badQ_upper (accessSet (order:=order) c J)
  rw [badQ_card] at h
  exact h

theorem original_classical_failure_upper (c : EvaporationClock (n+1)) (hc:0<c.val)
    (J : Finset (ClassicalWires D F Z)) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>¬ClassicalSuccess (sampledSchedule x.1 x.2) c J)≤
      min 1 (((2^Fintype.card D-1)*2^(Fintype.card (ClassicalWires D F Z)+Fintype.card F) : ℕ) *
        complementFraction (accessSet (order:=order) c J)) := by
  rw [original_classical_failure_law c hc J]
  have h := static_badC_upper (accessSet (order:=order) c J)
  rw [badC_card] at h
  exact h

/-- No uniform-prefix assertion is used at clock0: actual original budgets
are the diary size for EVERY retained sampled schedule. -/
theorem original_clock_zero (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (tail : SuffixChannels order) :
    coherentBudget (sampledSchedule C tail) 0=Fintype.card D ∧
    descriptiveBudget (sampledSchedule C tail) 0=Fintype.card D ∧
    operationalBudget (sampledSchedule C tail) 0=Fintype.card D :=
  ⟨coherentBudget_initial _,descriptiveBudget_initial _,operationalBudget_initial _⟩

#print axioms original_quantum_failure_iff
#print axioms original_classical_failure_iff
#print axioms original_quantum_failure_law
#print axioms original_classical_failure_law
#print axioms original_quantum_failure_upper
#print axioms original_classical_failure_upper
#print axioms original_clock_zero
end SixBirdsBH.Limits.RecoveryFailure
