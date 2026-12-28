import SixBirdsBH.Prediction.QuantumPrefixSplit.Reference
import SixBirdsBH.Prediction.QuantumPrefixSplit.Bell

/-! UNCOMPILED original-source known-prefix split under the SAME actual
complete physical-channel uniform law. This does not evaluate a uniform C3
prefix ensemble or prove that its entropy process is non-Markov. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsBH SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.UniformNormalizerChannels

/-- The future is the actual complete finite physical-channel law on hole1,2.
Its chosen native realizer is fixed before the source/cut observation. -/
def nextPureEvent (preWord : List (CliffordGate (Fin 3)))
    (C : PhysicalNormalizerChannel (Fin 2)) : Bool := by
  classical
  exact decide ((prefixSchedule preWord (futureChannelWord C)).entropy prefixInput 2 = 0)

def nextPureLaw (preWord : List (CliffordGate (Fin 3))) : FiniteLaw Bool :=
  (uniformChannelLaw (W:=Fin 2)).push (nextPureEvent preWord)

theorem ghz_event_false (C : PhysicalNormalizerChannel (Fin 2)) :
    nextPureEvent ghzPrefix C = false := by
  simp [nextPureEvent,ne_of_gt (original_ghz_next_entropy_pos (futureChannelWord C))]

theorem bell_identity_event_true : nextPureEvent bellPairPrefix identityHoleChannel = true := by
  simp [nextPureEvent,identity_channel_entropy,original_bell_identity_word_entropy]

/-- The zero event probability follows from the actual source/cut theorem
for EVERY future native realizer, not an asserted transition histogram. -/
theorem ghz_true_mass_zero : (nextPureLaw ghzPrefix).mass true=0 := by
  simp [nextPureLaw,FiniteLaw.push,ghz_event_false]

/-- The actual identity CHANNEL is one positive atom of the SAME law. Its
reference-correlated realizer is transported upstream; empty syntax is not assumed. -/
theorem bell_true_mass_positive : 0 < (nextPureLaw bellPairPrefix).mass true := by
  have h := (uniformChannelLaw (W:=Fin 2)).mass_le_push
    (nextPureEvent bellPairPrefix) identityHoleChannel
  rw [bell_identity_event_true] at h
  exact lt_of_lt_of_le (uniformChannel_positive identityHoleChannel) h

theorem nextPureLaws_distinct : nextPureLaw bellPairPrefix ≠ nextPureLaw ghzPrefix := by
  intro h
  have hm := congrArg (fun μ : FiniteLaw Bool => μ.mass true) h
  dsimp only at hm
  rw [ghz_true_mass_zero] at hm
  exact (ne_of_gt bell_true_mass_positive) hm

/-- BOTH actual source prefixes have the same current named exterior entropy,
for every C in the same complete future physical-channel carrier. -/
theorem original_equal_current_entropy (C : PhysicalNormalizerChannel (Fin 2)) :
    (prefixSchedule bellPairPrefix (futureChannelWord C)).entropy prefixInput 1 = 1 ∧
    (prefixSchedule ghzPrefix (futureChannelWord C)).entropy prefixInput 1 = 1 :=
  ⟨original_bell_current_entropy _,original_ghz_current_entropy _⟩

/-- Original finite failure of a universal entropy-only KNOWN-PREFIX row.
The domain contains actual legal first words on the original n3/m1/k0 source.
There is no assertion about a law after averaging unknown C3 prefixes. -/
theorem original_known_prefix_row_does_not_descend :
    ¬∃ K : ℝ → FiniteLaw Bool, ∀ preWord : List (CliffordGate (Fin 3)),
      K ((prefixSchedule preWord []).entropy prefixInput 1) = nextPureLaw preWord := by
  rintro ⟨K,hK⟩
  have hb := hK bellPairPrefix
  have hg := hK ghzPrefix
  rw [original_bell_current_entropy] at hb
  rw [original_ghz_current_entropy] at hg
  exact nextPureLaws_distinct (hb.symm.trans hg)

#print axioms ghz_event_false
#print axioms bell_identity_event_true
#print axioms ghz_true_mass_zero
#print axioms bell_true_mass_positive
#print axioms nextPureLaws_distinct
#print axioms original_equal_current_entropy
#print axioms original_known_prefix_row_does_not_descend
end SixBirdsBH.Prediction.QuantumPrefixSplit
