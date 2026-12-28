import SixBirdsBH.Prediction.QuantumPrefixSplit.Schedule

/-! UNCOMPILED fixed-word original-interface witnesses. This is TWO small
kernel rank calculations through the proved ORIGINAL schedule entropy return,
not a future-channel census or a supplied entropy/purity criterion. The
identity-CHANNEL representative return is a separate remaining obligation.
-/
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.QuantumPrefixSplit
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn

private theorem bell_current_readout :
    packedReadout 1 (numericQuantum 3 1 0 (by decide) (fun _ => false) ++
      bellPairPrefix.map (CliffordGate.map (physicalEmbedding 3 4 (by decide)))) = 1 := by
  decide

private theorem bell_identity_next_readout :
    packedReadout 3 (numericQuantum 3 1 0 (by decide) (fun _ => false) ++
      bellPairPrefix.map (CliffordGate.map (physicalEmbedding 3 4 (by decide)))) = 0 := by
  decide

/-- Named ORIGINAL schedule entropy at the actual first cut. The later
future word is arbitrary and has not acted; full source is the diary Bell source. -/
theorem original_bell_current_entropy (future : List (CliffordGate (Fin 2))) :
    (prefixSchedule bellPairPrefix future).entropy prefixInput 1 = 1 := by
  change (prefixSchedule bellPairPrefix future).entropy
    (quantumInput 3 1 0 (by decide) 0) 1 = 1
  rw [original_quantum_entropy prefixInput_production_valid]
  have hm : radiationMask prefixOrder 1=1 := by decide
  rw [hm]
  simp only [legalPrefix,compiled_first]
  exact_mod_cast bell_current_readout

/-- Literal identity FUTURE WORD gives a pure next radiation marginal in
this exact source. Turning it into the identity CHANNEL atom is not assumed. -/
theorem original_bell_identity_word_entropy :
    (prefixSchedule bellPairPrefix []).entropy prefixInput 2 = 0 := by
  change (prefixSchedule bellPairPrefix []).entropy
    (quantumInput 3 1 0 (by decide) 0) 2 = 0
  rw [original_quantum_entropy prefixInput_production_valid]
  have hm : radiationMask prefixOrder 2=3 := by decide
  rw [hm]
  simp only [legalPrefix,compiled_second,List.map_nil,List.append_nil]
  exact_mod_cast bell_identity_next_readout

#print axioms original_bell_current_entropy
#print axioms original_bell_identity_word_entropy
end SixBirdsBH.Prediction.QuantumPrefixSplit
