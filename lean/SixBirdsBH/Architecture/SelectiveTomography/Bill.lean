import SixBirdsBH.Architecture.SelectiveTomography.Program

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography
set_option maxHeartbeats 2200000
variable {P : Type*} [Fintype P] [DecidableEq P]

theorem extended_y_subset (A : Finset P) (s : Selected A → Fin 4) :
    yWires (extendSetting A s) ⊆ A := by
  intro q hq
  have hy : extendSetting A s q=2 := by simpa [yWires] using hq
  by_contra hn
  simp [extendSetting,hn] at hy

theorem extended_h_subset (A : Finset P) (s : Selected A → Fin 4) :
    hWires (extendSetting A s) ⊆ A := by
  intro q hq
  have hh : extendSetting A s q=1 ∨ extendSetting A s q=2 := by simpa [hWires] using hq
  by_contra hn
  simp [extendSetting,hn] at hh

theorem selected_phase_count (A : Finset P) (s : Selected A → Fin 4) :
    multiGateCount (layerInstructions (phaseLayers (extendSetting A s)))≤A.card := by
  unfold phaseLayers tomographyGate
  split
  · simp only [Option.toList_some,layerInstructions,List.map_cons,List.map_nil,multiGateCount,
      List.sum_cons,List.sum_nil,MultiInstruction.gateCount,add_zero,yGateLayer]
    exact (Finset.card_image_le).trans (Finset.card_le_card (extended_y_subset A s))
  · simp [layerInstructions,multiGateCount]

theorem selected_h_count (A : Finset P) (s : Selected A → Fin 4) :
    multiGateCount (layerInstructions (hLayers (extendSetting A s)))≤A.card := by
  unfold hLayers
  split
  · simp only [layerInstructions,List.map_cons,List.map_nil,multiGateCount,
      List.sum_cons,List.sum_nil,MultiInstruction.gateCount,add_zero]
    change (Finset.map (SixBirdsBH.Decoding.PartialCut.TerminalBit.singleEmbedding .h)
      (hWires (extendSetting A s))).card≤A.card
    rw [Finset.card_map]
    exact Finset.card_le_card (extended_h_subset A s)
  · simp [layerInstructions,multiGateCount]

theorem selective_prefix_cost (A : Finset P) (hA : A.Nonempty) (w : List (GateLayer P)) :
    multiGateDepth (layerInstructions w++[selectiveZInstruction A hA])=w.length ∧
      multiMeasurementRounds (layerInstructions w++[selectiveZInstruction A hA])=1 ∧
      multiDepth (layerInstructions w++[selectiveZInstruction A hA])=w.length+1 := by
  induction w with
  | nil => simp [layerInstructions,selectiveZInstruction,multiGateDepth,multiMeasurementRounds,
      multiDepth,MultiInstruction.isGate]
  | cons g w ih =>
    simpa [layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth,MultiInstruction.isGate] using ih

/-- Paid quantum bill of the SAME actual selective word; zero extra fresh wires. -/
theorem selective_word_bill (A : Finset P) (s : Selected A → Fin 4) :
    multiGateDepth (selectiveWord A s)≤2 ∧
      multiMeasurementRounds (selectiveWord A s)≤1 ∧
      multiDepth (selectiveWord A s)≤3 ∧
      multiGateCount (selectiveWord A s)≤2*A.card ∧
      multiTCount (selectiveWord A s)=0 := by
  unfold selectiveWord
  by_cases hA : A.Nonempty
  · rw [selectiveProgram_of_nonempty A s hA]
    dsimp only
    have hd := selective_prefix_cost A hA (layers (extendSetting A s))
    have hl := layers_length (extendSetting A s)
    have hp := selected_phase_count A s
    have hh := selected_h_count A s
    have hc : multiGateCount
        (layerInstructions (layers (extendSetting A s))++[selectiveZInstruction A hA])=
        multiGateCount (layerInstructions (phaseLayers (extendSetting A s)))+
          multiGateCount (layerInstructions (hLayers (extendSetting A s))) := by
      simp [layers,layerInstructions,multiGateCount,selectiveZInstruction,MultiInstruction.gateCount]
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    simpa [multiTCount,layerInstructions,selectiveZInstruction,MultiInstruction.tCount]
      using layers_no_T (extendSetting A s)
  · rw [selectiveProgram_of_empty A s hA]
    simp [emptySelectedProgram,multiGateDepth,multiMeasurementRounds,multiDepth,multiGateCount,multiTCount]

theorem empty_selective_word (A : Finset P) (s : Selected A → Fin 4) (hA : A=∅) :
    selectiveWord A s=[] := by
  subst A
  rw [selectiveWord,selectiveProgram_of_empty _ _ (by simp)]
  rfl

/-- Singleton control is exactly the previously admitted selective-Z primitive. -/
theorem singleton_selective_round (q : P) :
    selectiveZRound ({q} : Finset P) (by simp)=singleZRound q := by
  apply Subtype.ext
  funext p
  simp [selectiveZRound,singleZRound]

/-- Full-access control is the ordinary full-Z round when a wire exists. -/
theorem full_selective_round (q : P) :
    selectiveZRound (Finset.univ : Finset P) ⟨q,Finset.mem_univ q⟩=allZRound q := by
  apply Subtype.ext
  funext p
  simp [selectiveZRound,allZRound]

#print axioms extended_y_subset
#print axioms extended_h_subset
#print axioms selected_phase_count
#print axioms selected_h_count
#print axioms selective_prefix_cost
#print axioms selective_word_bill
#print axioms empty_selective_word
#print axioms singleton_selective_round
#print axioms full_selective_round
end SixBirdsBH.Architecture.SelectiveTomography
