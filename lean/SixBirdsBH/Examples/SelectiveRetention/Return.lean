import SixBirdsBH.Examples.SelectiveRetention.Original

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Examples.SelectiveRetention
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.SelectiveTomography
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- First actual path: native partial-Z on F, trace F, then forget its record. -/
def selectiveOutput : Density (Ext × Basis (Unselected formationSelection)) :=
  ((retainedRecord formationSelection (fun _ => 0) originalInput).reindex
    (Equiv.prodComm _ _)).marginalRight

/-- Second actual path: old native full-current-radiation Z, sum ALL records
including D's bit, and trace F ONLY. D remains a quantum output in both paths. -/
def fullOutput : Density (Ext × Basis (Unselected formationSelection)) :=
  (((((multiProgram (nativeWord (fun _ : Rad => (0 : Fin 4)))).withReference Ext).forget.apply
    originalInput).reindex (referenceSelectionChart formationSelection))).marginalRight

theorem selective_output_return : selectiveOutput=
    (originalInput.reindex (referenceSelectionChart formationSelection)).marginalRight :=
  retained_reference_marginal _ _ _

/-- Actual retained diary/reference off-diagonal, in the EF=0 block. -/
theorem selective_joint_offdiag :
    selectiveOutput.matrix (extWord 0 0,retainedWord 0) (extWord 1 0,retainedWord 1)=(1/4:ℂ) := by
  rw [selective_output_return]
  change (∑ a : Basis (Selected formationSelection),originalInput.matrix
    (extWord 0 0,(outputChart formationSelection).symm (a,retainedWord 0))
    (extWord 1 0,(outputChart formationSelection).symm (a,retainedWord 1)))=_
  simp_rw [selected_chart_word,original_input_entry]
  rw [← formationBasis.symm.sum_comp (fun a : Basis (Selected formationSelection) =>
    if formationBasis a=0 ∧ formationBasis a=0 then (1/4:ℂ) else 0)]
  simp

theorem full_joint_offdiag :
    fullOutput.matrix (extWord 0 0,retainedWord 0) (extWord 1 0,retainedWord 1)=0 := by
  change (∑ a : Basis (Selected formationSelection),
    (((multiProgram (nativeWord (fun _ : Rad => (0 : Fin 4)))).withReference Ext).forget.apply
      originalInput).matrix
      (extWord 0 0,(outputChart formationSelection).symm (a,retainedWord 0))
      (extWord 1 0,(outputChart formationSelection).symm (a,retainedWord 1)))=_
  simp_rw [selected_chart_word,native_zero_forget_entry ⟨diaryWire⟩]
  have h (f : Qubit) : radWord 0 f≠radWord 1 f := by
    intro he
    have hv:=congrArg (fun p : Basis Rad => p diaryWire) he
    simpa [radWord] using hv
  simp [h]

theorem actual_retained_channels_distinct : selectiveOutput≠fullOutput := by
  intro h
  have he:=congrArg (fun ρ : Density (Ext × Basis (Unselected formationSelection)) =>
    ρ.matrix (extWord 0 0,retainedWord 0) (extWord 1 0,retainedWord 1)) h
  change selectiveOutput.matrix (extWord 0 0,retainedWord 0) (extWord 1 0,retainedWord 1)=
    fullOutput.matrix (extWord 0 0,retainedWord 0) (extWord 1 0,retainedWord 1) at he
  rw [selective_joint_offdiag,full_joint_offdiag] at he
  norm_num at he

theorem zero_layer_list {W : Type*} [Fintype W] [DecidableEq W] :
    layers (fun _ : W => (0 : Fin 4))=[] := by
  simp [layers,phaseLayers,tomographyGate,hLayers,hWires]

theorem selective_exact_bill :
    multiGateDepth (selectiveWord formationSelection (fun _ => 0))=0 ∧
    multiMeasurementRounds (selectiveWord formationSelection (fun _ => 0))=1 ∧
    multiDepth (selectiveWord formationSelection (fun _ => 0))=1 ∧
    multiGateCount (selectiveWord formationSelection (fun _ => 0))=0 ∧
    multiTCount (selectiveWord formationSelection (fun _ => 0))=0 := by
  have h : formationSelection.Nonempty := by simp [formationSelection]
  rw [selectiveWord,selectiveProgram_of_nonempty _ _ h]
  have hs : extendSetting formationSelection (fun _ => (0 : Fin 4))=(fun _ => 0) := by
    funext q
    simp [extendSetting]
  dsimp only
  rw [hs,zero_layer_list]
  simp [layerInstructions,selectiveZInstruction,multiGateDepth,multiMeasurementRounds,multiDepth,
    multiGateCount,multiTCount,MultiInstruction.isGate,MultiInstruction.gateCount,MultiInstruction.tCount]

theorem full_exact_bill :
    multiGateDepth (nativeWord (fun _ : Rad => (0 : Fin 4)))=0 ∧
    multiMeasurementRounds (nativeWord (fun _ : Rad => (0 : Fin 4)))=1 ∧
    multiDepth (nativeWord (fun _ : Rad => (0 : Fin 4)))=1 ∧
    multiGateCount (nativeWord (fun _ : Rad => (0 : Fin 4)))=0 ∧
    multiTCount (nativeWord (fun _ : Rad => (0 : Fin 4)))=0 := by
  rw [nativeWord,nativeProgram_of_nonempty _ ⟨diaryWire⟩]
  dsimp only
  rw [zero_layer_list]
  simp [terminalZProgram,layerInstructions,allZInstruction,multiGateDepth,multiMeasurementRounds,
    multiDepth,multiGateCount,multiTCount,MultiInstruction.isGate,MultiInstruction.gateCount,MultiInstruction.tCount]

#print axioms selective_output_return
#print axioms selective_joint_offdiag
#print axioms full_joint_offdiag
#print axioms actual_retained_channels_distinct
#print axioms zero_layer_list
#print axioms selective_exact_bill
#print axioms full_exact_bill
end SixBirdsBH.Examples.SelectiveRetention
