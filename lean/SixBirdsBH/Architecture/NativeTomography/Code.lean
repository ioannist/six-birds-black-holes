import SixBirdsBH.Architecture.NativeTomography.Effect

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Decoding.PartialCut.TerminalBit
set_option maxHeartbeats 2200000
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The empty physical register has its unique free outcome and no round. -/
def emptyProgram (h : ¬Nonempty W) :
    (word : List (MultiInstruction W)) × (MultiHistory word ≃ Basis W) := by
  letI : IsEmpty W := not_nonempty_iff.mp h
  exact ⟨[],{
    toFun := fun _ => zeroWord W
    invFun := fun _ => PUnit.unit
    left_inv := by intro h; cases h; rfl
    right_inv := by intro b; exact Subsingleton.elim _ _ }⟩

def nativeProgram (s : W → Fin 4) :
    (word : List (MultiInstruction W)) × (MultiHistory word ≃ Basis W) :=
  if h : Nonempty W then
    ⟨terminalZProgram (Classical.choice h) (layers s),terminalZOutcome (Classical.choice h) (layers s)⟩
  else emptyProgram h

theorem nativeProgram_of_nonempty (s : W → Fin 4) (h : Nonempty W) :
    nativeProgram s=⟨terminalZProgram (Classical.choice h) (layers s),
      terminalZOutcome (Classical.choice h) (layers s)⟩ := by
  unfold nativeProgram
  exact dif_pos h

theorem nativeProgram_of_empty (s : W → Fin 4) (h : ¬Nonempty W) :
    nativeProgram s=emptyProgram h := by
  unfold nativeProgram
  exact dif_neg h

def nativeWord (s : W → Fin 4) := (nativeProgram s).1
def nativeOutcome (s : W → Fin 4) : MultiHistory (nativeWord s) ≃ Basis W := (nativeProgram s).2

theorem nonempty_terminal_bill (q : W) (s : W → Fin 4) :
    multiGateDepth (terminalZProgram q (layers s))≤2 ∧
      multiMeasurementRounds (terminalZProgram q (layers s))=1 ∧
      multiDepth (terminalZProgram q (layers s))≤3 ∧
      multiGateCount (terminalZProgram q (layers s))≤2*Fintype.card W ∧
      multiTCount (terminalZProgram q (layers s))=0 := by
  have hd := terminal_z_cost q (layers s)
  have hl := layers_length s
  have hc : multiGateCount (terminalZProgram q (layers s))=
      multiGateCount (layerInstructions (phaseLayers s))+multiGateCount (layerInstructions (hLayers s)) := by
    simp [terminalZProgram,layers,layerInstructions,multiGateCount,List.map_append,
      MultiInstruction.gateCount,allZInstruction]
  have hp := phase_gate_count s
  have hh := h_gate_count s
  refine ⟨by omega,hd.2.1,by omega,by omega,?_⟩
  simpa [terminalZProgram,multiTCount,allZInstruction,MultiInstruction.tCount] using layers_no_T s

theorem nativeWord_bill (s : W → Fin 4) :
    multiGateDepth (nativeWord s)≤2 ∧ multiMeasurementRounds (nativeWord s)≤1 ∧
      multiDepth (nativeWord s)≤3 ∧ multiGateCount (nativeWord s)≤2*Fintype.card W ∧
      multiTCount (nativeWord s)=0 := by
  unfold nativeWord nativeProgram
  split
  · dsimp only
    have h:=nonempty_terminal_bill (Classical.choice ‹Nonempty W›) s
    exact ⟨h.1,by omega,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  · simp [emptyProgram,multiGateDepth,multiMeasurementRounds,multiDepth,multiGateCount,multiTCount]

theorem nativeWord_terminal_only (s : W → Fin 4) :
    nativeWord s=[] ∨ ∃ q w,nativeWord s=terminalZProgram q w := by
  unfold nativeWord nativeProgram
  split
  · exact Or.inr ⟨_,layers s,rfl⟩
  · exact Or.inl rfl

theorem native_probability (s : W → Fin 4) (ρ : Density (Basis W)) (h : MultiHistory (nativeWord s)) :
    (multiProgram (nativeWord s)).probability h ρ=
      outcomeProbability (tomographyPOVM s) (nativeOutcome s h) ρ := by
  revert h
  change ∀ h : MultiHistory (nativeProgram s).1,
    (multiProgram (nativeProgram s).1).probability h ρ=
      outcomeProbability (tomographyPOVM s) ((nativeProgram s).2 h) ρ
  by_cases hw : Nonempty W
  · rw [nativeProgram_of_nonempty s hw]
    exact fun h => terminal_probability _ s h ρ
  · rw [nativeProgram_of_empty s hw]
    letI : IsEmpty W := not_nonempty_iff.mp hw
    change ∀ h : MultiHistory [],(multiProgram []).probability h ρ=
      outcomeProbability (tomographyPOVM s) (zeroWord W) ρ
    intro h
    have he (b : Basis W) : (tomographyPOVM s).effect b=1 := by
      ext a c
      have hac : a=c := Subsingleton.elim _ _
      simp [tomographyPOVM,FiniteTensor.matrix_apply,Matrix.one_apply,hac]
    simp [multiProgram,program,Instrument.probability,Instrument.branch,krausMap,programWord,
      outcomeProbability,he,ρ.trace_one]

theorem native_full_outcome (s : W → Fin 4) (ρ : Density (Basis W)) (b : Basis W) :
    (multiReadout (nativeWord s) (nativeOutcome s) ρ).mass b=
      outcomeProbability (tomographyPOVM s) b ρ := by
  change (∑ h : MultiHistory (nativeWord s),if nativeOutcome s h=b then
    (multiProgram (nativeWord s)).probability h ρ else 0)=_
  simp_rw [native_probability]
  rw [(nativeOutcome s).sum_comp (fun c => if c=b then outcomeProbability (tomographyPOVM s) c ρ else 0)]
  simp

def codeOfWord {B : Type*} [Fintype B] (word : List (MultiInstruction W)) (hw : multiDepth word≤3)
    (decode : MultiHistory word → B) : MultiCode W B 0 3 := by
  refine ⟨⟨0,by omega⟩,?_,?_⟩
  · exact ⟨word,(mem_multiBoundedWords word 3).mpr hw⟩
  · exact ⟨∅,decode⟩

theorem codeOfWord_readout {B : Type*} [Fintype B] [DecidableEq B]
    (word : List (MultiInstruction W)) (hw : multiDepth word≤3) (decode : MultiHistory word → B)
    (ρ : Density (Basis W)) : codeReadout (codeOfWord word hw decode) ρ=multiReadout word decode ρ := by
  change realizedReadout 0 word ∅ decode ρ=multiReadout word decode ρ
  exact zero_ancilla_readout word ∅ decode ρ

def nativeCode (s : W → Fin 4) : MultiCode W (Basis W) 0 3 :=
  codeOfWord (nativeWord s) (nativeWord_bill s).2.2.1 (nativeOutcome s)

theorem nativeCode_full_outcome (s : W → Fin 4) (ρ : Density (Basis W)) (b : Basis W) :
    (codeReadout (nativeCode s) ρ).mass b=outcomeProbability (tomographyPOVM s) b ρ := by
  rw [nativeCode,codeOfWord_readout]
  exact native_full_outcome s ρ b

end SixBirdsBH.Architecture.NativeTomography
#print axioms SixBirdsBH.Architecture.NativeTomography.nonempty_terminal_bill
#print axioms SixBirdsBH.Architecture.NativeTomography.nativeWord_bill
#print axioms SixBirdsBH.Architecture.NativeTomography.nativeWord_terminal_only
#print axioms SixBirdsBH.Architecture.NativeTomography.native_probability
#print axioms SixBirdsBH.Architecture.NativeTomography.native_full_outcome
#print axioms SixBirdsBH.Architecture.NativeTomography.nativeCode_full_outcome
