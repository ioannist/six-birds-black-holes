import SixBirdsBH.Decoding.PartialCut.TerminalBit.Algebra

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.TerminalBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments
open SingleBit
variable {W : Type*} [Fintype W] [DecidableEq W]
local instance (p : Pauli W) : Decidable (HasMeasurement p) := Classical.propDecidable _

/-- The only charged measurement is the complete computational-basis round.
The empty/scalar branch is a constant free readout with no quantum step. -/
def terminalProgram (p : Pauli W) :
    (word : List (MultiInstruction W)) × (MultiHistory word → Bool) :=
  if h : HasMeasurement p then
    ⟨terminalZProgram h.choose (terminalLayers p),fun history =>
      signBit p ^^ weightedParity p (terminalZOutcome h.choose (terminalLayers p) history)⟩
  else ⟨[],fun _ => signBit p⟩

theorem terminalProgram_of_measurement (p : Pauli W) (hm : HasMeasurement p) :
    terminalProgram p=⟨terminalZProgram hm.choose (terminalLayers p),fun history =>
      signBit p ^^ weightedParity p (terminalZOutcome hm.choose (terminalLayers p) history)⟩ := by
  unfold terminalProgram
  exact dif_pos hm

theorem terminalProgram_of_scalar (p : Pauli W) (hm : ¬HasMeasurement p) :
    terminalProgram p=⟨[],fun _ => signBit p⟩ := by
  unfold terminalProgram
  exact dif_neg hm

def terminalWord (p : Pauli W) := (terminalProgram p).1
def terminalDecode (p : Pauli W) : MultiHistory (terminalWord p) → Bool := (terminalProgram p).2

def TerminalOnly (word : List (MultiInstruction W)) : Prop :=
  word=[] ∨ ∃ q layers,word=terminalZProgram q layers

theorem terminalWord_only (p : Pauli W) : TerminalOnly (terminalWord p) := by
  unfold terminalWord terminalProgram
  split
  · exact Or.inr ⟨_,terminalLayers p,rfl⟩
  · exact Or.inl rfl

theorem terminalWord_eigen (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (history : MultiHistory (terminalWord p)) :
    programWord MultiInstruction.instrument (terminalWord p) history*p.matrix=
      bitSign (terminalDecode p history) • programWord MultiInstruction.instrument (terminalWord p) history := by
  revert history
  change ∀ history : MultiHistory (terminalProgram p).1,
    programWord MultiInstruction.instrument (terminalProgram p).1 history*p.matrix=
      bitSign ((terminalProgram p).2 history) • programWord MultiInstruction.instrument (terminalProgram p).1 history
  by_cases hm : HasMeasurement p
  · rw [terminalProgram_of_measurement p hm]
    exact terminal_word_eigen p hp hm.choose
  · rw [terminalProgram_of_scalar p hm]
    intro history
    simp only [programWord,Matrix.one_mul]
    rw [no_measurement_matrix p hm,signedFactor_sign p hp]
    rfl

theorem hLayers_gate_count (p : Pauli W) :
    multiGateCount (layerInstructions (hLayers p))≤Fintype.card W := by
  unfold hLayers
  split
  · simp only [layerInstructions,List.map_cons,List.map_nil,multiGateCount,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,MultiInstruction.gateCount,add_zero]
    change (Finset.map (singleEmbedding .h) (xSet p)).card≤Fintype.card W
    rw [Finset.card_map]
    exact Finset.card_le_univ _
  · simp [layerInstructions,multiGateCount]

theorem terminal_z_gate_count (p : Pauli W) (q : W) :
    multiGateCount (terminalZProgram q (terminalLayers p))≤2*Fintype.card W := by
  have hs := rotationLayers_gate_count p
  have hh := hLayers_gate_count p
  have he : multiGateCount (terminalZProgram q (terminalLayers p))=
      multiGateCount (layerInstructions (rotationLayers p))+multiGateCount (layerInstructions (hLayers p)) := by
    simp [terminalZProgram,terminalLayers,layerInstructions,multiGateCount,List.map_append,
      MultiInstruction.gateCount,allZInstruction]
  omega

theorem terminal_z_no_T (p : Pauli W) (q : W) :
    multiTCount (terminalZProgram q (terminalLayers p))=0 := by
  have hsT (s : Finset W) (hs : s.Nonempty) :
      (MultiInstruction.gates (sdgLayer s hs)).tCount=0 := by
    change ∑ g∈sdgPlacements s,g.tCost=0
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hg
    rfl
  have hhT (s : Finset W) (hs : s.Nonempty) :
      (MultiInstruction.gates (parallelLayer .h s hs)).tCount=0 := by
    change ∑ g∈s.map (singleEmbedding .h),g.tCost=0
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hg
    rfl
  have hz (r : W) : (allZInstruction r).tCount=0 := rfl
  unfold terminalZProgram terminalLayers rotationLayers hLayers
  split <;> split <;>
    simp [layerInstructions,multiTCount,hsT,hhT,hz]

theorem terminalWord_bill (p : Pauli W) :
    multiGateDepth (terminalWord p)≤2 ∧ multiMeasurementRounds (terminalWord p)≤1 ∧
    multiDepth (terminalWord p)≤3 ∧ multiGateCount (terminalWord p)≤2*Fintype.card W ∧
    multiTCount (terminalWord p)=0 := by
  unfold terminalWord terminalProgram
  split
  · dsimp only
    have hc := terminal_z_cost (Exists.choose ‹HasMeasurement p›) (terminalLayers p)
    have hl := terminalLayers_length p
    refine ⟨?_,?_,?_,terminal_z_gate_count p _,terminal_z_no_T p _⟩
    · omega
    · omega
    · omega
  · simp [multiGateDepth,multiMeasurementRounds,multiDepth,multiGateCount,multiTCount]

def codeOfTerminalWord (word : List (MultiInstruction W)) (hw : multiDepth word≤3)
    (decode : MultiHistory word → Bool) : MultiCode W Bool 0 3 := by
  refine ⟨⟨0,by omega⟩,?_,?_⟩
  · exact ⟨word,(mem_multiBoundedWords word 3).mpr hw⟩
  · exact ⟨∅,decode⟩

theorem codeOfTerminalWord_readout (word : List (MultiInstruction W)) (hw : multiDepth word≤3)
    (decode : MultiHistory word → Bool) (ρ : Density (Basis W)) :
    codeReadout (codeOfTerminalWord word hw decode) ρ=multiReadout word decode ρ := by
  change realizedReadout 0 word ∅ decode ρ=multiReadout word decode ρ
  exact zero_ancilla_readout word ∅ decode ρ

def terminalCode (p : Pauli W) : MultiCode W Bool 0 3 :=
  codeOfTerminalWord (terminalWord p) (terminalWord_bill p).2.2.1 (terminalDecode p)

theorem terminalCode_point (p : Pauli W) (hp : p.matrixᴴ=p.matrix)
    (ρ : Density (Basis W)) (d : Bool) (hs : p.matrix*ρ.matrix=bitSign d • ρ.matrix) :
    codeReadout (terminalCode p) ρ=FiniteLaw.point d := by
  rw [terminalCode,codeOfTerminalWord_readout]
  exact readout_point_of_word_eigen _ _ p.matrix (terminalWord_eigen p hp) ρ d hs

end SixBirdsBH.Decoding.PartialCut.TerminalBit
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminalWord_only
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminalWord_eigen
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminalWord_bill
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.terminalCode_point
