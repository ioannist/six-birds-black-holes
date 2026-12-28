import SixBirdsBH.Decoding.TerminalReadout

noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Decoding
open SixBirdsBH.Evaporation
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem gateInstructions_gateDepth (w : List (PlacedGate W)) :
    multiGateDepth (gateInstructions w)=w.length := by
  simp [multiGateDepth,gateInstructions,MultiInstruction.isGate]

theorem gateInstructions_measurementRounds (w : List (PlacedGate W)) :
    multiMeasurementRounds (gateInstructions w)=0 := by
  simp [multiMeasurementRounds,gateInstructions,MultiInstruction.isGate]

theorem gateInstructions_gateCount (w : List (PlacedGate W)) :
    multiGateCount (gateInstructions w)=w.length := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [multiGateCount,gateInstructions,MultiInstruction.gateCount,singletonLayer] at ih ⊢; omega

theorem gateInstructions_TCount (w : List (PlacedGate W)) :
    multiTCount (gateInstructions w)=(w.map PlacedGate.tCost).sum := by
  induction w with
  | nil => rfl
  | cons g w ih => simpa [multiTCount,gateInstructions,MultiInstruction.tCount,singletonLayer] using congrArg (g.tCost+·) ih


theorem multiTDepth_zero_of_TCount_zero (w : List (MultiInstruction W)) (h : multiTCount w=0) :
    multiTDepth w=0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change a.tCount+multiTCount w=0 at h
    have he := Nat.add_eq_zero_iff.mp h
    simpa [multiTDepth,he.1] using ih he.2

theorem ofCliffordGate_inverse_no_T (g : CliffordGate W) : (ofCliffordGate g).inverse.tCost=0 := by
  cases g with
  | single g q => cases g <;> rfl
  | cx c t h => rfl

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem terminalInverseWord_no_T (S : LegalSchedule order) (g : PlacedGate (ClassicalWires D F Z))
    (hg : g∈terminalInverseWord S) : g.tCost=0 := by
  unfold terminalInverseWord placedInverseWord at hg
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hg
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hh)
  exact ofCliffordGate_inverse_no_T g

/-- This is a constructive uniform upper bound, not an optimal depth claim.
Each inverse primitive occupies a singleton gate layer; the final local Z tests
share one declared parallel measurement round. -/
theorem terminal_decoder_resources (S : LegalSchedule order) (q : ClassicalWires D F Z) :
    multiDepth (terminalDecoder S q)=(S.compiled n).length+1 ∧
    multiGateDepth (terminalDecoder S q)=(S.compiled n).length ∧
    multiGateCount (terminalDecoder S q)=(S.compiled n).length ∧
    multiMeasurementRounds (terminalDecoder S q)=1 ∧
    multiTCount (terminalDecoder S q)=0 := by
  refine ⟨terminal_decoder_depth S q,?_,?_,?_,?_⟩
  · simp [terminalDecoder,multiGateDepth,List.countP_append,gateInstructions,MultiInstruction.isGate,
      terminalInverseWord,placedInverseWord,allZInstruction,Function.comp_def]
  · simp only [terminalDecoder,multiGateCount,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,MultiInstruction.gateCount,allZInstruction,zero_add,add_zero]
    change multiGateCount (gateInstructions (terminalInverseWord S))=(S.compiled n).length
    rw [gateInstructions_gateCount]
    simp [terminalInverseWord,placedInverseWord]
  · simp [terminalDecoder,multiMeasurementRounds,List.countP_append,gateInstructions,
      MultiInstruction.isGate,allZInstruction]
  · simp only [terminalDecoder,multiTCount,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,MultiInstruction.tCount,allZInstruction,zero_add,add_zero]
    change multiTCount (gateInstructions (terminalInverseWord S))=0
    rw [gateInstructions_TCount]
    apply List.sum_eq_zero
    intro k hk
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hk
    exact terminalInverseWord_no_T S g hg

theorem terminal_decoder_TDepth (S : LegalSchedule order) (q : ClassicalWires D F Z) :
    multiTDepth (terminalDecoder S q)=0 :=
  multiTDepth_zero_of_TCount_zero _ (terminal_decoder_resources S q).2.2.2.2

end SixBirdsBH.Decoding
