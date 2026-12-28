import SixBirdsBH.Decoding.TerminalCosts
import SixBirdsBH.Examples.ClassicalConverseControls

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

/-- Two distinct physical wires may pay two T gates in one T layer. -/
def parallelTLayer : GateLayer Bool :=
  ⟨{.single .t false,.single .t true},by simp,by
    intro g hg h hh hne
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hg hh
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
      simp_all [PlacedGate.touches,Set.disjoint_left]⟩

theorem parallel_T_currencies :
    multiDepth [.gates parallelTLayer]=1 ∧ multiGateCount [.gates parallelTLayer]=2 ∧
    multiTCount [.gates parallelTLayer]=2 ∧ multiTDepth [.gates parallelTLayer]=1 ∧
    multiMeasurementRounds [.gates parallelTLayer]=0 := by
  norm_num [multiDepth,multiGateCount,multiTCount,multiTDepth,multiMeasurementRounds,
    MultiInstruction.gateCount,MultiInstruction.tCount,MultiInstruction.isGate,parallelTLayer,PlacedGate.tCost]

theorem same_wire_parallel_rejected :
    ¬(↑({PlacedGate.single OneGate.h false,PlacedGate.single OneGate.t false} : Finset (PlacedGate Bool)) :
      Set (PlacedGate Bool)).Pairwise
        (fun g h => Disjoint {p : Bool | g.touches p} {p : Bool | h.touches p}) := by
  intro h
  have hd := h (show PlacedGate.single OneGate.h false∈
      (↑({PlacedGate.single OneGate.h false,PlacedGate.single OneGate.t false} : Finset (PlacedGate Bool)) : Set _) by simp)
    (show PlacedGate.single OneGate.t false∈
      (↑({PlacedGate.single OneGate.h false,PlacedGate.single OneGate.t false} : Finset (PlacedGate Bool)) : Set _) by simp)
    (by intro he; cases he)
  exact Set.disjoint_left.mp hd (show (PlacedGate.single OneGate.h false).touches false from rfl)
    (show (PlacedGate.single OneGate.t false).touches false from rfl)

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem zero_instruction_readout (a : ℕ) (out : Finset (AncillaWires W a))
    (decode : MultiHistory ([] : List (MultiInstruction (AncillaWires W a))) → Bool)
    (ρ : Density (Basis W)) :
    realizedReadout a [] out decode ρ=FiniteLaw.point (decode PUnit.unit) := by
  rw [realized_readout_return]
  exact program_empty_readout _ _ _

theorem zero_instruction_cannot_read_two_labels (a : ℕ) (out : Finset (AncillaWires W a))
    (decode : MultiHistory ([] : List (MultiInstruction (AncillaWires W a))) → Bool)
    (sources : Bool → Density (Basis W)) :
    ¬∀ d,realizedReadout a [] out decode (sources d)=FiniteLaw.point d := by
  intro hs
  have h0 := hs false
  have h1 := hs true
  rw [zero_instruction_readout] at h0 h1
  have he := congrArg (fun p : FiniteLaw Bool => p.mass false) (h0.symm.trans h1)
  norm_num [FiniteLaw.point] at he

theorem two_diary_uniform_terminal_program :
    ∃ c : MultiCode (ClassicalWires (Fin 2) Unit (Fin 0)) ((Fin 2) → Bool) 0
      ((twoDiaryConverseSchedule.compiled 3).length+1),
      ∀ (d : (Fin 2) → Bool) (f : Unit → Bool),
        codeReadout c (terminalClassicalRadiation twoDiaryConverseSchedule d f)=FiniteLaw.point d :=
  original_terminal_classical_code twoDiaryConverseSchedule (by omega)

theorem formation_uniform_terminal_program :
    ∃ c : MultiCode (ClassicalWires Unit Unit (Fin 0)) (Unit → Bool) 0
      ((coherentFormationSchedule.compiled 2).length+1),
      ∀ (d : Unit → Bool) (f : Unit → Bool),
        codeReadout c (terminalClassicalRadiation coherentFormationSchedule d f)=FiniteLaw.point d :=
  original_terminal_classical_code coherentFormationSchedule (by omega)

end SixBirdsBH.Examples
