import SixBirdsBH.Decoding.TerminalZ

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Measure exactly one physical wire; every other local factor is idle. -/
def singleZRound (q : W) : PauliRound W :=
  ⟨fun p => if p=q then some .z else none,⟨q,by simp⟩⟩
def singleZInstruction (q : W) : MultiInstruction W := .measure (singleZRound q)

def singleZOutcome (q : W) : (singleZInstruction q).Outcome ≃ Qubit where
  toFun h := by simpa [singleZInstruction,singleZRound] using h q
  invFun t p := by
    by_cases hp : p=q
    · simpa [singleZInstruction,singleZRound,hp] using t
    · simpa [singleZInstruction,singleZRound,hp] using (() : Unit)
  left_inv h := by
    funext p
    by_cases hp : p=q
    · subst p; simp [singleZInstruction,singleZRound]
    · haveI : Subsingleton (LocalOutcome ((singleZRound q).val p)) := by
        simp only [singleZRound,if_neg hp,LocalOutcome]
        infer_instance
      exact Subsingleton.elim _ _
  right_inv t := by simp [singleZInstruction,singleZRound]

def singleZProgram (q : W) := [singleZInstruction q]
def singleZHistory (q : W) : MultiHistory (singleZProgram q) ≃ Qubit :=
  (finalOutcome [] (singleZInstruction q)).trans (singleZOutcome q)

theorem single_z_cost (q : W) :
    multiGateDepth (singleZProgram q)=0 ∧ multiMeasurementRounds (singleZProgram q)=1 ∧
      multiDepth (singleZProgram q)=1 ∧ multiGateCount (singleZProgram q)=0 ∧
        multiTCount (singleZProgram q)=0 := by
  simp [singleZProgram,singleZInstruction,multiGateDepth,multiMeasurementRounds,multiDepth,
    multiGateCount,multiTCount,MultiInstruction.isGate,MultiInstruction.gateCount,MultiInstruction.tCount]

theorem single_z_code_coverage (q : W) (cap : ℕ) :
    ∃ c : MultiCode W Qubit cap 1,c.1.val=0 ∧ ∀ ρ,
      codeReadout c ρ=multiReadout (singleZProgram q) (singleZHistory q) ρ := by
  let c : MultiCode W Qubit cap 1 := ⟨⟨0,by omega⟩,
    ⟨singleZProgram q,(mem_multiBoundedWords _ _).mpr (by rfl)⟩,
    Finset.univ,singleZHistory q⟩
  exact ⟨c,rfl,fun ρ => zero_ancilla_readout _ _ _ ρ⟩

end SixBirdsBH.Decoding
