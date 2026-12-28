import SixBirdsBH.Decoding.PartialCut.TerminalBit.Native

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.PartialCut.TerminalBit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The original terminal-Z language: a fixed gate-only prefix and one full
computational-basis readout, or the genuine scalar/empty instruction branch. -/
def sourceBitCode (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    MultiCode (Selected (accessSet (order:=order) c J)) Bool 0 3 :=
  terminalCode (classicalRadiationZ S c J hs d)

theorem sourceBitCode_readout (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D)
    (diary : D → Bool) (formation : F → Bool) :
    codeReadout (sourceBitCode S c J hs d) (classicalAccessDensity S c J diary formation)=
      FiniteLaw.point (diary d) := by
  apply terminalCode_point _ (classicalRadiationZ_hermitian S c J hs d)
  exact classicalRadiationZ_source_eigen S c J hs d diary formation

theorem sourceBitCode_bill (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalSuccess S c J) (d : D) :
    (sourceBitCode S c J hs d).1.val=0 ∧
    TerminalOnly (sourceBitCode S c J hs d).2.1.val ∧
    multiGateDepth (sourceBitCode S c J hs d).2.1.val≤2 ∧
    multiMeasurementRounds (sourceBitCode S c J hs d).2.1.val≤1 ∧
    multiDepth (sourceBitCode S c J hs d).2.1.val≤3 ∧
    multiGateCount (sourceBitCode S c J hs d).2.1.val≤
      2*Fintype.card (Selected (accessSet (order:=order) c J)) ∧
    multiTCount (sourceBitCode S c J hs d).2.1.val=0 := by
  exact ⟨rfl,terminalWord_only _,terminalWord_bill _⟩

/-- One same original-language code works for every diary and every unknown
formation input. The premise is the actual full original catalogue criterion. -/
theorem original_operational_terminal_single_bit (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (hs : OperationalClassicalRecovery
      (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst)
    (d : D) :
    ∃ code : MultiCode (Selected (accessSet (order:=order) c J)) Bool 0 3,
      (∀ diary formation,codeReadout code (classicalAccessDensity S c J diary formation)=
        FiniteLaw.point (diary d)) ∧
      code.1.val=0 ∧ TerminalOnly code.2.1.val ∧
      multiGateDepth code.2.1.val≤2 ∧ multiMeasurementRounds code.2.1.val≤1 ∧
      multiDepth code.2.1.val≤3 ∧
      multiGateCount code.2.1.val≤2*Fintype.card (Selected (accessSet (order:=order) c J)) ∧
      multiTCount code.2.1.val=0 := by
  let hc : ClassicalSuccess S c J := (classical_descriptive_iff_operational S c J).mpr hs
  exact ⟨sourceBitCode S c J hc d,
    fun diary formation => sourceBitCode_readout S c J hc d diary formation,
    sourceBitCode_bill S c J hc d⟩

end SixBirdsBH.Decoding.PartialCut.TerminalBit
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.sourceBitCode_readout
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.sourceBitCode_bill
#print axioms SixBirdsBH.Decoding.PartialCut.TerminalBit.original_operational_terminal_single_bit
