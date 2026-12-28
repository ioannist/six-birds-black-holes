import SixBirdsBH.Access.Island.Controls

/-! Actual finite logical-diary island code and its native co-growth square.
Terminal radiation is explicit. Intermediate Page/geometric recognition and
Petz identification remain separate consuming obligations. -/
noncomputable section
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

local instance assembledHistoryFintype (S : LegalSchedule order) :
    Fintype (Decoding.MultiHistory (Decoding.terminalQuantumCode S).1.2.1.val) :=
  SixBirdsBH.Instruments.programHistoryFintype _

theorem actual_finite_island_growth_return (S : LegalSchedule order) :
    (∀ (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
      (f : F → Bool) (P : CMatrix (Basis D) _),
      krausMap (conditionedAccessChannel S c J f).op P=
        krausMap (IslandGrowth.radiationEvolution S c J).op
          (krausMap (diaryPreparationChannel (D:=D) (Z:=Z) f).op P)) ∧
    (∀ (c : EvaporationClock n) (f : F → Bool),IsEncoding (IslandGrowth.codeIsometry S c f)) ∧
    (∀ (f : F → Bool) (P : CMatrix (Basis D) _),
      krausMap (IslandGrowth.compiledTerminalDecoder S).op
        (krausMap (conditionedAccessChannel S (terminalClock n) ∅ f).op P)=P) :=
  ⟨IslandGrowth.actual_square_all_matrices S,IslandGrowth.codeIsometry_isEncoding S,
    IslandGrowth.compiled_terminal_all_matrices S⟩

end SixBirdsBH.Access
