import SixBirdsBH.Architecture.CurrentNativeLaw.Law
import SixBirdsBH.Architecture.ExteriorRecordSplit.Return

/-! SOURCE-ONLY UNCHECKED. The checked actual original-source P282 split is a
strictness fixture for the new native-current class, not a refutation of P9. -/
noncomputable section
namespace SixBirdsBH.Architecture.CurrentNativeLaw
open SixBirdsBH.Architecture.ExteriorRecordSplit
open SixBirdsBH.Architecture

theorem original_phase_terminal_laws_differ :
    ¬TerminalLawEq 2 (terminalSource false) (terminalSource true) := by
  intro h
  apply original_record_laws_ne
  exact h radiationA gatePrefix (by rw [prefix_literal];simp) parity

theorem complete_lower_view_strict (N : ℕ) :
    lowerView N false=lowerView N true ∧
      ¬TerminalLawEq 2 (terminalSource false) (terminalSource true) :=
  ⟨whole_lower_view_equal N,original_phase_terminal_laws_differ⟩

#print axioms original_phase_terminal_laws_differ
#print axioms complete_lower_view_strict
end SixBirdsBH.Architecture.CurrentNativeLaw
