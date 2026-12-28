import SixBirdsBH.Architecture.CurrentNativeLaw.Law

/-! SOURCE-ONLY UNCHECKED. Same fixed known legal schedule, actual original
cut, arbitrary correlated initial state and every Nat clock, including 0 and
terminal/after-terminal cuts. The measured input is Radiation only. -/
noncomputable section
namespace SixBirdsBH.Architecture.CurrentNativeLaw
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
variable {P E H : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

def originalCurrent (S : LegalSchedule order) (t : ℕ)
    (ρ₀ : Density (Basis P × Basis E)) := (S.atCut ρ₀ t).marginalRight

def OriginalTerminalLawEq (S : LegalSchedule order) (t : ℕ)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) : Prop :=
  TerminalLawEq 2 (originalCurrent S t ρ₀) (originalCurrent S t σ₀)

theorem original_terminal_laws_iff_current_density (S : LegalSchedule order) (t : ℕ)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) :
    OriginalTerminalLawEq S t ρ₀ σ₀ ↔ (S.atCut ρ₀ t).marginalRight=(S.atCut σ₀ t).marginalRight :=
  two_layer_terminal_laws_iff_density _ _

/-- All actual scalar bounded-code laws follow at this current cut, whatever
the code's depth/cap/ancilla/selected-output/free-handler choices. Ref/Hole/E
correlations and future emissions are not claimed determined by current rho_R. -/
theorem original_all_code_readouts_return {B : Type*} [Fintype B] [DecidableEq B]
    (S : LegalSchedule order) (t : ℕ) (ρ₀ σ₀ : Density (Basis P × Basis E))
    (h : OriginalTerminalLawEq S t ρ₀ σ₀) (cap d : ℕ)
    (c : MultiCode (Radiation order t) B cap d) :
    codeReadout c (S.atCut ρ₀ t).marginalRight=codeReadout c (S.atCut σ₀ t).marginalRight :=
  all_code_readouts_return _ _ h cap d c

theorem original_zero_clock_laws (S : LegalSchedule order)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) : OriginalTerminalLawEq S 0 ρ₀ σ₀ := by
  apply (original_terminal_laws_iff_current_density S 0 ρ₀ σ₀).mpr
  letI : IsEmpty (Radiation order 0) := ⟨fun q=>by have h:=q.property;omega⟩
  exact empty_wire_density_unique _ _

def originalCurrentQuotientEquiv (S : LegalSchedule order) (t : ℕ)
    (initial : H → Density (Basis P × Basis E)) :
    Quotient (currentTerminalSetoid (fun h=>originalCurrent S t (initial h))) ≃
      Set.range (fun h=>originalCurrent S t (initial h)) :=
  currentTerminalQuotientEquiv _

#print axioms original_terminal_laws_iff_current_density
#print axioms original_all_code_readouts_return
#print axioms original_zero_clock_laws
#print axioms originalCurrentQuotientEquiv
end SixBirdsBH.Architecture.CurrentNativeLaw
