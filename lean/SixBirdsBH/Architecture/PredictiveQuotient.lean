import SixBirdsBH.Architecture.FutureSource
import SixBirdsBH.Access.OperationalQuotient

noncomputable section
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Access
variable {P E H Q : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

/-- An independently specified family of actual terminal experiment laws:
every existing binary code at grade two and the declared ancilla cap.
The physical remaining evolution is separate from this per-test grade. -/
def TerminalLawEq (cap : ℕ) (S : LegalSchedule order)
    (ρ σ : Density (Basis P × Basis E)) : Prop :=
  CodeLawEq cap 2 (terminalPhysicalRadiation order S ρ) (terminalPhysicalRadiation order S σ)

theorem terminal_laws_iff_retained (cap : ℕ) (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (ρ σ : Density (Basis P × Basis E)) :
    TerminalLawEq cap S ρ σ ↔ retainedPhysical order S ρ t=retainedPhysical order S σ t := by
  rw [TerminalLawEq,depth_two_code_laws_iff_density,terminal_from_retained S ρ t ht,
    terminal_from_retained S σ t ht]
  constructor
  · intro he
    exact advance_physical_injective S t (n-t) he
  · rintro he
    rw [he]

/-- At complete emission the current radiation itself is complete for this
physical future-law class. External reference correlations remain omitted. -/
theorem terminal_laws_iff_terminal_current (cap : ℕ) (S : LegalSchedule order)
    (ρ σ : Density (Basis P × Basis E)) :
    TerminalLawEq cap S ρ σ ↔ (S.atCut ρ n).marginalRight=(S.atCut σ n).marginalRight := by
  rw [TerminalLawEq,depth_two_code_laws_iff_density]
  constructor
  · exact fun he => density_reindex_injective (wireBasisEquiv (terminalRadiation order)) he
  · exact congrArg (Density.reindex (wireBasisEquiv (terminalRadiation order)))

def predictiveSetoid (cap : ℕ) (S : LegalSchedule order) (source : H → Density (Basis P × Basis E)) :
    Setoid H where
  r h k := TerminalLawEq cap S (source h) (source k)
  iseqv := by
    constructor
    · intro h c; rfl
    · intro h k he c; exact (he c).symm
    · intro h k l he hf c; exact (he c).trans (hf c)

/-- The actual future-law quotient is the reached full physical density.
It is not defined by that density equality and does not extract a state
from one copy or finitely many sampled records. -/
def predictiveQuotientEquiv (cap : ℕ) (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (source : H → Density (Basis P × Basis E)) :
    Quotient (predictiveSetoid cap S source) ≃ Set.range (fun h => retainedPhysical order S (source h) t) where
  toFun := Quotient.lift (fun h => ⟨retainedPhysical order S (source h) t,Set.mem_range_self h⟩)
    (fun h k he => Subtype.ext ((terminal_laws_iff_retained cap S t ht _ _).mp he))
  invFun y := Quotient.mk _ (Classical.choose y.property)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      exact (terminal_laws_iff_retained cap S t ht _ _).mpr
        (Classical.choose_spec (Set.mem_range_self (f:=fun k => retainedPhysical order S (source k) t) h))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

def predictiveCurrentReturn (S : LegalSchedule order) (t : ℕ)
    (source : H → Density (Basis P × Basis E))
    (y : Set.range (fun h => retainedPhysical order S (source h) t)) :=
  radiationOfPhysical order t y.val

theorem predictive_retains_current (S : LegalSchedule order) (t : ℕ)
    (source : H → Density (Basis P × Basis E)) (h : H) :
    predictiveCurrentReturn S t source ⟨retainedPhysical order S (source h) t,Set.mem_range_self h⟩=
      (S.atCut (source h) t).marginalRight := retained_current_return order S (source h) t

def predictiveCodeReturn {B : Type*} [Fintype B] [DecidableEq B] {cap d : ℕ}
    (S : LegalSchedule order) (t : ℕ) (source : H → Density (Basis P × Basis E))
    (c : MultiCode P B cap d) (y : Set.range (fun h => retainedPhysical order S (source h) t)) :=
  codeReadout c (advancePhysical S t (n-t) y.val)

/-- Every terminal code readout, at any grade/output alphabet, returns through
the same retained carrier. The grade-two family establishes the converse. -/
theorem predictive_code_return {B : Type*} [Fintype B] [DecidableEq B] {cap d : ℕ}
    (S : LegalSchedule order) (t : ℕ) (ht : t≤n) (source : H → Density (Basis P × Basis E))
    (c : MultiCode P B cap d) (h : H) :
    predictiveCodeReturn S t source c ⟨retainedPhysical order S (source h) t,Set.mem_range_self h⟩=
      codeReadout c (terminalPhysicalRadiation order S (source h)) := by
  unfold predictiveCodeReturn
  rw [terminal_from_retained S (source h) t ht]

/-- Any description retaining all actual terminal laws must retain this
physical density on the reached image. This is a factorization, not an
efficient physical state-reconstruction or diary-decoder claim. -/
theorem predictive_minimal_on_image (cap : ℕ) (S : LegalSchedule order) (t : ℕ) (ht : t≤n)
    (source : H → Density (Basis P × Basis E)) (q : H → Q)
    (hq : ∀ h k,q h=q k → TerminalLawEq cap S (source h) (source k)) :
    ∃ f : Set.range q → Set.range (fun h => retainedPhysical order S (source h) t),∀ h,
      f ⟨q h,Set.mem_range_self h⟩=⟨retainedPhysical order S (source h) t,Set.mem_range_self h⟩ := by
  let f : Set.range q → Set.range (fun h => retainedPhysical order S (source h) t) :=
    fun y => ⟨retainedPhysical order S (source (Classical.choose y.property)) t,
      Set.mem_range_self (Classical.choose y.property)⟩
  refine ⟨f,?_⟩
  intro h
  apply Subtype.ext
  exact (terminal_laws_iff_retained cap S t ht _ _).mp
    (hq _ h (Classical.choose_spec (Set.mem_range_self h)))

end SixBirdsBH.Architecture
