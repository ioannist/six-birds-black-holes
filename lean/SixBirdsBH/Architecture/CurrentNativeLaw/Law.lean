import SixBirdsBH.Access.OperationalQuotient
import SixBirdsBH.Architecture.NativeTomography.Return

/-! SOURCE-ONLY UNCHECKED construction. No compiler allocation is held.
The admitted experiments below are actual terminal-G/full-Z/free Bool handler
programs. Density equality is a derived conclusion, never their definition. -/

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture.CurrentNativeLaw
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Architecture.NativeTomography
attribute [local instance] Classical.propDecidable
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Equality of ALL actual bounded original terminal experiments. The free
handler may inspect every raw measured bit; no locality bound is inferred. -/
def TerminalLawEq (D : ℕ) (ρ σ : Density (Basis W)) : Prop :=
  ∀ q : W,∀ G : List (GateLayer W),G.length≤D → ∀ f : Basis W → Bool,
    terminalZReadout q G f ρ=terminalZReadout q G f σ

/-- The actual FULL-Z terminal history followed by a free indicator handler
acquires each tomography outcome LAW. It does not acquire a probability in one
shot or synthesize a setting coin. q witnesses a genuinely nonempty register. -/
theorem terminal_indicator_tomography (q : W) (s : W → Fin 4)
    (ρ : Density (Basis W)) (b : Basis W) :
    (terminalZReadout q (layers s) (fun c => decide (c=b)) ρ).mass true=
      outcomeProbability (tomographyPOVM s) b ρ := by
  let e : MultiHistory (terminalZProgram q (layers s)) ≃ Basis W := terminalZOutcome q (layers s)
  change (∑ h : MultiHistory (terminalZProgram q (layers s)),
    if decide (e h=b)=true then (multiProgram (terminalZProgram q (layers s))).probability h ρ else 0)=_
  simp only [decide_eq_true_eq]
  simp_rw [terminal_probability]
  calc
    _=∑ c : Basis W,if c=b then outcomeProbability (tomographyPOVM s) c ρ else 0 := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _=_ := by simp

/-- The implementation bill belongs to the actual gate prefix plus one full-Z
round, not a canonical square-root instrument or arbitrary random setup. -/
theorem tomography_terminal_bill (q : W) (s : W → Fin 4) :
    (layers s).length≤2 ∧ multiGateDepth (terminalZProgram q (layers s))≤2 ∧
      multiMeasurementRounds (terminalZProgram q (layers s))=1 ∧
      multiDepth (terminalZProgram q (layers s))≤3 ∧
      multiGateCount (terminalZProgram q (layers s))≤2*Fintype.card W ∧
      multiTCount (terminalZProgram q (layers s))=0 :=
  ⟨layers_length s,nonempty_terminal_bill q s⟩

/-- Exact completeness of the restricted original terminal-G/full-Z/free-handler
LAW class. The reverse bridge uses independently proved tomography completeness
after the literal native implementation above. Empty W has a unique density. -/
theorem two_layer_terminal_laws_iff_density (ρ σ : Density (Basis W)) :
    TerminalLawEq 2 ρ σ ↔ ρ=σ := by
  constructor
  · intro h
    by_cases hw : Nonempty W
    · let q : W := Classical.choice hw
      apply density_eq_of_tomography_probabilities
      intro s b
      have he:=congrArg (fun μ : FiniteLaw Bool => μ.mass true)
        (h q (layers s) (layers_length s) (fun c => decide (c=b)))
      simpa only [terminal_indicator_tomography] using he
    · letI : IsEmpty W := not_nonempty_iff.mp hw
      exact empty_wire_density_unique ρ σ
  · rintro rfl q G hG f
    rfl

theorem all_terminal_laws_iff_two_layers (ρ σ : Density (Basis W)) :
    (∀ q : W,∀ G : List (GateLayer W),∀ f : Basis W → Bool,
      terminalZReadout q G f ρ=terminalZReadout q G f σ) ↔ TerminalLawEq 2 ρ σ := by
  constructor
  · intro h q G _ f
    exact h q G f
  · intro h
    obtain rfl:=(two_layer_terminal_laws_iff_density ρ σ).mp h
    intro q G f
    rfl

/-- ALL actual program-history laws descend, including words outside the
terminal-only family. This is scalar LAW equality on the same current density. -/
theorem all_program_laws_iff_two_layers (ρ σ : Density (Basis W)) :
    (∀ w : List (MultiInstruction W),∀ h : MultiHistory w,
      (multiProgram w).probability h ρ=(multiProgram w).probability h σ) ↔ TerminalLawEq 2 ρ σ := by
  rw [all_program_laws_iff_density,two_layer_terminal_laws_iff_density]

theorem all_readouts_return {B : Type*} [Fintype B] [DecidableEq B]
    (ρ σ : Density (Basis W)) (h : TerminalLawEq 2 ρ σ)
    (w : List (MultiInstruction W)) (f : MultiHistory w → B) :
    multiReadout w f ρ=multiReadout w f σ := by
  rw [(two_layer_terminal_laws_iff_density ρ σ).mp h]

/-- This quantified class includes its ACTUAL fresh ancilla preparation,
arbitrary depth/cap, actual selected quantum outputs and free history handlers.
Only classical output laws are compared; no unknown reference is discarded and
then silently claimed recovered. -/
theorem all_code_readouts_return {B : Type*} [Fintype B] [DecidableEq B]
    (ρ σ : Density (Basis W)) (h : TerminalLawEq 2 ρ σ) (cap d : ℕ)
    (c : MultiCode W B cap d) : codeReadout c ρ=codeReadout c σ := by
  rw [(two_layer_terminal_laws_iff_density ρ σ).mp h]

theorem all_code_laws_iff_two_layers (ρ σ : Density (Basis W)) :
    (∀ cap d : ℕ,∀ c : MultiCode W Bool cap d,codeReadout c ρ=codeReadout c σ) ↔
      TerminalLawEq 2 ρ σ := by
  constructor
  · intro h
    apply (two_layer_terminal_laws_iff_density ρ σ).mpr
    exact (depth_two_code_laws_iff_density 0 ρ σ).mp (h 0 2)
  · intro h cap d c
    exact all_code_readouts_return ρ σ h cap d c

variable {H : Type*}
def currentTerminalSetoid (source : H → Density (Basis W)) : Setoid H where
  r h j:=TerminalLawEq 2 (source h) (source j)
  iseqv:=by
    constructor
    · intro h;exact (two_layer_terminal_laws_iff_density _ _).mpr rfl
    · intro h j he
      exact (two_layer_terminal_laws_iff_density _ _).mpr
        ((two_layer_terminal_laws_iff_density _ _).mp he).symm
    · intro h j k he hf
      exact (two_layer_terminal_laws_iff_density _ _).mpr
        (((two_layer_terminal_laws_iff_density _ _).mp he).trans
          ((two_layer_terminal_laws_iff_density _ _).mp hf))

/-- The reached current density image is the quotient of the ACTUAL admitted
law class, AFTER the native tomography bridge. For finite H it is a finite
reached carrier; arbitrary density/source families are not falsely finite. -/
def currentTerminalQuotientEquiv (source : H → Density (Basis W)) :
    Quotient (currentTerminalSetoid source) ≃ Set.range source where
  toFun:=Quotient.lift (fun h=>⟨source h,Set.mem_range_self h⟩)
    (fun h j he=>Subtype.ext ((two_layer_terminal_laws_iff_density _ _).mp he))
  invFun y:=Quotient.mk _ (Classical.choose y.property)
  left_inv q:=by
    induction q using Quotient.inductionOn with
    | _ h=>
      apply Quotient.sound
      exact (two_layer_terminal_laws_iff_density _ _).mpr
        (Classical.choose_spec (Set.mem_range_self h))
  right_inv y:=Subtype.ext (Classical.choose_spec y.property)

#print axioms terminal_indicator_tomography
#print axioms tomography_terminal_bill
#print axioms two_layer_terminal_laws_iff_density
#print axioms all_terminal_laws_iff_two_layers
#print axioms all_program_laws_iff_two_layers
#print axioms all_readouts_return
#print axioms all_code_readouts_return
#print axioms all_code_laws_iff_two_layers
#print axioms currentTerminalQuotientEquiv
end SixBirdsBH.Architecture.CurrentNativeLaw
