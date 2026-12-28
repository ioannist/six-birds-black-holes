import SixBirdsBH.Access.TomographyPrograms
import SixBirdsBH.Decoding.AncillasOutputs

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Equality of the full probability law of every admitted program at this
instruction grade. This is experimental equivalence, not a one-shot record. -/
def ProgramLawEq (d : ℕ) (ρ σ : Density (Basis W)) : Prop :=
  ∀ w : List (MultiInstruction W),multiDepth w≤d →
    ∀ h : MultiHistory w,(multiProgram w).probability h ρ=(multiProgram w).probability h σ

theorem empty_wire_density_unique [IsEmpty W] (ρ σ : Density (Basis W)) : ρ=σ := by
  apply density_ext
  ext a b
  let z : Basis W := (inferInstance : Unique (Basis W)).default
  have he : a=z := Subsingleton.elim _ _
  have hf : b=z := Subsingleton.elim _ _
  rw [he,hf]
  have hρ : ρ.matrix z z=1 := by
    simpa only [Matrix.trace,Matrix.diag,Fintype.sum_unique] using ρ.trace_one
  have hσ : σ.matrix z z=1 := by
    simpa only [Matrix.trace,Matrix.diag,Fintype.sum_unique] using σ.trace_one
  rw [hρ,hσ]

theorem depth_two_law_eq_iff_density (ρ σ : Density (Basis W)) : ProgramLawEq 2 ρ σ ↔ ρ=σ := by
  constructor
  · intro h
    by_cases hw : Nonempty W
    · let q : W := Classical.choice hw
      apply density_eq_of_tomography_probabilities
      intro s b
      have hp := h (tomographyProgram q s) (tomography_depth q s) ((tomographyOutcome q s).symm b)
      simpa only [tomography_probability,Equiv.apply_symm_apply] using hp
    · letI : IsEmpty W := not_nonempty_iff.mp hw
      exact empty_wire_density_unique ρ σ
  · rintro rfl w hw h
    rfl

theorem all_program_laws_iff_density (ρ σ : Density (Basis W)) :
    (∀ w : List (MultiInstruction W),∀ h : MultiHistory w,
      (multiProgram w).probability h ρ=(multiProgram w).probability h σ) ↔ ρ=σ := by
  constructor
  · intro h
    exact (depth_two_law_eq_iff_density ρ σ).mp (fun w _ => h w)
  · rintro rfl w h
    rfl

/-- Once the actual law quotient is identified, every free classical map of
any program history descends, including arbitrarily deep continuations on W. -/
theorem all_classical_readouts_descend {B : Type*} [Fintype B] [DecidableEq B]
    (ρ σ : Density (Basis W)) (h : ProgramLawEq 2 ρ σ)
    (w : List (MultiInstruction W)) (decode : MultiHistory w → B) :
    multiReadout w decode ρ=multiReadout w decode σ := by
  rw [(depth_two_law_eq_iff_density ρ σ).mp h]

/-- The actual bounded ancilla/output/free-history code class, with a binary
classical output. Indicator maps suffice to recover each outcome probability. -/
def CodeLawEq (cap d : ℕ) (ρ σ : Density (Basis W)) : Prop :=
  ∀ c : MultiCode W Bool cap d,codeReadout c ρ=codeReadout c σ

theorem code_laws_imply_program_laws (cap d : ℕ) (ρ σ : Density (Basis W))
    (h : CodeLawEq cap d ρ σ) : ProgramLawEq d ρ σ := by
  classical
  intro w hw b
  let decode : MultiHistory w → Bool := fun k => decide (k=b)
  let c : MultiCode W Bool cap d :=
    ⟨⟨0,by omega⟩,⟨w,(@mem_multiBoundedWords (AncillaWires W 0) (ancillaWireFintype 0) (ancillaWireDecidable 0) w d).mpr hw⟩,∅,decode⟩
  have he := congrArg (fun μ : FiniteLaw Bool => μ.mass true) (h c)
  change (realizedReadout 0 w ∅ decode ρ).mass true=(realizedReadout 0 w ∅ decode σ).mass true at he
  rw [zero_ancilla_readout,zero_ancilla_readout] at he
  simpa [multiReadout,programReadout,FiniteLaw.push,decode,Instrument.outcomeLaw] using he

theorem depth_two_code_laws_iff_density (cap : ℕ) (ρ σ : Density (Basis W)) :
    CodeLawEq cap 2 ρ σ ↔ ρ=σ := by
  constructor
  · intro h
    exact (depth_two_law_eq_iff_density ρ σ).mp (code_laws_imply_program_laws cap 2 ρ σ h)
  · rintro rfl c
    rfl

variable {H : Type*}

def currentLawSetoid (source : H → Density (Basis W)) : Setoid H where
  r h k := ProgramLawEq 2 (source h) (source k)
  iseqv := by
    constructor
    · intro h; exact (depth_two_law_eq_iff_density _ _).mpr rfl
    · intro h k he; exact (depth_two_law_eq_iff_density _ _).mpr ((depth_two_law_eq_iff_density _ _).mp he).symm
    · intro h k l he hf
      exact (depth_two_law_eq_iff_density _ _).mpr
        (((depth_two_law_eq_iff_density _ _).mp he).trans ((depth_two_law_eq_iff_density _ _).mp hf))

/-- The quotient by all actual grade-two experiment laws is the reached image
of the selected density. This does not reconstruct a density from one sample. -/
def currentLawQuotientEquiv (source : H → Density (Basis W)) :
    Quotient (currentLawSetoid source) ≃ Set.range source where
  toFun := Quotient.lift (fun h => ⟨source h,Set.mem_range_self h⟩)
    (fun h k he => Subtype.ext ((depth_two_law_eq_iff_density _ _).mp he))
  invFun y := Quotient.mk _ (Classical.choose y.property)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      exact (depth_two_law_eq_iff_density _ _).mpr (Classical.choose_spec (Set.mem_range_self h))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

end SixBirdsBH.Access
