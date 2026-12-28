import SixBirdsBH.Decoding.QuantumCode

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
universe u
variable {W : Type u} [Fintype W] [DecidableEq W]

/-- Gate-only histories carry exactly one value, independently of the input. -/
def gateHistoryUnique : (w : List (PlacedGate W)) → Unique (MultiHistory (gateInstructions w))
  | [] => inferInstanceAs (Unique PUnit.{u+1})
  | _::w => by
    change Unique (PUnit.{u+1} × MultiHistory (gateInstructions w))
    exact { default := (PUnit.unit,(gateHistoryUnique w).default)
            uniq := fun p => by
              rcases p with ⟨r,h⟩
              cases r
              rw [(gateHistoryUnique w).uniq h] }

theorem gate_program_word (w : List (PlacedGate W)) (h : MultiHistory (gateInstructions w)) :
    programWord MultiInstruction.instrument (gateInstructions w) h=placedWordMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    change programWord MultiInstruction.instrument (gateInstructions w) h.2*
      gateLayerMatrix (singletonLayer g)=_
    rw [ih]
    simp [gateLayerMatrix,singletonLayer_word,placedWordMatrix]

theorem gate_program_reference {R : Type*} [Fintype R] [DecidableEq R]
    (w : List (PlacedGate W)) (ρ : Density (R × Basis W)) :
    ((multiProgram (gateInstructions w)).forget.withReference R).apply ρ=
      ((isometryFamily (placedWordMatrix w) (placedWord_isometry w)).withReference R).apply ρ := by
  letI := gateHistoryUnique w
  apply density_ext
  simp only [KrausFamily.apply,krausMap,KrausFamily.withReference,Instrument.forget,
    multiProgram,program,gate_program_word,isometryFamily,Fintype.sum_prod_type,Fintype.sum_unique]

/-- Restores the whole original joint density, including every external
reference/environment correlation. No reference or environment gate is allowed. -/
theorem gate_inverse_full_reference {R : Type*} [Fintype R] [DecidableEq R]
    (w : List (PlacedGate W)) (ρ : Density (R × Basis W)) :
    ((multiProgram (gateInstructions (placedInverseWord w))).forget.withReference R).apply
      (((isometryFamily (placedWordMatrix w) (placedWord_isometry w)).withReference R).apply ρ)=ρ := by
  rw [gate_program_reference,isometryFamily_reference,isometryFamily_reference]
  apply density_ext
  simp only [Density.encode,placedInverseWord_matrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose]
  have hh : ((1 : CMatrix R R) ⊗ₖ (placedWordMatrix w)ᴴ)*
      ((1 : CMatrix R R) ⊗ₖ placedWordMatrix w)=1 := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,placedWord_isometry w,Matrix.one_kronecker_one]
  calc
    _=(((1 : CMatrix R R) ⊗ₖ (placedWordMatrix w)ᴴ)*
        ((1 : CMatrix R R) ⊗ₖ placedWordMatrix w))*ρ.matrix*
      (((1 : CMatrix R R) ⊗ₖ (placedWordMatrix w)ᴴ)*
        ((1 : CMatrix R R) ⊗ₖ placedWordMatrix w)) := by noncomm_ring
    _=_ := by rw [hh,Matrix.one_mul,Matrix.mul_one]


end SixBirdsBH.Decoding
