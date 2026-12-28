import SixBirdsBH.Architecture.NativeTomography.Layers

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Decoding.PartialCut.TerminalBit
set_option maxHeartbeats 1800000
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem local_h_effect (a : Fin 4) (b : Qubit) :
    (if a=1 ∨ a=2 then OneGate.h.matrix else 1)ᴴ*zPOVM.effect b*
      (if a=1 ∨ a=2 then OneGate.h.matrix else 1)=(tomographyAxis a).povm.effect b := by
  have hh : OneGate.h.matrixᴴ=OneGate.h.matrix := (OneGate.inverse_matrix OneGate.h).symm
  fin_cases a <;> simp [tomographyAxis,MeasurementAxis.povm,xPOVM,rotatePOVM,hUnitary,hh]

theorem h_full_z_effect (s : W → Fin 4) (b : Basis W) :
    (hMatrix s)ᴴ*(basisState b).matrix*hMatrix s=baseEffect s b := by
  rw [← tensor_basis_projector b,hMatrix,baseEffect,
    ← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul,← FiniteTensor.matrix_mul]
  congr 1
  funext w
  exact local_h_effect (s w) (b w)

theorem layers_full_z_effect (s : W → Fin 4) (b : Basis W) :
    (layerWordMatrix (layers s))ᴴ*(basisState b).matrix*layerWordMatrix (layers s)=
      (tomographyPOVM s).effect b := by
  rw [layers_matrix,Matrix.conjTranspose_mul]
  calc
    _=(frameMatrix s)ᴴ*((hMatrix s)ᴴ*(basisState b).matrix*hMatrix s)*frameMatrix s := by noncomm_ring
    _=_ := by rw [h_full_z_effect,frame_effect]

/-- Full outcome string, not a parity. The literal native program uses only a
G-gate prefix and the single FULL computational-basis terminal round. -/
theorem terminal_word_effect (q : W) (s : W → Fin 4)
    (h : MultiHistory (terminalZProgram q (layers s))) :
    ((multiProgram (terminalZProgram q (layers s))).op h ())ᴴ*
      (multiProgram (terminalZProgram q (layers s))).op h ()=
        (tomographyPOVM s).effect (terminalZOutcome q (layers s) h) := by
  change (programWord MultiInstruction.instrument _ h)ᴴ*programWord MultiInstruction.instrument _ h=_
  unfold terminalZProgram at h ⊢
  rw [layer_final_word,allZ_operator,Matrix.conjTranspose_mul,(basisState _).positive.isHermitian.eq]
  calc
    _=(layerWordMatrix (layers s))ᴴ*((basisState _).matrix*(basisState _).matrix)*layerWordMatrix (layers s) := by noncomm_ring
    _=_ := by rw [(basisState_hasPureKet _).idempotent,layers_full_z_effect]; rfl

theorem terminal_probability (q : W) (s : W → Fin 4)
    (h : MultiHistory (terminalZProgram q (layers s))) (ρ : Density (Basis W)) :
    (multiProgram (terminalZProgram q (layers s))).probability h ρ=
      outcomeProbability (tomographyPOVM s) (terminalZOutcome q (layers s) h) ρ := by
  unfold Instrument.probability Instrument.branch krausMap
  simp only [Fintype.sum_unique]
  rw [Matrix.trace_mul_cycle,terminal_word_effect]
  rfl

end SixBirdsBH.Architecture.NativeTomography
#print axioms SixBirdsBH.Architecture.NativeTomography.local_h_effect
#print axioms SixBirdsBH.Architecture.NativeTomography.h_full_z_effect
#print axioms SixBirdsBH.Architecture.NativeTomography.layers_full_z_effect
#print axioms SixBirdsBH.Architecture.NativeTomography.terminal_word_effect
#print axioms SixBirdsBH.Architecture.NativeTomography.terminal_probability
