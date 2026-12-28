import SixBirdsBH.Decoding.RuntimeRecord.ZEntry

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Decoding.RuntimeRecord
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Decoding.Status.Readout
open SixBirdsBH.Decoding.LiteralNative SixBirdsBH.Decoding.LiteralChart

variable {W R B : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
  [Nonempty R] [Fintype B] [DecidableEq B]

/-- Actual preparation/program/output composition on arbitrary COMPLEX blocks. -/
theorem realized_branch_trace (a : ℕ) (w : List (MultiInstruction (AncillaWires W a)))
    (out : Finset (AncillaWires W a)) (h : MultiHistory w)
    (P : CMatrix (Basis W) _) :
    Matrix.trace ((realizedProgram a w out).branch (((),h),()) P)=
    Matrix.trace ((multiProgram w).branch h (krausMap (ancillaPrepare (W:=W) a).op P)) := by
  rw [realizedProgram,Instrument.comp_branch,Instrument.comp_branch]
  change Matrix.trace (krausMap (outputFamily out).op
    ((multiProgram w).branch h (krausMap (ancillaPrepare (W:=W) a).op P)))=_
  exact trace_krausMap _ (outputFamily out).complete _

/-- The full reference record, including every offdiagonal R block. -/
theorem realized_reference_entry (a : ℕ) (w : List (MultiInstruction (AncillaWires W a)))
    (out : Finset (AncillaWires W a)) (decode : MultiHistory w→B)
    (ρ : Density (R×Basis W)) (r s : R) (b c : B) :
    (((readoutFamily (realizedProgram a w out) (fun h=>decode h.1.2)).withReference R).apply ρ).matrix
      (r,b) (s,c)=
      if b=c then ∑h : MultiHistory w,if decode h=b then
        Matrix.trace ((multiProgram w).branch h
          (referenceBlock (((ancillaPrepare (W:=W) a).withReference R).apply ρ) r s)) else 0 else 0 := by
  rw [readout_reference_entry]
  have ht (i j : Unit) (h : MultiHistory w) (P : CMatrix (Basis W) _) :
      Matrix.trace ((realizedProgram a w out).branch ((i,h),j) P)=
        Matrix.trace ((multiProgram w).branch h (krausMap (ancillaPrepare (W:=W) a).op P)) := by
    cases i;cases j;exact realized_branch_trace a w out h P
  simp only [Fintype.sum_prod_type,Fintype.sum_unique,ht]
  rw [(ancillaPrepare (W:=W) a).referenceBlock_apply]

/-- Chronological native gate-prefix followed by the ACTUAL full-Z projector. -/
theorem terminal_branch_trace (q : W) (layers : List (GateLayer W))
    (h : MultiHistory (terminalZProgram q layers)) (P : CMatrix (Basis W) _) :
    Matrix.trace ((multiProgram (terminalZProgram q layers)).branch h P)=
      (layerWordMatrix layers*P*(layerWordMatrix layers)ᴴ)
        (terminalZOutcome q layers h) (terminalZOutcome q layers h) := by
  simp only [Instrument.branch,krausMap,multiProgram,program,Fintype.sum_unique]
  change Matrix.trace ((programWord MultiInstruction.instrument _ h)*P*
    (programWord MultiInstruction.instrument _ h)ᴴ)=_
  let b : Basis W := terminalZOutcome q layers h
  unfold terminalZProgram at h ⊢
  rw [layer_final_word,allZ_operator,Matrix.conjTranspose_mul]
  change Matrix.trace (((basisState b).matrix*layerWordMatrix layers)*P*
    ((layerWordMatrix layers)ᴴ*(basisState b).matrixᴴ))=
      (layerWordMatrix layers*P*(layerWordMatrix layers)ᴴ) b b
  rw [(basisState b).positive.isHermitian.eq]
  calc
    _=Matrix.trace ((basisState b).matrix*
      (layerWordMatrix layers*P*(layerWordMatrix layers)ᴴ)*(basisState b).matrix) := by
        congr 1
        noncomm_ring
    _=_ := basis_sandwich_trace _ _

#print axioms realized_branch_trace
#print axioms realized_reference_entry
#print axioms terminal_branch_trace
end SixBirdsBH.Decoding.RuntimeRecord
