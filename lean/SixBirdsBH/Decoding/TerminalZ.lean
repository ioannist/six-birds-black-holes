import SixBirdsBH.Decoding.TerminalDecoder

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {W : Type*} [Fintype W] [DecidableEq W]

def layerInstructions (w : List (GateLayer W)) : List (MultiInstruction W) := w.map .gates

def layerWordMatrix : List (GateLayer W) → CMatrix (Basis W) (Basis W)
  | [] => 1
  | g::w => layerWordMatrix w*gateLayerMatrix g

theorem layer_word_isometry (w : List (GateLayer W)) : IsEncoding (layerWordMatrix w) := by
  induction w with
  | nil => simp [layerWordMatrix,IsEncoding]
  | cons g w ih =>
    change (layerWordMatrix w*gateLayerMatrix g)ᴴ*(layerWordMatrix w*gateLayerMatrix g)=1
    rw [Matrix.conjTranspose_mul]
    calc
      _=(gateLayerMatrix g)ᴴ*((layerWordMatrix w)ᴴ*layerWordMatrix w)*gateLayerMatrix g := by noncomm_ring
      _=1 := by rw [ih,Matrix.mul_one]; exact gateLayer_isometry g

def layerFinalOutcome (w : List (GateLayer W)) (a : MultiInstruction W) :
    MultiHistory (layerInstructions w++[a]) ≃ a.Outcome := by
  induction w with
  | nil => exact
      { toFun := Prod.fst,invFun := fun r => (r,PUnit.unit)
        left_inv := fun r => by cases r.2; rfl
        right_inv := fun _ => rfl }
  | cons g w ih => exact
      { toFun := fun h => ih h.2
        invFun := fun r => (PUnit.unit,ih.symm r)
        left_inv := fun h => by rcases h with ⟨r,h⟩; cases r; simp
        right_inv := fun r => by simp }

theorem layer_final_word (w : List (GateLayer W)) (a : MultiInstruction W)
    (h : MultiHistory (layerInstructions w++[a])) :
    programWord MultiInstruction.instrument (layerInstructions w++[a]) h=
      a.instrument.op (layerFinalOutcome w a h) ()*layerWordMatrix w := by
  induction w with
  | nil => simp [layerInstructions,programWord,layerFinalOutcome,layerWordMatrix]
  | cons g w ih =>
    change programWord MultiInstruction.instrument (layerInstructions w++[a]) h.2*gateLayerMatrix g=_
    rw [ih]
    exact Matrix.mul_assoc _ _ _

/-- C.5's gate-only prefix followed by one computational-basis readout. The
chosen q witnesses a nonempty register; all wire outcomes are retained. -/
def terminalZProgram (q : W) (w : List (GateLayer W)) := layerInstructions w++[allZInstruction q]
def terminalZOutcome (q : W) (w : List (GateLayer W)) := layerFinalOutcome w (allZInstruction q)

theorem terminal_z_cost (q : W) (w : List (GateLayer W)) :
    multiGateDepth (terminalZProgram q w)=w.length ∧
      multiMeasurementRounds (terminalZProgram q w)=1 ∧
        multiDepth (terminalZProgram q w)=w.length+1 := by
  induction w with
  | nil => simp [terminalZProgram,layerInstructions,allZInstruction,multiGateDepth,
      multiMeasurementRounds,multiDepth,MultiInstruction.isGate]
  | cons g w ih =>
    simpa [terminalZProgram,layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth,
      MultiInstruction.isGate] using ih

theorem terminal_z_probability (q : W) (w : List (GateLayer W))
    (h : MultiHistory (terminalZProgram q w)) (ρ : Density (Basis W)) :
    (multiProgram (terminalZProgram q w)).probability h ρ=
      ((ρ.encode (layerWordMatrix w) (layer_word_isometry w)).matrix
        (terminalZOutcome q w h) (terminalZOutcome q w h)).re := by
  unfold Instrument.probability
  simp only [multiProgram,Instrument.branch,krausMap,program,Fintype.sum_unique]
  change (Matrix.trace ((programWord MultiInstruction.instrument _ h)*ρ.matrix*
    (programWord MultiInstruction.instrument _ h)ᴴ)).re=_
  unfold terminalZProgram at h ⊢
  rw [layer_final_word,allZ_operator]
  let b : Basis W := terminalZOutcome q w h
  have he : ((basisState b).matrix*layerWordMatrix w)*ρ.matrix*
      ((basisState b).matrix*layerWordMatrix w)ᴴ=
        (basisState b).matrix*(ρ.encode (layerWordMatrix w) (layer_word_isometry w)).matrix*(basisState b).matrix := by
    simp only [Density.encode,Matrix.conjTranspose_mul,(basisState b).positive.isHermitian.eq]
    noncomm_ring
  change (Matrix.trace (((basisState b).matrix*layerWordMatrix w)*ρ.matrix*
    ((basisState b).matrix*layerWordMatrix w)ᴴ)).re=
      ((ρ.encode (layerWordMatrix w) (layer_word_isometry w)).matrix b b).re
  rw [he]
  simp [Matrix.trace,Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec]

def terminalZReadout {B : Type*} [Fintype B] [DecidableEq B] (q : W) (w : List (GateLayer W))
    (decode : Basis W → B) (ρ : Density (Basis W)) : FiniteLaw B :=
  multiReadout (terminalZProgram q w) (decode ∘ terminalZOutcome q w) ρ

/-- Every free classical function of the entire terminal bit string is in
the same language. The gate-depth D bill compiles to D+1 total instructions. -/
theorem terminal_z_code_coverage {B : Type*} [Fintype B] [DecidableEq B]
    (q : W) (w : List (GateLayer W)) (D cap : ℕ) (hw : w.length≤D) (decode : Basis W → B) :
    ∃ c : MultiCode W B cap (D+1),∀ ρ,
      codeReadout c ρ=terminalZReadout q w decode ρ := by
  let c : MultiCode W B cap (D+1) := ⟨⟨0,by omega⟩,
    ⟨terminalZProgram q w,(mem_multiBoundedWords _ _).mpr (by rw [(terminal_z_cost q w).2.2]; omega)⟩,
    ∅,decode ∘ terminalZOutcome q w⟩
  exact ⟨c,fun ρ => zero_ancilla_readout _ _ _ ρ⟩

theorem terminal_z_ancilla_coverage {B : Type*} [Fintype B] [DecidableEq B]
    (a cap D : ℕ) (ha : a≤cap) (q : AncillaWires W a)
    (w : List (GateLayer (AncillaWires W a))) (hw : w.length≤D)
    (decode : Basis (AncillaWires W a) → B) :
    ∃ c : MultiCode W B cap (D+1),c.1.val=a ∧ ∀ ρ,
      codeReadout c ρ=terminalZReadout q w decode ((ancillaPrepare a).apply ρ) := by
  let c : MultiCode W B cap (D+1) := ⟨⟨a,by omega⟩,
    ⟨terminalZProgram q w,(mem_multiBoundedWords _ _).mpr (by rw [(terminal_z_cost q w).2.2]; omega)⟩,
    ∅,decode ∘ terminalZOutcome q w⟩
  exact ⟨c,rfl,fun ρ => realized_readout_return _ _ _ _ ρ⟩

end SixBirdsBH.Decoding
