import SixBirdsBH.Decoding.QuantumCode
import SixBirdsBH.Decoding.TerminalZ

/-! Original coherent G-circuits form a gate-only SUBCLASS of QuantumCode.
Fresh-zero ancillas, selected output wires and their wire chart are unchanged.
There is no measurement or classical readout stage in this subclass. General
native QuantumCode may still contain measurements. No optimality is asserted. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.CoherentCircuit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding

variable {W D : Type*} [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D]

/-- Membership depends only on the actual instruction word, not success. -/
def GateOnly {cap depth : ℕ} (c : QuantumCode W D cap depth) : Prop :=
  ∃ w : List (GateLayer (AncillaWires W c.1.1.val)),
    c.1.2.1.val=layerInstructions w

def Code (W D : Type*) [Fintype W] [DecidableEq W] [Fintype D]
    (cap depth : ℕ) := {c : QuantumCode W D cap depth // GateOnly c}

noncomputable instance codeFintype (cap depth : ℕ) : Fintype (Code W D cap depth) := by
  classical
  unfold Code
  exact inferInstance

theorem layer_bill {V : Type*} [Fintype V] [DecidableEq V]
    (w : List (GateLayer V)) :
    multiGateDepth (layerInstructions w)=w.length ∧
      multiMeasurementRounds (layerInstructions w)=0 ∧
      multiDepth (layerInstructions w)=w.length := by
  induction w with
  | nil => simp [layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth]
  | cons g w ih =>
    simpa [layerInstructions,multiGateDepth,multiMeasurementRounds,multiDepth,
      MultiInstruction.isGate] using ih

/-- A literal circuit constructor. The native Unit map has no readout choice. -/
def ofLayers {cap depth : ℕ} (a : Fin (cap+1))
    (w : List (GateLayer (AncillaWires W a.val))) (hw : w.length≤depth)
    (out : Finset (AncillaWires W a.val)) (chart : Selected out ≃ D) :
    Code W D cap depth :=
  ⟨⟨⟨a,⟨layerInstructions w,(mem_multiBoundedWords _ _).mpr
      (by rw [(layer_bill w).2.2]; exact hw)⟩,out,fun _ => ()⟩,chart⟩,
    ⟨w,rfl⟩⟩

theorem ofLayers_bill {cap depth : ℕ} (a : Fin (cap+1))
    (w : List (GateLayer (AncillaWires W a.val))) (hw : w.length≤depth)
    (out : Finset (AncillaWires W a.val)) (chart : Selected out ≃ D) :
    (ofLayers a w hw out chart).val.1.1=a ∧
      multiGateDepth (ofLayers a w hw out chart).val.1.2.1.val=w.length ∧
      multiMeasurementRounds (ofLayers a w hw out chart).val.1.2.1.val=0 ∧
      multiDepth (ofLayers a w hw out chart).val.1.2.1.val=w.length :=
  ⟨rfl,layer_bill w⟩

/-- Reverse coverage retains the same ancillas, word, output and wire chart.
The bound is earned from native syntax membership; no code is filtered by law. -/
theorem gate_only_iff_layers {cap depth : ℕ} (c : QuantumCode W D cap depth) :
    GateOnly c ↔ ∃ w : List (GateLayer (AncillaWires W c.1.1.val)),
      w.length≤depth ∧ c.1.2.1.val=layerInstructions w := by
  constructor
  · rintro ⟨w,he⟩
    have hb := (mem_multiBoundedWords c.1.2.1.val depth).mp c.1.2.1.property
    rw [he,(layer_bill w).2.2] at hb
    exact ⟨w,hb,he⟩
  · rintro ⟨w,_,he⟩
    exact ⟨w,he⟩

/-- Every admitted native code is exactly a literal circuit constructor.
Its discarded Unit function cannot hide a classical processing stage. -/
theorem code_eq_ofLayers {cap depth : ℕ} (c : Code W D cap depth) :
    ∃ (w : List (GateLayer (AncillaWires W c.val.1.1.val)))
      (hw : w.length≤depth),
      (ofLayers c.val.1.1 w hw c.val.1.2.2.1 c.val.2).val=c.val := by
  rcases c with ⟨⟨⟨a,⟨p,hp⟩,out,f⟩,chart⟩,hc⟩
  change ∃ w, p=layerInstructions w at hc
  obtain ⟨w,rfl⟩ := hc
  have hw : w.length≤depth := by
    have hb := (mem_multiBoundedWords (layerInstructions w) depth).mp hp
    rwa [(layer_bill w).2.2] at hb
  refine ⟨w,hw,?_⟩
  have hf : f=(fun _ => ()) := by
    funext h
    exact Subsingleton.elim _ _
  subst f
  rfl

theorem code_bill {cap depth : ℕ} (c : Code W D cap depth) :
    c.val.1.1.val≤cap ∧ multiMeasurementRounds c.val.1.2.1.val=0 ∧
      multiGateDepth c.val.1.2.1.val=multiDepth c.val.1.2.1.val ∧
      multiDepth c.val.1.2.1.val≤depth := by
  obtain ⟨w,hw,he⟩ := (gate_only_iff_layers c.val).mp c.property
  rw [he]
  have hb := layer_bill w
  exact ⟨Nat.le_of_lt_succ c.val.1.1.isLt,hb.2.1,hb.1.trans hb.2.2.symm,
    hb.2.2.trans_le hw⟩

private def layerHistoryUnique {V : Type*} [Fintype V] [DecidableEq V] :
    (w : List (GateLayer V)) → Unique (MultiHistory (layerInstructions w))
  | [] => inferInstanceAs (Unique PUnit)
  | _::w =>
    { default := (PUnit.unit,(layerHistoryUnique w).default)
      uniq := fun p => by
        rcases p with ⟨u,h⟩
        cases u
        rw [(layerHistoryUnique w).uniq h] }

private theorem layer_program_word {V : Type*} [Fintype V] [DecidableEq V]
    (w : List (GateLayer V)) (h : MultiHistory (layerInstructions w)) :
    programWord MultiInstruction.instrument (layerInstructions w) h=layerWordMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    change programWord MultiInstruction.instrument (layerInstructions w) h.2*
      gateLayerMatrix g=layerWordMatrix w*gateLayerMatrix g
    rw [ih]

theorem layer_reference_return {R V : Type*} [Fintype R] [DecidableEq R]
    [Fintype V] [DecidableEq V] (w : List (GateLayer V))
    (ρ : Density (R × Basis V)) :
    ((multiProgram (layerInstructions w)).forget.withReference R).apply ρ=
      ((isometryFamily (layerWordMatrix w) (layer_word_isometry w)).withReference R).apply ρ := by
  letI := layerHistoryUnique w
  apply density_ext
  simp only [KrausFamily.apply,krausMap,KrausFamily.withReference,Instrument.forget,
    multiProgram,program,layer_program_word,isometryFamily,
    Fintype.sum_prod_type,Fintype.sum_unique]

/-- The actual reference/output state, with only the selected-wire renaming. -/
def run {cap depth : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (c : Code W D cap depth) (ρ : Density (R × Basis W)) : Density (R × Basis D) :=
  (realizedQuantum c.val.1.1.val c.val.1.2.1.val c.val.1.2.2.1 ρ).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.val.2))

theorem ofLayers_reference_return {cap depth : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (a : Fin (cap+1))
    (w : List (GateLayer (AncillaWires W a.val))) (hw : w.length≤depth)
    (out : Finset (AncillaWires W a.val)) (chart : Selected out ≃ D)
    (ρ : Density (R × Basis W)) :
    run (ofLayers a w hw out chart) ρ=
      (((outputFamily out).withReference R).apply
        (((isometryFamily (layerWordMatrix w) (layer_word_isometry w)).withReference R).apply
          (((ancillaPrepare a.val).withReference R).apply ρ))).reindex
            (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv chart)) := by
  change (realizedQuantum a.val (layerInstructions w) out ρ).reindex _=_
  rw [realized_quantum_return,layer_reference_return]
  rfl

theorem run_same_quantum_output {cap depth : ℕ} (c : Code W D cap depth)
    (ρ : Density (Basis D × Basis W)) : run c ρ=quantumCodeRun c.val ρ := rfl

def ExactSuccess {cap depth : ℕ} (c : Code W D cap depth)
    (ρ : Density (Basis D × Basis W)) : Prop := QuantumExactSuccess ρ c.val

def ApproxSuccess {cap depth : ℕ} (c : Code W D cap depth)
    (ρ : Density (Basis D × Basis W)) (ε : ℝ) : Prop := QuantumApproxSuccess ρ c.val ε

theorem exact_success_iff {cap depth : ℕ} (c : Code W D cap depth)
    (ρ : Density (Basis D × Basis W)) :
    ExactSuccess c ρ ↔ run c ρ=bellDensity (Basis D) := Iff.rfl

theorem approx_success_iff {cap depth : ℕ} (c : Code W D cap depth)
    (ρ : Density (Basis D × Basis W)) (ε : ℝ) :
    ApproxSuccess c ρ ε ↔
      0≤ε ∧ ε≤1 ∧ 1-ε≤quantumBellFidelity (run c ρ) := Iff.rfl

end SixBirdsBH.Decoding.CoherentCircuit
