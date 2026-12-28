import SixBirdsBH.Decoding.QuantumCode
import SixBirdsBH.Decoding.NativeOutput.Charts
import SixBirdsBH.Decoding.LayerSerialization
import SixBirdsBH.Evaporation.GateTransport

/-! Literal native wire transport, including the actual zero-ancilla branch.
The gate alphabet is OneGate, including T and Tdg. A parallel layer can acquire
a different sorted serialization after transport; its matrix is identified
using the accepted disjoint-gate commutation/serialization theorem, not an
assumed equality of enumerations. Measurement outcomes are transported as
dependent functions of the actual wire/axis pattern. No source or success
predicate occurs in these syntactic and operator identities. -/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.NativeRelabel

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Instruments
attribute [local instance] Classical.propDecidable

variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-- QuantumCode's literal zero branch is W; the temporal compiler uses
W ⊕ Fin 0. At positive counts both use the same named sum type. -/
def oldWireEquiv (W : Type) (a : ℕ) : AncillaWires W a ≃ W ⊕ Fin a :=
  (NativeOutput.namedAncillaChartAux (W:=W) a (Equiv.refl (Fin a))).symm

theorem oldWireEquiv_zero (W : Type) :
    oldWireEquiv W 0=(Equiv.sumEmpty W (Fin 0)).symm := by
  apply Equiv.ext
  intro w
  rfl

theorem oldWireEquiv_succ (W : Type) (a : ℕ) :
    oldWireEquiv W (a+1)=Equiv.refl (W ⊕ Fin (a+1)) := by
  apply Equiv.ext
  intro w
  cases w <;> rfl

/-- Actual placed native gates are relabelled without changing the local
matrix or control/target order. Distinct CX endpoints remain distinct. -/
def placedEquiv (e : W ≃ V) : PlacedGate W ≃ PlacedGate V where
  toFun
    | .single g q => .single g (e q)
    | .cx p => .cx ⟨(e p.val.1,e p.val.2),fun h => p.property (e.injective h)⟩
  invFun
    | .single g q => .single g (e.symm q)
    | .cx p => .cx ⟨(e.symm p.val.1,e.symm p.val.2),fun h => p.property (e.symm.injective h)⟩
  left_inv g := by
    cases g with
    | single g q => simp
    | cx p => rcases p with ⟨⟨c,t⟩,h⟩; simp
  right_inv g := by
    cases g with
    | single g q => simp
    | cx p => rcases p with ⟨⟨c,t⟩,h⟩; simp

private theorem touches_at (e : W ≃ V) (g : PlacedGate W) (w : W) :
    (placedEquiv e g).touches (e w) ↔ g.touches w := by
  cases g <;> simp [placedEquiv,PlacedGate.touches,e.injective.eq_iff]

private theorem touches_relabel (e : W ≃ V) (g : PlacedGate W) (v : V) :
    (placedEquiv e g).touches v ↔ g.touches (e.symm v) := by
  simpa only [e.apply_symm_apply] using touches_at e g (e.symm v)

private theorem single_entry (g : OneGate) (q : W) (a b : Basis W) :
    embedSingle g q a b = g.matrix (a q) (b q) *
      (if (fun w : {w : W // w≠q} => a w.val) =
        (fun w => b w.val) then 1 else 0) := by
  simp [embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

/-- Full native gate matrix transport, generic in OneGate. The single-wire
proof therefore includes T/Tdg directly, rather than using a Clifford image. -/
theorem placed_operator (e : W ≃ V) (g : PlacedGate W) :
    (placedEquiv e g).matrix=relocate (wireBasisEquiv e) g.matrix := by
  cases g with
  | single g q =>
    ext a b
    have hc : ((fun w : {w : V // w≠e q} => a w.val) =
        (fun w => b w.val)) ↔
      ((fun w : {w : W // w≠q} => a (e w.val)) =
        (fun w => b (e w.val))) := by
      constructor
      · intro h
        funext w
        exact congrFun h ⟨e w.val,fun he => w.property (e.injective he)⟩
      · intro h
        funext w
        have hw : e.symm w.val≠q := fun he =>
          w.property ((e.apply_symm_apply w.val).symm.trans (congrArg e he))
        simpa using congrFun h ⟨e.symm w.val,hw⟩
    simp only [placedEquiv,PlacedGate.matrix,single_entry,relocate,
      Matrix.submatrix_apply,wireBasisEquiv,Equiv.coe_fn_symm_mk,Function.comp_apply,hc]
  | cx p =>
    exact CliffordGate.map_equiv_matrix e (CliffordGate.cx p.val.1 p.val.2 p.property)

/-- All and only the old nonoverlapping supports, renamed by e. -/
def relabelLayer (e : W ≃ V) (s : GateLayer W) : GateLayer V :=
  ⟨s.val.map (placedEquiv e).toEmbedding,by
    rcases s.property.1 with ⟨g,hg⟩
    exact ⟨placedEquiv e g,Finset.mem_map.mpr ⟨g,hg,rfl⟩⟩,by
    intro g hg h hh hne
    rcases Finset.mem_map.mp hg with ⟨g0,hg0,rfl⟩
    rcases Finset.mem_map.mp hh with ⟨h0,hh0,rfl⟩
    have hd := s.property.2 hg0 hh0 (fun he => hne (congrArg (placedEquiv e) he))
    apply Set.disjoint_left.mpr
    intro v hvg hvh
    exact (Set.disjoint_left.mp hd)
      ((touches_relabel e g0 v).mp hvg) ((touches_relabel e h0 v).mp hvh)⟩

private theorem layer_word_perm (e : W ≃ V) (s : GateLayer W) :
    ((gateLayerWord s).map (placedEquiv e)).Perm (gateLayerWord (relabelLayer e s)) := by
  apply (List.perm_ext_iff_of_nodup
    ((s.val.sort_nodup gateLE).map (placedEquiv e).injective)
    ((relabelLayer e s).val.sort_nodup gateLE)).mpr
  intro g
  simp only [gateLayerWord,List.mem_map,Finset.mem_sort,relabelLayer,Finset.mem_map,
    Equiv.coe_toEmbedding]

private theorem placed_word_operator (e : W ≃ V) (w : List (PlacedGate W)) :
    placedWordMatrix (w.map (placedEquiv e)) =
      relocate (wireBasisEquiv e) (placedWordMatrix w) := by
  induction w with
  | nil => exact (relocate_one _).symm
  | cons g w ih =>
    simp only [List.map_cons,placedWordMatrix,ih,placed_operator,relocate_mul]

/-- Enumeration changes are harmless because the actual disjoint native
matrices commute. Literal sort equality is neither assumed nor required. -/
theorem layer_operator (e : W ≃ V) (s : GateLayer W) :
    gateLayerMatrix (relabelLayer e s)=relocate (wireBasisEquiv e) (gateLayerMatrix s) := by
  calc
    _ = placedWordMatrix ((gateLayerWord s).map (placedEquiv e)) :=
      (gateLayer_serialization (relabelLayer e s) _ (layer_word_perm e s)).symm
    _ = _ := placed_word_operator e (gateLayerWord s)

/-- The same nonempty measurement pattern on the renamed wires. -/
def relabelRound (e : W ≃ V) (a : PauliRound W) : PauliRound V :=
  ⟨fun v => a.val (e.symm v),by
    rcases a.property with ⟨w,hw⟩
    exact ⟨e w,by simpa only [e.symm_apply_apply] using hw⟩⟩

/-- A dependent outcome transport: an idle wire retains Unit, while an
actually measured wire retains its actual axis's qubit outcome. -/
def roundOutcomeEquiv (e : W ≃ V) (a : PauliRound W) :
    LayerOutcome a.val ≃ LayerOutcome (relabelRound e a).val :=
  Equiv.piCongrLeft' (fun w => LocalOutcome (a.val w)) e

/-- Actual simultaneous Pauli Kraus operator transport, on arbitrary input
columns. The unique private index has not become a visible outcome. -/
theorem round_operator (e : W ≃ V) (a : PauliRound W) (h : LayerOutcome a.val) :
    (pauliLayerUnit (relabelRound e a).val).op (roundOutcomeEquiv e a h) () =
      relocate (wireBasisEquiv e) ((pauliLayerUnit a.val).op h ()) := by
  ext b c
  simp only [pauliLayerUnit,pauliLayer,Instrument.product,roundOutcomeEquiv,
    relabelRound,Equiv.piCongrLeft'_apply,FiniteTensor.matrix_apply,relocate,
    Matrix.submatrix_apply,wireBasisEquiv,Equiv.coe_fn_symm_mk,Function.comp_apply]
  simpa only [e.apply_symm_apply] using
    (e.symm.prod_comp (fun w => (localMeasurement (a.val w)).op (h w) ()
      (b (e w)) (c (e w))))

/-- Actual gate and measurement instructions, on the complete native alphabet. -/
def relabelInstruction (e : W ≃ V) : MultiInstruction W → MultiInstruction V
  | .gates s => .gates (relabelLayer e s)
  | .measure a => .measure (relabelRound e a)

/-- Only measured complete outcomes are renamed; no source/private labels. -/
def outcomeEquiv (e : W ≃ V) : (i : MultiInstruction W) →
    i.Outcome ≃ (relabelInstruction e i).Outcome
  | .gates _ => Equiv.refl _
  | .measure a => roundOutcomeEquiv e a

/-- Whole primitive operator identity, including real measurement branches. -/
theorem instruction_operator (e : W ≃ V) (i : MultiInstruction W) (h : i.Outcome) :
    (relabelInstruction e i).instrument.op (outcomeEquiv e i h) () =
      relocate (wireBasisEquiv e) (i.instrument.op h ()) := by
  cases i with
  | gates s => exact layer_operator e s
  | measure a => exact round_operator e a h

/-- Literal word transport, not synthesis into a different gate language. -/
def relabelWord (e : W ≃ V) (w : List (MultiInstruction W)) : List (MultiInstruction V) :=
  w.map (relabelInstruction e)

/-- All complete visible histories, including zero-probability histories. -/
def historyEquiv (e : W ≃ V) : (w : List (MultiInstruction W)) →
    MultiHistory w ≃ MultiHistory (relabelWord e w)
  | [] => Equiv.refl _
  | i::w => Equiv.prodCongr (outcomeEquiv e i) (historyEquiv e w)

/-- Complete native program operator equality; arbitrary input states,
reference correlations and sums over outcomes may consume this identity. -/
theorem word_operator (e : W ≃ V) (w : List (MultiInstruction W)) (h : MultiHistory w) :
    (multiProgram (relabelWord e w)).op (historyEquiv e w h) () =
      relocate (wireBasisEquiv e) ((multiProgram w).op h ()) := by
  induction w with
  | nil => exact (relocate_one _).symm
  | cons i w ih =>
    change (multiProgram (relabelWord e w)).op (historyEquiv e w h.2) () *
        (relabelInstruction e i).instrument.op (outcomeEquiv e i h.1) () =
      relocate (wireBasisEquiv e)
        ((multiProgram w).op h.2 () * i.instrument.op h.1 ())
    rw [ih h.2,instruction_operator,relocate_mul]

/-- The actual untouched-reference operators also transport entrywise. This
retains the entire spectator, rather than first replacing it by a marginal. -/
theorem word_reference_operator {R : Type} [Fintype R] [DecidableEq R]
    (e : W ≃ V) (w : List (MultiInstruction W)) (h : MultiHistory w) :
    ((multiProgram (relabelWord e w)).withReference R).op (historyEquiv e w h) () =
      relocate (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv e))
        (((multiProgram w).withReference R).op h ()) := by
  change (1 : CMatrix R R) ⊗ₖ
      (multiProgram (relabelWord e w)).op (historyEquiv e w h) () = _
  rw [word_operator]
  rfl

private theorem placed_tCost (e : W ≃ V) (g : PlacedGate W) :
    (placedEquiv e g).tCost=g.tCost := by
  cases g with
  | single g q => cases g <;> rfl
  | cx p => rfl

/-- Every instruction's exact native gate and T costs are retained. -/
theorem instruction_bill (e : W ≃ V) (i : MultiInstruction W) :
    (relabelInstruction e i).isGate=i.isGate ∧
    (relabelInstruction e i).gateCount=i.gateCount ∧
    (relabelInstruction e i).tCount=i.tCount := by
  cases i with
  | gates s =>
    simp [relabelInstruction,MultiInstruction.isGate,MultiInstruction.gateCount,
      MultiInstruction.tCount,relabelLayer,Finset.sum_map,placed_tCost]
  | measure a => exact ⟨rfl,rfl,rfl⟩

/-- Exact old/new bills, with no depth inflation, zero-ancilla exception,
Clifford restriction, or disappearance of measurements/T gates. -/
theorem word_bill (e : W ≃ V) (w : List (MultiInstruction W)) :
    (relabelWord e w).length=w.length ∧
    multiDepth (relabelWord e w)=multiDepth w ∧
    multiGateDepth (relabelWord e w)=multiGateDepth w ∧
    multiMeasurementRounds (relabelWord e w)=multiMeasurementRounds w ∧
    multiGateCount (relabelWord e w)=multiGateCount w ∧
    multiTCount (relabelWord e w)=multiTCount w ∧
    multiTDepth (relabelWord e w)=multiTDepth w := by
  have hg (i : MultiInstruction W) := (instruction_bill e i).1
  have hc (i : MultiInstruction W) := (instruction_bill e i).2.1
  have ht (i : MultiInstruction W) := (instruction_bill e i).2.2
  simp [relabelWord,multiDepth,multiGateDepth,multiMeasurementRounds,
    multiGateCount,multiTCount,multiTDepth,List.countP_map,Function.comp_def,hg,hc,ht]

/-- Named output wires, without an arbitrary free basis permutation. -/
def outputSet (e : W ≃ V) (out : Finset W) : Finset V := out.map e.toEmbedding

/-- Every selected old output is the same named wire after relabeling. -/
def selectedEquiv (e : W ≃ V) (out : Finset W) : Selected out ≃ Selected (outputSet e out) where
  toFun q := ⟨e q.val,Finset.mem_map.mpr ⟨q.val,q.property,rfl⟩⟩
  invFun q := ⟨e.symm q.val,by
    rcases Finset.mem_map.mp q.property with ⟨w,hw,he⟩
    simpa only [← he,Equiv.coe_toEmbedding,e.symm_apply_apply] using hw⟩
  left_inv q := by apply Subtype.ext; exact e.symm_apply_apply q.val
  right_inv q := by apply Subtype.ext; exact e.apply_symm_apply q.val

@[simp] theorem selectedEquiv_val (e : W ≃ V) (out : Finset W) (q : Selected out) :
    (selectedEquiv e out q).val=e q.val := rfl

#print axioms oldWireEquiv
#print axioms oldWireEquiv_zero
#print axioms oldWireEquiv_succ
#print axioms placedEquiv
#print axioms placed_operator
#print axioms relabelLayer
#print axioms layer_operator
#print axioms relabelRound
#print axioms roundOutcomeEquiv
#print axioms round_operator
#print axioms relabelInstruction
#print axioms outcomeEquiv
#print axioms instruction_operator
#print axioms relabelWord
#print axioms historyEquiv
#print axioms word_operator
#print axioms word_reference_operator
#print axioms instruction_bill
#print axioms word_bill
#print axioms outputSet
#print axioms selectedEquiv
#print axioms selectedEquiv_val

end SixBirdsBH.Closure.Translation.NativeRelabel
