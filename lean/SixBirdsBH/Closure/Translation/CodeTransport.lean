import SixBirdsBH.Closure.Translation.NativeRelabel
import SixBirdsBH.Closure.Translation.Status
import SixBirdsBH.Closure.Translation.QuantumOutput

/-! SAME-code named-wire transport from selected access to literal radiation.
Fresh ancilla names, complete visible histories, private trace indices and
selected physical/fresh output wires are transported by earned equivalences.
Actual native gates (including T), measurement branches and every bill remain
unchanged. The original compiler is consumed at its proved paid cap only.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker

namespace SixBirdsBH.Closure.Translation.CodeTransport

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Decoding.CoherentCircuit
attribute [local instance] Classical.propDecidable

variable {W V D R : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

/-- The zero fresh-wire branch is the original wire equivalence. Positive
branches rename physical wires and leave EACH named fresh wire fixed. -/
def extendWire (e : W ≃ V) : (a : ℕ) → AncillaWires W a ≃ AncillaWires V a
  | 0 => e
  | _+1 => Equiv.sumCongr e (Equiv.refl _)

/-- The discarded complement has its own actual named-wire equivalence. It
is a private trace index, not an additional measured history. -/
def complementEquiv (e : W ≃ V) (out : Finset W) :
    Unselected out ≃ Unselected (NativeRelabel.outputSet e out) :=
  Equiv.subtypeEquiv e (fun w => by simp [NativeRelabel.outputSet])

private theorem reference_transport
    {I I' O O' K K' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O']
    [Fintype K] [Fintype K']
    (M : KrausFamily I O K) (N : KrausFamily I' O' K')
    (input : I ≃ I') (output : O ≃ O') (privateIndex : K ≃ K')
    (h : ∀ k o i,N.op (privateIndex k) o i=M.op k (output.symm o) (input.symm i))
    (rho : Density (R × I)) :
    (N.withReference R).apply (rho.reindex (Equiv.prodCongr (Equiv.refl R) input)) =
      ((M.withReference R).apply rho).reindex (Equiv.prodCongr (Equiv.refl R) output) := by
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  change ((N.withReference R).apply _).matrix (r,o) (s,p) =
    ((M.withReference R).apply rho).matrix (r,output.symm o) (s,output.symm p)
  rw [N.withReference_entry,M.withReference_entry]
  change (∑ l : K',∑ a : I',∑ b : I',N.op l o a *
      rho.matrix (r,input.symm a) (s,input.symm b) * star (N.op l p b)) = _
  rw [← privateIndex.sum_comp (fun l : K' => ∑ a : I',∑ b : I',N.op l o a *
    rho.matrix (r,input.symm a) (s,input.symm b) * star (N.op l p b))]
  simp only [h]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ a : I,∑ b : I',M.op k (output.symm o) a *
        rho.matrix (r,a) (s,input.symm b) * star (M.op k (output.symm p) (input.symm b)) :=
      input.symm.sum_comp (fun a : I => ∑ b : I',M.op k (output.symm o) a *
        rho.matrix (r,a) (s,input.symm b) * star (M.op k (output.symm p) (input.symm b)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact input.symm.sum_comp (fun b : I => M.op k (output.symm o) a *
        rho.matrix (r,a) (s,b) * star (M.op k (output.symm p) b))

/-- Actual fresh-zero preparation transports at EVERY a, including a=0,
with arbitrary full reference correlations retained. -/
theorem prepare_reference (e : W ≃ V) (a : ℕ) (rho : Density (R × Basis W)) :
    ((ancillaPrepare (W:=V) a).withReference R).apply
      (rho.reindex (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv e))) =
    (((ancillaPrepare (W:=W) a).withReference R).apply rho).reindex
      (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (extendWire e a))) := by
  refine reference_transport (ancillaPrepare (W:=W) a) (ancillaPrepare (W:=V) a)
    (wireBasisEquiv e) (wireBasisEquiv (extendWire e a)) (Equiv.refl Unit) ?_ rho
  intro k b x
  cases k
  cases a with
  | zero =>
    change (if b=x then (1 : ℂ) else 0)=
      if (wireBasisEquiv e).symm b=(wireBasisEquiv e).symm x then 1 else 0
    by_cases hb : b=x
    · subst b
      simp only [ite_true]
    · have hn : (wireBasisEquiv e).symm b≠(wireBasisEquiv e).symm x :=
        fun he => hb ((wireBasisEquiv e).symm.injective he)
      simp only [if_neg hb,if_neg hn]
  | succ a =>
    have hx : ((fun w : W => b (.inl (e w)))=(fun w => x (e w))) ↔
        ((fun v : V => b (.inl v))=x) := by
      constructor
      · intro h
        funext v
        simpa only [e.apply_symm_apply] using congrFun h (e.symm v)
      · intro h
        funext w
        exact congrFun h (e w)
    change (if ((fun v : V => b (.inl v)),(fun z => b (.inr z)))=
        (x,zeroWord (Fin (a+1))) then (1 : ℂ) else 0) =
      if ((fun w : W => b (.inl (e w))),(fun z => b (.inr z)))=
        ((fun w => x (e w)),zeroWord (Fin (a+1))) then 1 else 0
    simp only [Prod.mk.injEq,hx]

/-- All actual program Kraus branches transport under the earned complete
history equivalence. Summation includes null histories and private Unit;
measurements and T gates are those of NativeRelabel, not Clifford substitutes. -/
theorem program_reference (e : W ≃ V) (w : List (MultiInstruction W))
    (rho : Density (R × Basis W)) :
    (((multiProgram (NativeRelabel.relabelWord e w)).forget).withReference R).apply
      (rho.reindex (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv e))) =
      (((multiProgram w).forget.withReference R).apply rho).reindex
        (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv e)) := by
  refine reference_transport (multiProgram w).forget
    (multiProgram (NativeRelabel.relabelWord e w)).forget
    (wireBasisEquiv e) (wireBasisEquiv e)
    (Equiv.prodCongr (NativeRelabel.historyEquiv e w) (Equiv.refl Unit)) ?_ rho
  intro k o i
  rcases k with ⟨h,u⟩
  cases u
  exact congrFun (congrFun (NativeRelabel.word_operator e w h) o) i

private theorem output_diagram (e : W ≃ V) (out : Finset W) :
    (wireBasisEquiv e).trans (outputChart (NativeRelabel.outputSet e out)) =
      (outputChart out).trans
        (Equiv.prodCongr (wireBasisEquiv (NativeRelabel.selectedEquiv e out))
          (wireBasisEquiv (complementEquiv e out))) := by
  apply Equiv.ext
  intro b
  apply Prod.ext <;> funext q <;> rfl

/-- The SAME selected outputs and actual discarded complement transport,
including fresh output wires. Nothing is projected back onto physical-only
outputs, and no arbitrary Hilbert-space permutation is free. -/
theorem output_reference (e : W ≃ V) (out : Finset W) (rho : Density (R × Basis W)) :
    ((outputFamily (NativeRelabel.outputSet e out)).withReference R).apply
      (rho.reindex (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv e))) =
      (((outputFamily out).withReference R).apply rho).reindex
        (Equiv.prodCongr (Equiv.refl R)
          (wireBasisEquiv (NativeRelabel.selectedEquiv e out))) := by
  refine reference_transport (outputFamily out) (outputFamily (NativeRelabel.outputSet e out))
    (wireBasisEquiv e) (wireBasisEquiv (NativeRelabel.selectedEquiv e out))
    (wireBasisEquiv (complementEquiv e out)) ?_ rho
  intro k o i
  have hd := congrArg (fun f => f ((wireBasisEquiv e).symm i)) (output_diagram e out)
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at hd
  have hc : outputChart (NativeRelabel.outputSet e out) i =
      (o,(wireBasisEquiv (complementEquiv e out)) k) ↔
      outputChart out ((wireBasisEquiv e).symm i) =
        ((wireBasisEquiv (NativeRelabel.selectedEquiv e out)).symm o,k) := by
    rw [hd,Equiv.apply_eq_iff_eq_symm_apply]
    simp only [Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply]
  change (if outputChart (NativeRelabel.outputSet e out) i =
      (o,(wireBasisEquiv (complementEquiv e out)) k) then (1 : ℂ) else 0) =
    if outputChart out ((wireBasisEquiv e).symm i) =
      ((wireBasisEquiv (NativeRelabel.selectedEquiv e out)).symm o,k) then 1 else 0
  simp only [hc]

/-- Preparation, actual native word, then actual output selection/discard,
with the entire arbitrary reference retained throughout the composition. -/
theorem realized_reference (e : W ≃ V) (a : ℕ)
    (w : List (MultiInstruction (AncillaWires W a))) (out : Finset (AncillaWires W a))
    (rho : Density (R × Basis W)) :
    realizedQuantum a (NativeRelabel.relabelWord (extendWire e a) w)
      (NativeRelabel.outputSet (extendWire e a) out)
      (rho.reindex (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv e))) =
      (realizedQuantum a w out rho).reindex
        (Equiv.prodCongr (Equiv.refl R)
          (wireBasisEquiv (NativeRelabel.selectedEquiv (extendWire e a) out))) := by
  rw [realized_quantum_return,realized_quantum_return,prepare_reference,program_reference,
    output_reference]

/-- Rename the SAME code: same paid a, relabelled word, whole-history handler,
selected output set and selected-wire chart. The Unit handler is transported
through the actual history equivalence, rather than added as a hidden oracle. -/
def transport {cap depth : ℕ} (e : W ≃ V) (c : QuantumCode W D cap depth) :
    QuantumCode V D cap depth :=
  ⟨⟨c.1.1,
    ⟨NativeRelabel.relabelWord (extendWire e c.1.1.val) c.1.2.1.val,
      (mem_multiBoundedWords _ _).mpr
        ((NativeRelabel.word_bill (extendWire e c.1.1.val) c.1.2.1.val).2.1.trans_le
          ((mem_multiBoundedWords _ _).mp c.1.2.1.property))⟩,
    NativeRelabel.outputSet (extendWire e c.1.1.val) c.1.2.2.1,
    fun h => c.1.2.2.2 ((NativeRelabel.historyEquiv (extendWire e c.1.1.val) c.1.2.1.val).symm h)⟩,
    (NativeRelabel.selectedEquiv (extendWire e c.1.1.val) c.1.2.2.1).symm.trans c.2⟩

/-- The logical quantum output is literally identical on correspondingly
renamed inputs, with full Ref/E_F correlations kept in the proof above. -/
theorem transport_run {cap depth : ℕ} (e : W ≃ V) (c : QuantumCode W D cap depth)
    (rho : Density (Basis D × Basis W)) :
    quantumCodeRun (transport e c)
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e))) = quantumCodeRun c rho := by
  let a := c.1.1.val
  let ew := extendWire e a
  let out := c.1.2.2.1
  let selected := NativeRelabel.selectedEquiv ew out
  change (realizedQuantum a (NativeRelabel.relabelWord ew c.1.2.1.val)
      (NativeRelabel.outputSet ew out)
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e)))).reindex
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (selected.symm.trans c.2))) =
    (realizedQuantum a c.1.2.1.val out rho).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))
  rw [realized_reference,density_reindex_trans]
  have hd : (Equiv.prodCongr (Equiv.refl (Basis D)) (wireBasisEquiv selected)).trans
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (selected.symm.trans c.2))) =
      Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2) := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · rfl
    · funext d
      simp [wireBasisEquiv,Function.comp_def]
      rfl
  exact congrArg (fun f => (realizedQuantum a c.1.2.1.val out rho).reindex f) hd

theorem transport_predicates {cap depth : ℕ} (e : W ≃ V) (c : QuantumCode W D cap depth)
    (rho : Density (Basis D × Basis W)) (epsilon : ℝ) :
    (QuantumExactSuccess
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e))) (transport e c) ↔
        QuantumExactSuccess rho c) ∧
    (QuantumApproxSuccess
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e))) (transport e c) epsilon ↔
        QuantumApproxSuccess rho c epsilon) := by
  constructor
  · unfold QuantumExactSuccess
    rw [transport_run]
  · unfold QuantumApproxSuccess
    rw [transport_run]

/-- Exact bills for the SAME word, without depth/cap inflation or removal
of measurements, T gates, fresh outputs or the zero-ancilla branch. -/
theorem transport_bill {cap depth : ℕ} (e : W ≃ V) (c : QuantumCode W D cap depth) :
    (transport e c).1.1.val=c.1.1.val ∧
    multiDepth (transport e c).1.2.1.val=multiDepth c.1.2.1.val ∧
    multiGateDepth (transport e c).1.2.1.val=multiGateDepth c.1.2.1.val ∧
    multiMeasurementRounds (transport e c).1.2.1.val=multiMeasurementRounds c.1.2.1.val ∧
    multiGateCount (transport e c).1.2.1.val=multiGateCount c.1.2.1.val ∧
    multiTCount (transport e c).1.2.1.val=multiTCount c.1.2.1.val ∧
    multiTDepth (transport e c).1.2.1.val=multiTDepth c.1.2.1.val :=
  ⟨rfl,(NativeRelabel.word_bill (extendWire e c.1.1.val) c.1.2.1.val).2⟩

private theorem transport_gate_only {cap depth : ℕ} (e : W ≃ V)
    (c : QuantumCode W D cap depth) (hc : GateOnly c) : GateOnly (transport e c) := by
  obtain ⟨layers,hw⟩ := hc
  change ∃ newLayers,NativeRelabel.relabelWord (extendWire e c.1.1.val) c.1.2.1.val =
    layerInstructions newLayers
  refine ⟨layers.map (NativeRelabel.relabelLayer (extendWire e c.1.1.val)),?_⟩
  rw [hw]
  simp only [NativeRelabel.relabelWord,layerInstructions,List.map_map,
    Function.comp_def,NativeRelabel.relabelInstruction]

def coherentTransport {cap depth : ℕ} (e : W ≃ V) (c : Code W D cap depth) : Code V D cap depth :=
  ⟨transport e c.val,transport_gate_only e c.val c.property⟩

/-- The gate-only subclass retains the identical output and exact/approximate
success predicates. This is language preservation, not source completeness. -/
theorem coherent_return {cap depth : ℕ} (e : W ≃ V) (c : Code W D cap depth)
    (rho : Density (Basis D × Basis W)) (epsilon : ℝ) :
    CoherentCircuit.run (coherentTransport e c)
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e))) = CoherentCircuit.run c rho ∧
    (ExactSuccess (coherentTransport e c)
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e))) ↔ ExactSuccess c rho) ∧
    (ApproxSuccess (coherentTransport e c)
      (rho.reindex (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv e))) epsilon ↔
        ApproxSuccess c rho epsilon) :=
  ⟨transport_run e c.val rho,transport_predicates e c.val rho epsilon⟩

section OriginalCompiler

variable {F Z : Type} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The actual original Ref/radiation density in literal radiation coordinates.
Its equality to the selected-access source is the accepted earned diagram. -/
def radiationSource (S : LegalSchedule order) (clock : EvaporationClock n) :=
  (((S.state (coherentAveragedInitial (D:=D) (F:=F) (Z:=Z)) clock.val).reindex
    (LegalSchedule.chart order clock.val)).reindex (jointRadiationChart _ _ (Basis D))).marginalRight

/-- Actual old/new compiler pair, not just an existential abstract channel.
The new code IS the named-wire transport of the successful old compiler code,
returns the identical full logical output on the earned radiation source,
and retains its actual card D ancilla charge and compiler bound. -/
theorem compiler_radiation_return (S : LegalSchedule order) (clock : EvaporationClock n)
    (cap : ℕ) (hcap : Fintype.card D≤cap) (hc : coherentCollapseTime S≤clock.val) :
    ∃ old : Code (Selected (accessSet (order:=order) clock ∅)) D cap
        (PartialCutCoherentCompiler.compilationBound (order:=order) clock ∅),
    ∃ code : Code (Radiation order clock.val) D cap
        (PartialCutCoherentCompiler.compilationBound (order:=order) clock ∅),
      code=coherentTransport (Status.radiationWire (order:=order) clock) old ∧
      CoherentCircuit.run code (radiationSource S clock)=CoherentCircuit.run old (Status.source S clock) ∧
      ExactSuccess code (radiationSource S clock) ∧ code.val.1.1.val=Fintype.card D ∧
      multiGateCount code.val.1.2.1.val≤PartialCutCoherentCompiler.compilationBound (order:=order) clock ∅ ∧
      multiGateDepth code.val.1.2.1.val≤PartialCutCoherentCompiler.compilationBound (order:=order) clock ∅ ∧
      multiMeasurementRounds code.val.1.2.1.val=0 ∧ multiTCount code.val.1.2.1.val=0 := by
  obtain ⟨_,old,hold,ha,hg,hd,hm,ht⟩ := Status.original_compiler_finite S clock cap hcap hc
  let e := Status.radiationWire (order:=order) clock
  let code := coherentTransport e old
  have hrun := (coherent_return e old (Status.source S clock) 0).1
  rw [Status.source_radiation_return] at hrun
  change CoherentCircuit.run code (radiationSource S clock)=
    CoherentCircuit.run old (Status.source S clock) at hrun
  have hs : ExactSuccess code (radiationSource S clock) := by
    change CoherentCircuit.run code (radiationSource S clock)=bellDensity (Basis D)
    exact hrun.trans hold
  have hb := transport_bill e old.val
  exact ⟨old,code,rfl,hrun,hs,hb.1.trans ha,
    hb.2.2.2.2.1.trans_le hg,hb.2.2.1.trans_le hd,
    hb.2.2.2.1.trans hm,hb.2.2.2.2.2.1.trans ht⟩

end OriginalCompiler

#print axioms extendWire
#print axioms complementEquiv
#print axioms prepare_reference
#print axioms program_reference
#print axioms output_reference
#print axioms realized_reference
#print axioms transport
#print axioms transport_run
#print axioms transport_predicates
#print axioms transport_bill
#print axioms coherentTransport
#print axioms coherent_return
#print axioms radiationSource
#print axioms compiler_radiation_return

end SixBirdsBH.Closure.Translation.CodeTransport
