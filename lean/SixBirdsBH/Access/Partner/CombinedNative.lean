import SixBirdsBH.Access.Partner.RetainedBell

noncomputable section
set_option maxHeartbeats 8000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Exploration.PartnerHistory.CombinedNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
open SixBirdsBH.Decoding.NativeClassicalOutput
open SixBirdsBH.Decoding.PartialCut.TerminalBit

/-- Left wires are A,B; right wires are C,D. This is only a named coordinate chart. -/
abbrev W := Bool ⊕ Bool
def wireChart : Basis W ≃ Quad :=
  (sumBasisEquiv Bool Bool).trans (Equiv.prodCongr twoBasisEquiv twoBasisEquiv)

def originalWireChart : W ≃ NativeWires where
  toFun := Sum.elim (fun b => if b then wireB else wireA)
    (fun b => if b then wireD else wireC)
  invFun := Sum.elim (fun _ => .inl true)
    (Sum.elim (fun _ => .inl false) Sum.inr)
  left_inv w := by rcases w with b|b <;> cases b <;> rfl
  right_inv w := by rcases w with u|(u|b); cases u; rfl; cases u; rfl; cases b <;> rfl

theorem actual_named_wires :
    originalWireChart (.inl false)=wireA ∧ originalWireChart (.inl true)=wireB ∧
      originalWireChart (.inr false)=wireC ∧ originalWireChart (.inr true)=wireD ∧
      (wireBasisEquiv originalWireChart).trans physicalChart=wireChart := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  apply Equiv.ext
  intro b
  rfl

def cxAB : PlacedGate W :=
  ofCliffordGate ((CliffordGate.cx false true (by decide)).map Function.Embedding.inl)

def secondWires : Finset W := {.inl false,.inr false,.inr true}
def secondLayer : GateLayer W := parallelLayer .h secondWires (by simp [secondWires])
def «prefix» : List (GateLayer W) := [singletonLayer cxAB,secondLayer]
def measure := terminalZProgram (.inl false : W) «prefix»
def prepareGates : List (PlacedGate W) :=
  (bellWord.map (CliffordGate.map (Function.Embedding.inl : Bool ↪ W))).map ofCliffordGate
def prepare := gateInstructions prepareGates
def nativeWord := measure++prepare
abbrev History := MultiHistory nativeWord

/-- Dropping only forced gate records is bijective; all FOUR measured bits remain. -/
def chart : History ≃ BellOutcome × EarlyZOutcome := by
  letI : Unique (MultiHistory prepare) := gateHistoryUnique prepareGates
  let e : (MultiHistory measure × MultiHistory prepare) ≃ MultiHistory measure :=
    { toFun := Prod.fst,invFun := fun p => (p,default)
      left_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  exact (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare).symm.trans
    (e.trans ((terminalZOutcome (.inl false) «prefix»).trans wireChart))

private theorem mapped_left_matrix (g : CliffordGate Bool) :
    relocate wireChart (ofCliffordGate (g.map (Function.Embedding.inl : Bool ↪ W))).matrix=
      relocate twoBasisEquiv g.matrix ⊗ₖ (1 : CMatrix (Qubit × Qubit) _) := by
  rw [ofCliffordGate_matrix]
  have hm := cliffordWord_map_inl (V:=Bool) [g]
  simp only [List.map_cons,List.map_nil,cliffordCircuitMatrix,Matrix.one_mul] at hm
  rw [hm]
  ext ⟨a,c⟩ ⟨b,d⟩
  simp [wireChart,relocate,tensorOnSum,sumBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

private theorem second_matrix : relocate wireChart (gateLayerMatrix secondLayer)=
    (OneGate.h.matrix ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ ParallelXX.U := by
  rw [secondLayer,parallelLayer_matrix]
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp [wireChart,relocate,FiniteTensor.matrix,Fintype.prod_sum_type,Fintype.prod_bool,
    sumBasisEquiv,twoBasisEquiv,secondWires,ParallelXX.U,Matrix.kronecker_apply,
    Matrix.one_apply,mul_assoc,mul_left_comm,mul_comm]

/-- Actual chronological inverse-Bell on AB, simultaneous H on CD in its second layer. -/
theorem prefix_matrix : relocate wireChart (layerWordMatrix «prefix»)=
    bellBasisUnitaryᴴ ⊗ₖ ParallelXX.U := by
  have hc : relocate wireChart cxAB.matrix=cxMatrix ⊗ₖ (1 : CMatrix (Qubit × Qubit) _) := by
    rw [cxAB,mapped_left_matrix,twoWire_cx]
  have hb : (OneGate.h.matrix ⊗ₖ (1 : CMatrix Qubit Qubit))*cxMatrix=bellBasisUnitaryᴴ := by
    simpa only [bellReadoutWord,cliffordCircuitMatrix,Matrix.one_mul,relocate_mul,
      twoWire_cx,twoWire_single_control,OneGate.matrix] using bell_readout_word_return
  simp only [«prefix»,layerWordMatrix,Matrix.one_mul,gateLayerMatrix,singletonLayer_word,
    placedWordMatrix,Matrix.one_mul,relocate_mul]
  change relocate wireChart (gateLayerMatrix secondLayer)*relocate wireChart cxAB.matrix=_
  rw [second_matrix,hc,←Matrix.mul_kronecker_mul,Matrix.mul_one,hb]

/-- Actual final two AB gates reencode Bell and act trivially on every CD output. -/
theorem prepare_matrix : relocate wireChart (placedWordMatrix prepareGates)=
    bellBasisUnitary ⊗ₖ (1 : CMatrix (Qubit × Qubit) _) := by
  rw [prepareGates,ofCliffordWord_matrix,cliffordWord_map_inl]
  ext ⟨a,c⟩ ⟨b,d⟩
  simp [wireChart,relocate,tensorOnSum,sumBasisEquiv,Matrix.kronecker_apply,
    Matrix.one_apply,bellBasisUnitary]

private theorem basis_projector (z : Basis W) :
    relocate wireChart (basisState z).matrix=
      (basisState (wireChart z).1).matrix ⊗ₖ (basisState (wireChart z).2).matrix := by
  rw [relocate_basis_projector]
  exact congrArg Density.matrix (basisState_tensor (wireChart z).1 (wireChart z).2).symm

private theorem measure_operator (p : MultiHistory measure) :
    relocate wireChart (programWord MultiInstruction.instrument measure p)=
      ((basisState (wireChart (terminalZOutcome (.inl false) «prefix» p)).1).matrix*bellBasisUnitaryᴴ) ⊗ₖ
        ((basisState (wireChart (terminalZOutcome (.inl false) «prefix» p)).2).matrix*ParallelXX.U) := by
  change relocate wireChart (programWord MultiInstruction.instrument
    (layerInstructions «prefix»++[allZInstruction (.inl false)]) p)=_
  rw [layer_final_word,allZ_operator,relocate_mul,basis_projector,prefix_matrix,
    ←Matrix.mul_kronecker_mul]
  rfl

/-- ONE genuine native program has the SAME full Bell and exterior selective operators. -/
theorem actual_selective_operator (h : History) :
    relocate wireChart (programWord MultiInstruction.instrument nativeWord h)=
      bellPOVM.effect (chart h).1 ⊗ₖ ((basisState (chart h).2).matrix*ParallelXX.U) := by
  obtain ⟨⟨p,q⟩,rfl⟩ := (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare).surjective h
  change relocate wireChart (programWord MultiInstruction.instrument
    (measure++prepare) (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare (p,q)))=_
  rw [programWord_append]
  change relocate wireChart
    (programWord MultiInstruction.instrument (gateInstructions prepareGates) q*
      programWord MultiInstruction.instrument measure p)=_
  rw [gate_program_word,relocate_mul,prepare_matrix,measure_operator]
  have he : chart (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare (p,q))=
      wireChart (terminalZOutcome (.inl false) «prefix» p) := by
    change wireChart (terminalZOutcome (.inl false) «prefix»
      ((historyAppend (Ω:=MultiInstruction.Outcome) measure prepare).symm
        (historyAppend (Ω:=MultiInstruction.Outcome) measure prepare (p,q))).1)=_
    rw [Equiv.symm_apply_apply]
  rw [he,←Matrix.mul_kronecker_mul,Matrix.one_mul]
  congr 1
  change bellBasisUnitary*((basisState _).matrix*bellBasisUnitaryᴴ)=
    bellBasisUnitary*(basisState _).matrix*bellBasisUnitaryᴴ
  exact (Matrix.mul_assoc _ _ _).symm

theorem actual_joint_operator (h : History) :
    relocate wireChart (programWord MultiInstruction.instrument nativeWord h)=
      ParallelXX.joint.op (chart h) ((),()) := by
  rw [ParallelXX.joint_operator,actual_selective_operator]

/-- The prepared ket depends on the whole measured result, never on an input oracle. -/
def prepareKet (r : BellOutcome × EarlyZOutcome) (i : Quad) : ℂ :=
  bellBasisUnitary i.1 r.1 * if i.2=r.2 then 1 else 0

def measurementBra (r : BellOutcome × EarlyZOutcome) (j : Quad) : ℂ :=
  star (bellBasisUnitary j.1 r.1)*ParallelXX.U r.2 j.2

/-- Structural negative control: every actual selective Kraus is rank-one form.
This is a classical measure/prepare context, not an arbitrary coherent-state inverse. -/
theorem actual_rank_one_form (h : History) :
    relocate wireChart (programWord MultiInstruction.instrument nativeWord h)=
      Matrix.vecMulVec (prepareKet (chart h)) (measurementBra (chart h)) := by
  rw [actual_selective_operator]
  ext ⟨a,c⟩ ⟨b,d⟩
  simp [bellPOVM,rotatePOVM,basisPOVM,basisState,Density.pure,Matrix.vecMulVec,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,prepareKet,
    measurementBra,mul_ite,ite_mul,mul_assoc,mul_left_comm,mul_comm]

/-- Whole-context nonminimal bill; exterior gate1/native2 is a DIFFERENT local bill. -/
theorem whole_bill : multiGateDepth nativeWord=4 ∧
    multiMeasurementRounds nativeWord=1 ∧ multiDepth nativeWord=5 := by
  norm_num [nativeWord,measure,prepare,«prefix»,prepareGates,terminalZProgram,layerInstructions,
    gateInstructions,bellWord,multiGateDepth,multiMeasurementRounds,multiDepth,
    MultiInstruction.isGate,allZInstruction]

/-- Fixed before every source/diary: all physical outputs, all raw outcomes, zero fresh wires. -/
def code (cap : ℕ) : MultiCode W (BellOutcome × Qubit) cap 5 :=
  ⟨⟨0,by omega⟩,⟨nativeWord,(mem_multiBoundedWords _ _).mpr whole_bill.2.2.le⟩,
    Finset.univ,fun h => ((chart h).1,ParallelXX.parity (chart h).2)⟩
def capZeroCode : MultiCode W (BellOutcome × Qubit) 0 5 := code 0

theorem code_bill_and_handler (cap : ℕ) : (code cap).1.val=0 ∧
    multiGateDepth (code cap).2.1.val=4 ∧ multiMeasurementRounds (code cap).2.1.val=1 ∧
      multiDepth (code cap).2.1.val=5 ∧ (code cap).2.2.1=Finset.univ ∧
        (code cap).2.2.2=(fun h => ((chart h).1,ParallelXX.parity (chart h).2)) :=
  ⟨rfl,whole_bill.1,whole_bill.2.1,whole_bill.2.2,rfl,rfl⟩

/-- Actual program in the explicit physical chart, NOT a semantic oracle instruction. -/
def physicalNative : Instrument Quad Quad History Unit where
  op h _ := relocate wireChart (programWord MultiInstruction.instrument nativeWord h)
  complete := by
    simp only [Fintype.sum_unique,actual_joint_operator]
    calc
      _=∑ r : BellOutcome × EarlyZOutcome,
          (ParallelXX.joint.op r ((),()))ᴴ*ParallelXX.joint.op r ((),()) :=
        chart.sum_comp _
      _=1 := by simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using ParallelXX.joint.complete

variable {R : Type*} [Fintype R] [DecidableEq R]

private theorem reference_word (h : History) :
    relocate (Equiv.prodCongr (Equiv.refl R) wireChart)
      ((1 : CMatrix R R) ⊗ₖ programWord MultiInstruction.instrument nativeWord h)=
        (physicalNative.withReference R).op h () := by
  ext ⟨r,x⟩ ⟨s,y⟩
  rfl

/-- ALL correlated references and arbitrary complex input blocks, ket AND bra transported. -/
theorem actual_reference_branch (h : History) (P : CMatrix (R × Basis W) (R × Basis W)) :
    relocate (Equiv.prodCongr (Equiv.refl R) wireChart)
      (((multiProgram nativeWord).withReference R).branch h P)=
        (physicalNative.withReference R).branch h
          (relocate (Equiv.prodCongr (Equiv.refl R) wireChart) P) := by
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,multiProgram,program,
    Instrument.withReference]
  simp only [relocate_mul,relocate_adjoint,reference_word]
  rfl

/-- Full native-record and all quantum-output cells; no outcome-only replacement. -/
theorem code_retained_recorded_entry (cap : ℕ) (ρ : Density (R × Basis W))
    (h g : History) (r s : R) (x y : Basis W) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference R).recorded.apply ρ).matrix
        ((((),h),()),(r,NamedXX.selectAll x)) ((((),g),()),(s,NamedXX.selectAll y))=
      ((physicalNative.withReference R).recorded.apply
        (ρ.reindex (Equiv.prodCongr (Equiv.refl R) wireChart))).matrix
          (h,(r,wireChart x)) (g,(s,wireChart y)) := by
  change (((realizedProgram 0 nativeWord Finset.univ).withReference R).recorded.apply ρ).matrix
    ((((),h),()),(r,NamedXX.selectAll x)) ((((),g),()),(s,NamedXX.selectAll y))=_
  rw [NamedXX.realized_all_recorded_entry,Instrument.recorded_entry,Instrument.recorded_entry]
  by_cases hh : h=g
  · subst g
    simp only [ite_true]
    have ht := congrFun (congrFun (actual_reference_branch h ρ.matrix) (r,wireChart x)) (s,wireChart y)
    simpa only [relocate,Matrix.submatrix_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
      Prod.map_apply,Equiv.refl_symm,Equiv.refl_apply,Equiv.symm_apply_apply] using ht
  · simp [hh]

/-- Explicit history bijection identifies exactly the original whole joint instrument. -/
theorem physical_joint_branch (h : History) (P : CMatrix (R × Quad) (R × Quad)) :
    (physicalNative.withReference R).branch h P=(ParallelXX.joint.withReference R).branch (chart h) P := by
  simp only [Instrument.branch,krausMap,Instrument.withReference,physicalNative,
    actual_joint_operator,Fintype.sum_prod_type,Fintype.sum_unique]

theorem physical_joint_recorded_entry (ρ : Density (R × Quad)) (h g : History) (i j : R × Quad) :
    ((physicalNative.withReference R).recorded.apply ρ).matrix (h,i) (g,j)=
      ((ParallelXX.joint.withReference R).recorded.apply ρ).matrix (chart h,i) (chart g,j) := by
  rw [Instrument.recorded_entry,Instrument.recorded_entry,physical_joint_branch]
  simp only [chart.injective.eq_iff]

/-- Actual selective native Kraus refine the target tag, on every physical input. -/
theorem target_refinement (h : History) (t : Qubit) :
    (physicalNative.withReference R).op h ()*
      ((1 : CMatrix R R) ⊗ₖ ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t))=
        if t=ParallelXX.parity (chart h).2 then (physicalNative.withReference R).op h () else 0 := by
  change ((1 : CMatrix R R) ⊗ₖ relocate wireChart
    (programWord MultiInstruction.instrument nativeWord h))*_=_
  rw [actual_joint_operator]
  simpa only [Instrument.withReference,physicalNative,actual_joint_operator] using
    ParallelXX.reference_refines_target (R:=R) (chart h) t ((),())

/-- Target-first operation adds only a redundant TAG to this actual native joint program. -/
theorem target_first_branch (ρ : Density (R × Quad)) (t : Qubit) (h : History) :
    (((partnerLuders.withReference (Qubit × Qubit)).withReference R).comp
      (physicalNative.withReference R)).branch (t,h) ρ.matrix=
        if t=ParallelXX.parity (chart h).2 then (physicalNative.withReference R).branch h ρ.matrix else 0 := by
  simp only [Instrument.branch,krausMap,Instrument.comp,Fintype.sum_prod_type,Fintype.sum_unique]
  change (((physicalNative.withReference R).op h ()*
    ((1 : CMatrix R R) ⊗ₖ ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t)))*ρ.matrix)*
      (((physicalNative.withReference R).op h ()*
    ((1 : CMatrix R R) ⊗ₖ ((1 : CMatrix (Qubit × Qubit) _) ⊗ₖ partnerPOVM.effect t)))ᴴ)=_
  rw [target_refinement]
  split <;> simp_all [Instrument.branch,krausMap,Fintype.sum_unique]

theorem target_first_recorded_entry (ρ : Density (R × Quad)) (t s : Qubit)
    (h g : History) (i j : R × Quad) :
    ((((partnerLuders.withReference (Qubit × Qubit)).withReference R).comp
      (physicalNative.withReference R)).recorded.apply ρ).matrix ((t,h),i) ((s,g),j)=
        if (t,h)=(s,g) then if t=ParallelXX.parity (chart h).2 then
          ((physicalNative.withReference R).recorded.apply ρ).matrix (h,i) (g,j) else 0 else 0 := by
  rw [Instrument.recorded_entry,target_first_branch]
  by_cases he : (t,h)=(s,g)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    by_cases ht : t=ParallelXX.parity (chart h).2 <;> simp [ht,Instrument.recorded_entry]
  · simp [he]

/-- Actual named code to the SAME Bell/exterior raw-recorded instrument. -/
theorem code_joint_recorded_entry (cap : ℕ) (ρ : Density (R × Basis W))
    (h g : History) (r s : R) (x y : Basis W) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference R).recorded.apply ρ).matrix
        ((((),h),()),(r,NamedXX.selectAll x)) ((((),g),()),(s,NamedXX.selectAll y))=
      ((ParallelXX.joint.withReference R).recorded.apply
        (ρ.reindex (Equiv.prodCongr (Equiv.refl R) wireChart))).matrix
          (chart h,(r,wireChart x)) (chart g,(s,wireChart y)) := by
  rw [code_retained_recorded_entry,physical_joint_recorded_entry]

/-- SAME originalFull d 2 with all E_F retained, not a fitted replacement source. -/
def originalInput (d : Bool) : Density (Basis Unit × Basis W) :=
  (ParallelXX.originalReferenceSource d).reindex (Equiv.prodCongr (Equiv.refl _) wireChart.symm)

theorem original_source_return (d : Bool) :
    (originalInput d).reindex (Equiv.prodCongr (Equiv.refl (Basis Unit)) wireChart)=
      ParallelXX.originalReferenceSource d := by
  simpa only [originalInput,Equiv.prodCongr_symm,Equiv.refl_symm,Equiv.symm_symm] using
    density_reindex_symm (ParallelXX.originalReferenceSource d)
      (Equiv.prodCongr (Equiv.refl (Basis Unit)) wireChart.symm)

theorem original_code_return (cap : ℕ) (d : Bool) (h g : History)
    (r s : Basis Unit) (x y : Basis W) :
    (((realizedProgram (code cap).1.val (code cap).2.1.val (code cap).2.2.1).withReference (Basis Unit)).recorded.apply
      (originalInput d)).matrix ((((),h),()),(r,NamedXX.selectAll x)) ((((),g),()),(s,NamedXX.selectAll y))=
      ((physicalNative.withReference (Basis Unit)).recorded.apply
        (ParallelXX.originalReferenceSource d)).matrix
          (h,(r,wireChart x)) (g,(s,wireChart y)) :=
  by rw [code_retained_recorded_entry,original_source_return]

theorem original_target_first_return (d : Bool) (t s : Qubit) (h g : History)
    (i j : Basis Unit × Quad) :
    ((((partnerLuders.withReference (Qubit × Qubit)).withReference (Basis Unit)).comp
      (physicalNative.withReference (Basis Unit))).recorded.apply
        (ParallelXX.originalReferenceSource d)).matrix ((t,h),i) ((s,g),j)=
      if (t,h)=(s,g) then if t=ParallelXX.parity (chart h).2 then
        ((physicalNative.withReference (Basis Unit)).recorded.apply
          (ParallelXX.originalReferenceSource d)).matrix (h,i) (g,j) else 0 else 0 :=
  target_first_recorded_entry _ _ _ _ _ _ _

end SixBirdsBH.Exploration.PartnerHistory.CombinedNative
