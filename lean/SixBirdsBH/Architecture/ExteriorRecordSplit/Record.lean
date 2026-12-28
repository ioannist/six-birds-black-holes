import SixBirdsBH.Architecture.ExteriorRecordSplit.Source

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Architecture.ExteriorRecordSplit
open SixBirdsQGGR SixBirdsBH.Access SixBirdsBH.Evaporation
open SixBirdsBH.Recovery SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
open SixBirdsBH.Architecture.NativeTomography
open SixBirdsBH.Decoding.PartialCut.TerminalBit
set_option maxHeartbeats 2400000

/-- One fixed physical setting, chosen before either diary input. -/
def setting (r : W) : Fin 4 := if r.val=phaseC then 3 else 1
def gatePrefix : List (GateLayer W) := layers setting
def recordWord : List (MultiInstruction W) := terminalZProgram radiationA gatePrefix
def parity (b : Basis W) : Bool := tripleParity (terminalChart b)
def recordLaw (d : Bool) : FiniteLaw Bool :=
  terminalZReadout radiationA gatePrefix parity (terminalSource d)

theorem setting_values : setting radiationA=1 ∧ setting radiationB=1 ∧ setting radiationC=3 := by
  decide

theorem product_wires (f : W → ℂ) : (∏ w,f w)=f radiationA*f radiationB*f radiationC := by
  have he := (terminalRadiation phaseOrder).symm.prod_comp f
  simpa [PhaseWires,ClassicalWires,Fintype.prod_sum_type,Fintype.prod_bool,
    radiationA,radiationB,radiationC,phaseA,phaseB,phaseC,mul_comm,mul_left_comm,mul_assoc] using he.symm

theorem chart_symm_A (a b c : Qubit) : terminalChart.symm (a,b,c) radiationA=a := rfl
theorem chart_symm_B (a b c : Qubit) : terminalChart.symm (a,b,c) radiationB=b := rfl
theorem chart_symm_C (a b c : Qubit) : terminalChart.symm (a,b,c) radiationC=c := rfl

def pairChart : Basis W ≃ ((Qubit × Qubit) × Qubit) :=
  terminalChart.trans (Equiv.prodAssoc Qubit Qubit Qubit).symm

theorem pair_source (d : Bool) :
    (terminalSource d).reindex pairChart=(phaseBell d).tensor (basisState (0 : Qubit)) := by
  unfold pairChart
  rw [← density_reindex_trans,terminal_source_return]
  unfold phaseTriple
  exact density_reindex_symm _ _

theorem setting_effect (b : Basis W) :
    relocate pairChart ((tomographyPOVM setting).effect b)=
      (xPOVM.effect (b radiationA) ⊗ₖ xPOVM.effect (b radiationB)) ⊗ₖ zPOVM.effect (b radiationC) := by
  ext ⟨⟨a,c⟩,e⟩ ⟨⟨f,g⟩,h⟩
  change (∏ w,(localTomographyPOVM (setting w)).effect (b w)
    (pairChart.symm ((a,c),e) w) (pairChart.symm ((f,g),h) w))=_
  rw [product_wires]
  simp only [setting_values.1,setting_values.2.1,setting_values.2.2,
    pairChart,Equiv.trans_apply,Equiv.prodAssoc_apply,
    chart_symm_A,chart_symm_B,chart_symm_C,Matrix.kronecker_apply]
  rfl

theorem pair_x_trace (d : Bool) (a b : Qubit) :
    Matrix.trace ((xPOVM.effect a ⊗ₖ xPOVM.effect b)*(phaseBell d).matrix)=
      if decide (a≠b)=d then (1/2 : ℂ) else 0 := by
  cases d <;> fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,
      Matrix.kronecker_apply,phase_bell_entry,SixBirdsBH.Examples.xPOVM_entry]

theorem zero_z_trace (c : Qubit) :
    Matrix.trace ((zPOVM.effect c)*(basisState (0 : Qubit)).matrix)=if c=0 then (1 : ℂ) else 0 := by
  fin_cases c <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ,Qubit,zPOVM,
      basisState,Density.pure,Matrix.vecMulVec]

/-- Actual complete full-Z law, with the ignored physical bits still measured. -/
theorem tomography_probability_source (d : Bool) (b : Basis W) :
    outcomeProbability (tomographyPOVM setting) b (terminalSource d)=
      if b radiationC=0 ∧ parity b=d then (1/2 : ℝ) else 0 := by
  have he:=trace_relocate pairChart (((tomographyPOVM setting).effect b)*(terminalSource d).matrix)
  rw [relocate_mul,setting_effect] at he
  have hs : relocate pairChart (terminalSource d).matrix=
      ((phaseBell d).tensor (basisState (0 : Qubit))).matrix := congrArg Density.matrix (pair_source d)
  rw [hs] at he
  change Matrix.trace (((xPOVM.effect (b radiationA) ⊗ₖ xPOVM.effect (b radiationB)) ⊗ₖ
    zPOVM.effect (b radiationC))*((phaseBell d).matrix ⊗ₖ (basisState (0 : Qubit)).matrix))=_ at he
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,pair_x_trace,zero_z_trace] at he
  unfold outcomeProbability
  rw [← he]
  have hab (a c : Qubit) : (decide (a=1) ^^ decide (c=1))=decide (a≠c) := by
    fin_cases a <;> fin_cases c <;> decide
  have hp : parity b=(decide (b radiationA≠b radiationB) ^^ decide (b radiationC=1)) := by
    unfold parity tripleParity
    rw [terminal_chart_apply]
    simpa only [Bool.xor_assoc] using congrArg
      (fun z : Bool => z ^^ decide (b radiationC=1)) (hab (b radiationA) (b radiationB))
  rw [hp]
  by_cases hc : b radiationC=0
  · simp [hc]
    split_ifs <;> norm_num
  · simp [hc]

theorem setting_no_y : ¬∃ w,setting w=2 := by
  rintro ⟨w,hw⟩
  have hn : setting w≠2 := by
    unfold setting
    split_ifs <;> decide
  exact hn hw

theorem h_wires_exact : hWires setting={radiationA,radiationB} := by
  ext w
  rcases wire_cases w with rfl | rfl | rfl <;>
    simp [hWires,setting,radiationA,radiationB,radiationC,phaseA,phaseB,phaseC,terminalRadiation]

theorem pair_nonempty : ({radiationA,radiationB} : Finset W).Nonempty := ⟨radiationA,by simp⟩

theorem prefix_literal : gatePrefix=[parallelLayer .h {radiationA,radiationB} pair_nonempty] := by
  unfold gatePrefix layers phaseLayers
  rw [show tomographyGate setting=none from dif_neg setting_no_y]
  simp only [Option.toList_none,List.nil_append]
  unfold SixBirdsBH.Architecture.NativeTomography.hLayers
  rw [h_wires_exact]
  simp [pair_nonempty]

theorem record_word_literal :
    recordWord=[.gates (parallelLayer .h {radiationA,radiationB} pair_nonempty),allZInstruction radiationA] := by
  unfold recordWord terminalZProgram
  rw [prefix_literal]
  rfl

theorem record_word_resources :
    multiGateDepth recordWord=1 ∧ multiMeasurementRounds recordWord=1 ∧
      multiDepth recordWord=2 ∧ multiGateCount recordWord=2 ∧ multiTCount recordWord=0 := by
  rw [record_word_literal]
  simp [multiGateDepth,multiMeasurementRounds,multiDepth,multiGateCount,multiTCount,
    MultiInstruction.isGate,MultiInstruction.gateCount,MultiInstruction.tCount,
    parallelLayer,allZInstruction,Finset.card_map,radiationA,radiationB,phaseA,phaseB,terminalRadiation,
    Finset.sum_map,PlacedGate.tCost,singleEmbedding]

theorem record_source_return (d : Bool) : recordLaw d=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : MultiHistory (terminalZProgram radiationA (layers setting)),
    if parity (terminalZOutcome radiationA (layers setting) h)=b then
      (multiProgram (terminalZProgram radiationA (layers setting))).probability h (terminalSource d) else 0)=_
  simp_rw [terminal_probability]
  let e : MultiHistory (terminalZProgram radiationA (layers setting)) ≃ Basis W :=
    terminalZOutcome radiationA (layers setting)
  calc
    _ = ∑ c : Basis W, if parity c=b then
        outcomeProbability (tomographyPOVM setting) c (terminalSource d) else 0 := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      simp_rw [tomography_probability_source]
      rw [← terminalChart.symm.sum_comp (fun c => if parity c=b then
        (if c radiationC=0 ∧ parity c=d then (1/2 : ℝ) else 0) else 0)]
      cases d <;> cases b <;>
        norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,parity,tripleParity,
          chart_symm_A,chart_symm_B,chart_symm_C,terminal_chart_apply,FiniteLaw.point]
/-- A SAME literal code and handler, before specialization to either source. -/
theorem actual_same_word_code : ∃ c : MultiCode W Bool 0 2,∀ ρ,
    codeReadout c ρ=terminalZReadout radiationA gatePrefix parity ρ := by
  have hp : gatePrefix.length≤1 := by rw [prefix_literal]; simp
  exact terminal_z_code_coverage radiationA gatePrefix 1 0 hp parity

#print axioms product_wires
#print axioms pair_source
#print axioms setting_effect
#print axioms tomography_probability_source
#print axioms prefix_literal
#print axioms record_word_literal
#print axioms record_word_resources
#print axioms record_source_return
#print axioms actual_same_word_code
end SixBirdsBH.Architecture.ExteriorRecordSplit
