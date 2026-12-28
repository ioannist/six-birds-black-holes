import SixBirdsBH.Access.JointExteriorReadout

noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def jointRawInput (d : Bool) : Density (Basis (Fin 3)) := (jointDensity d).reindex jointBasis.symm
def tripleParity (p : ThreeQubits) : Bool :=
  decide (p.1=1) ^^ (decide (p.2.1=1) ^^ decide (p.2.2=1))

theorem joint_raw_matrix (d : Bool) :
    (jointRawInput d).matrix=(1/8 : ℂ) • ∑ m : Fin 8,jointWeight d m • (jointOutputPauli m).matrix := by
  change relocate jointBasis.symm (jointDensity d).matrix=_
  rw [joint_density_expansion,relocate_symm]

theorem joint_xxx_probability (d : Bool) (h : Basis (Fin 3)) :
    outcomeProbability (tomographyPOVM (fun _ : Fin 3 => (1 : Fin 4))) h (jointRawInput d)=
      if tripleParity (jointBasis h)=d then 1/4 else 0 := by
  obtain ⟨⟨a,b,c⟩,rfl⟩ := jointBasis.symm.surjective h
  unfold outcomeProbability
  rw [joint_raw_matrix,Matrix.mul_smul,Matrix.mul_sum,Matrix.trace_smul,Matrix.trace_sum]
  simp only [Matrix.mul_smul,Matrix.trace_smul,tomographyPOVM,Pauli.matrix,
    ← FiniteTensor.matrix_mul,FiniteTensor.trace_matrix]
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [jointWeight,jointMask,jointOutputPauli,jointBits,phase,qubitPauli,xMatrix,zMatrix,
      localTomographyPOVM,SixBirdsBH.Examples.xPOVM_entry,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_succ,Fin.prod_univ_succ,Matrix.one_apply,Qubit,Complex.I_sq,
      jointBasis,tripleParity,Matrix.vecHead,Matrix.vecTail] <;> decide

def jointXXXProgram := tomographyProgram (0 : Fin 3) (fun _ : Fin 3 => (1 : Fin 4))
def jointXXXChart : MultiHistory jointXXXProgram ≃ ThreeQubits :=
  (tomographyOutcome (0 : Fin 3) (fun _ : Fin 3 => (1 : Fin 4))).trans jointBasis
def jointXXXReadout (h : MultiHistory jointXXXProgram) : Bool := tripleParity (jointXXXChart h)

theorem joint_xxx_program_probability (d : Bool) (h : MultiHistory jointXXXProgram) :
    (multiProgram jointXXXProgram).probability h (jointRawInput d)=
      if jointXXXReadout h=d then 1/4 else 0 := by
  change (multiProgram (tomographyProgram (0 : Fin 3) (fun _ : Fin 3 => (1 : Fin 4)))).probability h
    (jointRawInput d)=_
  rw [tomography_probability,joint_xxx_probability]
  rfl

theorem joint_xxx_readout (d : Bool) :
    multiReadout jointXXXProgram jointXXXReadout (jointRawInput d)=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : MultiHistory jointXXXProgram,if jointXXXReadout h=b then
    (multiProgram jointXXXProgram).probability h (jointRawInput d) else 0)=_
  simp_rw [joint_xxx_program_probability]
  change (∑ h : MultiHistory jointXXXProgram,if tripleParity (jointXXXChart h)=b then
    (if tripleParity (jointXXXChart h)=d then (1/4 : ℝ) else 0) else 0)=_
  rw [jointXXXChart.sum_comp (fun p : ThreeQubits => if tripleParity p=b then
    (if tripleParity p=d then (1/4 : ℝ) else 0) else 0)]
  cases d <;> cases b <;>
    norm_num [FiniteLaw.point,tripleParity,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> decide

theorem joint_xxx_depth : multiDepth jointXXXProgram=1 := by
  simp [jointXXXProgram,tomographyProgram,tomographyGate,framedProgram,multiDepth]

theorem joint_xxx_resources : multiMeasurementRounds jointXXXProgram=1 ∧
    multiGateDepth jointXXXProgram=0 ∧ multiTCount jointXXXProgram=0 := by
  simp [jointXXXProgram,tomographyProgram,tomographyGate,framedProgram,multiMeasurementRounds,
    multiGateDepth,multiTCount,MultiInstruction.isGate,MultiInstruction.tCount]

def jointXXXCode : MultiCode (Fin 3) Bool 0 1 :=
  ⟨⟨0,by omega⟩,⟨jointXXXProgram,(@mem_multiBoundedWords (AncillaWires (Fin 3) 0)
    (ancillaWireFintype 0) (ancillaWireDecidable 0) jointXXXProgram 1).mpr
      (le_of_eq joint_xxx_depth)⟩,∅,jointXXXReadout⟩

theorem joint_xxx_code_readout (d : Bool) :
    codeReadout jointXXXCode (jointRawInput d)=FiniteLaw.point d := by
  change realizedReadout 0 jointXXXProgram ∅ jointXXXReadout (jointRawInput d)=_
  rw [zero_ancilla_readout]
  exact joint_xxx_readout d

theorem original_joint_xxx_readout (d : Bool) :
    codeReadout jointXXXCode
      (((jointSchedule.atCut (phaseInitial d) 2).reindex phaseCutChart).reindex jointBasis.symm)=FiniteLaw.point d := by
  rw [joint_actual_cut_return]
  exact joint_xxx_code_readout d

end SixBirdsBH.Access
