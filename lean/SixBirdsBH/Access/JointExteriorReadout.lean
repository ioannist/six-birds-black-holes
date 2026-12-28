import SixBirdsBH.Access.JointLowerBound
import SixBirdsBH.Access.TomographyProjectors
import SixBirdsBH.Decoding.QuantumOneSource

noncomputable section
set_option maxHeartbeats 1000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def jointYYProgram := tomographyProgram false (fun _ : Bool => (2 : Fin 4))
def jointYYChart : MultiHistory jointYYProgram ≃ (Qubit × Qubit) :=
  (tomographyOutcome false (fun _ : Bool => (2 : Fin 4))).trans twoBasisEquiv
def jointYYReadout (h : MultiHistory jointYYProgram) : Bool :=
  decide ((jointYYChart h).1≠(jointYYChart h).2)

theorem tomography_pair_effect (s : Bool → Fin 4) (h : Basis Bool) :
    relocate twoBasisEquiv ((tomographyPOVM s).effect h)=
      (localTomographyPOVM (s false)).effect (h false) ⊗ₖ
        (localTomographyPOVM (s true)).effect (h true) := by
  ext ⟨a,b⟩ ⟨c,e⟩
  simp [relocate,tomographyPOVM,FiniteTensor.matrix_apply,twoBasisEquiv,
    Fintype.prod_bool,Matrix.kronecker_apply,mul_comm]

theorem joint_yy_probability (d : Bool) (h : Basis Bool) :
    outcomeProbability (tomographyPOVM (fun _ : Bool => (2 : Fin 4))) h (jointExteriorInput d)=
      if decide (h false≠h true)=d then 1/2 else 0 := by
  have ht := trace_relocate twoBasisEquiv
    ((tomographyPOVM (fun _ : Bool => (2 : Fin 4))).effect h*(jointExteriorInput d).matrix)
  rw [relocate_mul,tomography_pair_effect] at ht
  change Matrix.trace (_*relocate twoBasisEquiv (relocate twoBasisEquiv.symm
    (exteriorView (jointDensity d)).matrix))=_ at ht
  rw [relocate_inverse,joint_exterior_matrix,local_tomography_effect 2 (by decide),
    local_tomography_effect 2 (by decide)] at ht
  rw [show localPauli 2=yMatrix from rfl] at ht
  unfold outcomeProbability
  rw [← ht]
  generalize h false=a,h true=b
  cases d <;> fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,yMatrix,
      Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit,Complex.I_sq]

theorem joint_yy_program_probability (d : Bool) (h : MultiHistory jointYYProgram) :
    (multiProgram jointYYProgram).probability h (jointExteriorInput d)=
      if jointYYReadout h=d then 1/2 else 0 := by
  change (multiProgram (tomographyProgram false (fun _ : Bool => (2 : Fin 4)))).probability h
    (jointExteriorInput d)=_
  rw [tomography_probability,joint_yy_probability]
  rfl

theorem joint_yy_readout (d : Bool) :
    multiReadout jointYYProgram jointYYReadout (jointExteriorInput d)=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : MultiHistory jointYYProgram,if jointYYReadout h=b then
    (multiProgram jointYYProgram).probability h (jointExteriorInput d) else 0)=_
  simp_rw [joint_yy_program_probability]
  change (∑ h : MultiHistory jointYYProgram,if decide ((jointYYChart h).1≠(jointYYChart h).2)=b then
    (if decide ((jointYYChart h).1≠(jointYYChart h).2)=d then (1/2 : ℝ) else 0) else 0)=_
  rw [jointYYChart.sum_comp (fun p : Qubit × Qubit => if decide (p.1≠p.2)=b then
    (if decide (p.1≠p.2)=d then (1/2 : ℝ) else 0) else 0)]
  cases d <;> cases b <;>
    norm_num [FiniteLaw.point,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> decide

theorem joint_yy_depth : multiDepth jointYYProgram=2 := by
  simp [jointYYProgram,tomographyProgram,tomographyGate,framedProgram,multiDepth]

theorem joint_yy_resources : multiMeasurementRounds jointYYProgram=1 ∧ multiGateDepth jointYYProgram=1 := by
  simp [jointYYProgram,tomographyProgram,tomographyGate,framedProgram,multiMeasurementRounds,
    multiGateDepth,MultiInstruction.isGate]

def jointYYCode : MultiCode Bool Bool 0 2 :=
  ⟨⟨0,by omega⟩,⟨jointYYProgram,(@mem_multiBoundedWords (AncillaWires Bool 0)
    (ancillaWireFintype 0) (ancillaWireDecidable 0) jointYYProgram 2).mpr
      (le_of_eq joint_yy_depth)⟩,∅,jointYYReadout⟩

theorem joint_yy_code_readout (d : Bool) :
    codeReadout jointYYCode (jointExteriorInput d)=FiniteLaw.point d := by
  change realizedReadout 0 jointYYProgram ∅ jointYYReadout (jointExteriorInput d)=_
  rw [zero_ancilla_readout]
  exact joint_yy_readout d

end SixBirdsBH.Access
