import SixBirdsBH.Decoding.ClassicalReadout
import SixBirdsBH.Instruments.Parallel
import SixBirdsBH.Examples.ClassicalConverseControls

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments SixBirdsBH.Adequacy

theorem original_hadamard_one_measurement : MeasurementAtRounds oneClassicalRadiation 1 :=
  (original_diary_measurement_minimum 1).mpr le_rfl

theorem original_hadamard_no_zero_measurement : ¬MeasurementAtRounds oneClassicalRadiation 0 := by
  rw [original_diary_measurement_minimum]
  omega

theorem formation_recorded_instrument :
    ∃ M : Instrument (Basis (Selected (accessSet (order:=coherentFormationOrder) (terminalClock 2) ∅)))
      (Basis (Selected (accessSet (order:=coherentFormationOrder) (terminalClock 2) ∅)))
      (Option (Unit → Bool)) Unit,
      ∀ (d : Unit → Bool) (f : Unit → Bool),
        M.recorded.apply (classicalAccessDensity coherentFormationSchedule (terminalClock 2) ∅ d f)=
          (basisState (some d)).tensor (classicalAccessDensity coherentFormationSchedule (terminalClock 2) ∅ d f) :=
  classical_recorded_instrument _ _ _
    ((classicalXi_zero_iff_descriptive _ _ _).mp formation_classical_physical_bridge)

theorem two_diary_recorded_instrument :
    ∃ M : Instrument (Basis (Selected (accessSet (order:=twoDiaryConverseOrder) (terminalClock 3) ∅)))
      (Basis (Selected (accessSet (order:=twoDiaryConverseOrder) (terminalClock 3) ∅)))
      (Option (Fin 2 → Bool)) Unit,
      ∀ (d : Fin 2 → Bool) (f : Unit → Bool),
        M.recorded.apply (classicalAccessDensity twoDiaryConverseSchedule (terminalClock 3) ∅ d f)=
          (basisState (some d)).tensor (classicalAccessDensity twoDiaryConverseSchedule (terminalClock 3) ∅ d f) :=
  classical_recorded_instrument _ _ _
    ((classicalXi_zero_iff_descriptive _ _ _).mp two_diary_terminal_classical_return.1)

theorem xPOVM_entry (b i j : Qubit) :
    xPOVM.effect b i j=if i=j then (1/2 : ℂ) else if b=0 then 1/2 else -(1/2) := by
  have hc : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hstar : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  change (hUnitary*zPOVM.effect b*hUnitaryᴴ) i j=_
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [zPOVM,hUnitary,OneGate.matrix,SingleClifford.matrix,
      basisState,Density.pure,Matrix.vecMulVec,
      Fin.sum_univ_succ,Qubit,hstar,hc]

theorem zx_order_sensitive :
    (MeasurementAxis.z.instrument.comp MeasurementAxis.x.instrument).probability (1,0) (basisState 0)=0 ∧
      (MeasurementAxis.x.instrument.comp MeasurementAxis.z.instrument).probability (0,1) (basisState 0)=1/4 := by
  constructor <;>
    norm_num [Instrument.probability,Instrument.comp_branch,luders_branch,MeasurementAxis.instrument,
      MeasurementAxis.povm,xPOVM_entry,zPOVM,Matrix.trace,Matrix.mul_apply,basisState,Density.pure,
      Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]

def resetZ : Instrument Qubit Qubit Qubit Unit where
  op b _ i j := if i=0 ∧ j=b then 1 else 0
  complete := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,Qubit]

theorem resetZ_same_probabilities (b : Qubit) (ρ : Density Qubit) :
    resetZ.probability b ρ=MeasurementAxis.z.instrument.probability b ρ := by
  fin_cases b <;>
    simp [Instrument.probability,Instrument.branch,krausMap,resetZ,MeasurementAxis.instrument,luders,
      MeasurementAxis.povm,zPOVM,Matrix.trace,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      basisState,Density.pure,Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]

theorem resetZ_different_continuation :
    (resetZ.comp MeasurementAxis.z.instrument).probability (1,0) (basisState 1)=1 ∧
      (MeasurementAxis.z.instrument.comp MeasurementAxis.z.instrument).probability (1,0) (basisState 1)=0 := by
  constructor <;>
    simp only [Instrument.probability,Instrument.comp_branch] <;>
    norm_num [Instrument.branch,krausMap,resetZ,
      MeasurementAxis.instrument,luders,MeasurementAxis.povm,zPOVM,Matrix.trace,Matrix.mul_apply,
      Matrix.conjTranspose_apply,basisState,Density.pure,Matrix.vecMulVec,Fin.sum_univ_succ,Qubit]


/-- Actual compatible local Z instruments, with both classical outcomes kept. -/
def jointZ : Instrument (Qubit × Qubit) (Qubit × Qubit) (Qubit × Qubit) (Unit × Unit) :=
  (luders (leftPOVM zPOVM) (leftPOVM_projective zPOVM zPOVM_projective)).comp
    (luders (rightPOVM zPOVM) (rightPOVM_projective zPOVM zPOVM_projective))

theorem jointZ_basis_probability (a b u v : Qubit) :
    jointZ.probability (u,v) (basisState (a,b))=if (u,v)=(a,b) then 1 else 0 := by
  unfold Instrument.probability jointZ
  rw [disjoint_joint_branch zPOVM zPOVM zPOVM_projective zPOVM_projective]
  fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;>
    norm_num [zPOVM,Matrix.trace,Matrix.mul_apply,Matrix.kronecker_apply,
      basisState,Density.pure,Matrix.vecMulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem jointZ_basis_law (a b : Qubit) :
    jointZ.outcomeLaw (basisState (a,b))=FiniteLaw.point (a,b) := by
  apply FiniteLaw.ext
  intro p
  exact jointZ_basis_probability a b p.1 p.2

theorem jointZ_xor_readout (a b : Qubit) :
    (jointZ.outcomeLaw (basisState (a,b))).push (fun p => decide (p.1≠p.2))=
      FiniteLaw.point (decide (a≠b)) := by
  rw [jointZ_basis_law]
  apply FiniteLaw.ext
  intro y
  fin_cases a <;> fin_cases b <;> cases y <;>
    norm_num [FiniteLaw.push,FiniteLaw.point,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> decide

def xorTarget (p : Bool × Bool) : Bool := Bool.xor p.1 p.2

theorem xor_not_first_record : ¬∃ f : Bool → Bool,∀ p,f p.1=xorTarget p := by
  rintro ⟨f,h⟩
  have h0 := h (false,false)
  have h1 := h (false,true)
  simp [xorTarget] at h0 h1
  rw [h0] at h1
  contradiction

theorem xor_not_second_record : ¬∃ f : Bool → Bool,∀ p,f p.2=xorTarget p := by
  rintro ⟨f,h⟩
  have h0 := h (false,false)
  have h1 := h (true,false)
  simp [xorTarget] at h0 h1
  rw [h0] at h1
  contradiction

theorem xor_joint_record_return : ∃ f : (Bool × Bool) → Bool,∀ p,f p=xorTarget p :=
  ⟨xorTarget,fun _ => rfl⟩

end SixBirdsBH.Examples
