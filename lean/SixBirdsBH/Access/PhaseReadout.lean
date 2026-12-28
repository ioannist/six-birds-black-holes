import SixBirdsBH.Access.PhaseCuts
import SixBirdsBH.Access.OperationalQuotient

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding

def phasePairInput (d : Bool) : Density (Basis Bool) := (phaseBell d).reindex twoBasisEquiv.symm

def phaseProgram := tomographyProgram false (fun _ : Bool => (1 : Fin 4))
def phaseOutputChart : MultiHistory phaseProgram ≃ (Qubit × Qubit) :=
  (tomographyOutcome false (fun _ : Bool => (1 : Fin 4))).trans twoBasisEquiv

def phaseReadout (h : MultiHistory phaseProgram) : Bool :=
  decide ((phaseOutputChart h).1≠(phaseOutputChart h).2)

theorem pair_x_tomography_probability (ρ : Density (Qubit × Qubit)) (b : Basis Bool) :
    outcomeProbability (tomographyPOVM (fun _ : Bool => (1 : Fin 4))) b (ρ.reindex twoBasisEquiv.symm)=
      pairX.probability (b false,b true) ρ := by
  have he : relocate twoBasisEquiv ((tomographyPOVM (fun _ : Bool => (1 : Fin 4))).effect b)=
      xPOVM.effect (b false) ⊗ₖ xPOVM.effect (b true) := by
    ext ⟨a,c⟩ ⟨d,e⟩
    simp [relocate,tomographyPOVM,localTomographyPOVM,FiniteTensor.matrix,Fintype.prod_bool,twoBasisEquiv,
      Matrix.kronecker_apply,mul_comm]
  have ht := SixBirdsBH.Decoding.trace_relocate twoBasisEquiv
    ((tomographyPOVM (fun _ : Bool => (1 : Fin 4))).effect b*(ρ.reindex twoBasisEquiv.symm).matrix)
  rw [relocate_mul,he,show (ρ.reindex twoBasisEquiv.symm).matrix=relocate twoBasisEquiv.symm ρ.matrix from rfl,
    relocate_inverse] at ht
  unfold outcomeProbability Instrument.probability pairX
  rw [disjoint_joint_branch xPOVM xPOVM xPOVM_projective xPOVM_projective,Matrix.trace_mul_cycle,
    ← Matrix.mul_kronecker_mul,xPOVM_projective,xPOVM_projective]
  exact (congrArg Complex.re ht).symm

theorem phase_program_probability (d : Bool) (h : MultiHistory phaseProgram) :
    (multiProgram phaseProgram).probability h (phasePairInput d)=if phaseReadout h=d then 1/2 else 0 := by
  change (multiProgram (tomographyProgram false (fun _ : Bool => (1 : Fin 4)))).probability h
    ((phaseBell d).reindex twoBasisEquiv.symm)=_
  rw [tomography_probability,pair_x_tomography_probability,phase_joint_x_probability]
  rfl

theorem phase_program_readout (d : Bool) :
    multiReadout phaseProgram phaseReadout (phasePairInput d)=FiniteLaw.point d := by
  apply FiniteLaw.ext
  intro b
  change (∑ h : MultiHistory phaseProgram,if phaseReadout h=b then
    (multiProgram phaseProgram).probability h (phasePairInput d) else 0)=_
  simp_rw [phase_program_probability]
  change (∑ h : MultiHistory phaseProgram,if decide ((phaseOutputChart h).1≠(phaseOutputChart h).2)=b then
    (if decide ((phaseOutputChart h).1≠(phaseOutputChart h).2)=d then (1/2 : ℝ) else 0) else 0)=_
  rw [phaseOutputChart.sum_comp (fun p : Qubit × Qubit => if decide (p.1≠p.2)=b then
    (if decide (p.1≠p.2)=d then (1/2 : ℝ) else 0) else 0)]
  cases d <;> cases b <;>
    norm_num [FiniteLaw.point,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> decide

theorem phase_program_depth : multiDepth phaseProgram=1 := by
  simp [phaseProgram,tomographyProgram,tomographyGate,framedProgram,multiDepth]

theorem phase_program_resources :
    multiMeasurementRounds phaseProgram=1 ∧ multiGateDepth phaseProgram=0 ∧ multiTCount phaseProgram=0 := by
  simp [phaseProgram,tomographyProgram,tomographyGate,framedProgram,multiMeasurementRounds,
    multiGateDepth,multiTCount,MultiInstruction.isGate,MultiInstruction.tCount]

def phaseCode : MultiCode Bool Bool 0 1 :=
  ⟨⟨0,by omega⟩,⟨phaseProgram,(@mem_multiBoundedWords (AncillaWires Bool 0)
    (ancillaWireFintype 0) (ancillaWireDecidable 0) phaseProgram 1).mpr
      (le_of_eq phase_program_depth)⟩,∅,phaseReadout⟩

theorem phase_code_readout (d : Bool) : codeReadout phaseCode (phasePairInput d)=FiniteLaw.point d := by
  change realizedReadout 0 phaseProgram ∅ phaseReadout (phasePairInput d)=_
  rw [zero_ancilla_readout]
  exact phase_program_readout d

/-- The same admitted word and free readout recover both original phase
inputs after taking the actual AB marginal of their joint-access cut. -/
theorem original_phase_joint_readout (d : Bool) :
    multiReadout phaseProgram phaseReadout
      ((infallView ((phaseSchedule.atCut (phaseInitial d) 2).reindex phaseCutChart)).reindex twoBasisEquiv.symm)=
        FiniteLaw.point d := by
  rw [phase_actual_cut_return,phase_infall_pair]
  exact phase_program_readout d

theorem phase_single_record_marginals (d : Bool) (b : Qubit) :
    (∑ a,pairX.probability (b,a) (infallView ((phaseSchedule.atCut (phaseInitial d) 2).reindex phaseCutChart)))=1/2 ∧
    (∑ a,pairX.probability (a,b) (infallView ((phaseSchedule.atCut (phaseInitial d) 2).reindex phaseCutChart)))=1/2 := by
  rw [phase_actual_cut_return,phase_infall_pair]
  exact phase_x_marginals_uniform d b

end SixBirdsBH.Access
