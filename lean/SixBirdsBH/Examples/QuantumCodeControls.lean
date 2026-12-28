import SixBirdsBH.Decoding.QuantumCompiler
import SixBirdsBH.Decoding.QuantumZeroScope
import SixBirdsBH.Examples.ClassicalConverseControls

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding

/-- A nontrivial original H evaporation source is recovered by its actual
compiled inverse quantum code, with zero measurement rounds. -/
theorem one_diary_compiled_coherent :
    QuantumExactSuccess (terminalPurifiedInput oneDiarySchedule) (terminalQuantumCode oneDiarySchedule) :=
  terminal_quantum_code_purified oneDiarySchedule

theorem one_diary_compiled_coherent_cost :
    multiDepth (terminalQuantumProgram oneDiarySchedule)=1 ∧
      multiMeasurementRounds (terminalQuantumProgram oneDiarySchedule)=0 ∧
        multiTCount (terminalQuantumProgram oneDiarySchedule)=0 := by
  have h := terminal_quantum_resources oneDiarySchedule
  exact ⟨h.1.trans (by rfl),h.2.2.2.1,h.2.2.2.2⟩

theorem two_diary_compiled_coherent :
    QuantumExactSuccess (terminalPurifiedInput twoDiaryConverseSchedule) (terminalQuantumCode twoDiaryConverseSchedule) :=
  terminal_quantum_code_purified twoDiaryConverseSchedule

theorem formation_compiled_coherent :
    ∀ f : Unit → Bool,QuantumExactSuccess (terminalConditionedQuantum coherentFormationSchedule f)
      (terminalQuantumCode coherentFormationSchedule) := terminal_quantum_code_uniform coherentFormationSchedule

theorem changed_coherent_tolerance_control :
    QuantumApproxAt unitQuantumSource 1 0 (3/4) ∧ ¬QuantumExactAt unitQuantumSource 1 0 ∧
      ¬OneApproxAtDepth oneTerminalSource 0 (3/4) :=
  ⟨old_fixed_output_tolerance_not_portable.1,unit_no_zero_exact,old_fixed_output_tolerance_not_portable.2⟩

/-- A bit flip can improve the original H overlap, but it is a charged gate,
not a zero-instruction output-wire chart. -/
theorem charged_bit_flip_fidelity_half :
    quantumBellFidelity (quantumCodeRun (unitGateCode .x) unitQuantumSource)=1/2 := by
  rw [unit_bell_fidelity_chart,unit_gate_code_chart,unit_source_chart,oneTerminalSource_encoded]
  change oneBellFidelity (oneRun [.x] (oneRun [.h] (bellDensity Qubit)))=_
  rw [← oneRun_append]
  change oneBellFidelity (oneEncodedBell [.h,.x])=_
  have hs : (starRingEnd ℂ) hadamardCoefficient=hadamardCoefficient := hadamardCoefficient_star
  have hc : hadamardCoefficient*hadamardCoefficient=(1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hcr := congrArg Complex.re hc
  norm_num [Complex.mul_re] at hcr
  norm_num [oneBellFidelity,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
    oneEncodedBell_entry,bell_density_entry,oneWordMatrix,OneGate.matrix,SingleClifford.matrix,
    xMatrix,Qubit,hs,hc]
  nlinarith [hcr]

end SixBirdsBH.Examples
