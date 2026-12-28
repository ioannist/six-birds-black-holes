import SixBirdsBH.Adequacy.ClassicalPrimaryConverse
import SixBirdsBH.Examples.ClassicalAdequacyControls
import SixBirdsBH.Examples.PrimaryConverseControls

noncomputable section
open scoped Matrix
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsBH.Adequacy

theorem one_diary_initial_classical_residual_nonzero : classicalPhysicalXi oneDiarySchedule 0 ∅≠0 := by
  intro h
  have hz := (classicalXi_radiation_zero_iff_budget oneDiarySchedule 0).mp h
  rw [one_diary_classical_budget_initial.2] at hz
  contradiction

theorem one_diary_exact_classical_transition (c : EvaporationClock 1) :
    classicalPhysicalXi oneDiarySchedule c ∅=0 ↔ 1≤c.val := by
  rw [classicalXi_radiation_zero_iff_after_collapse,one_diary_classical_collapse.2]

theorem formation_primary_classical_converse (c : EvaporationClock 2)
    (J : Finset (ClassicalWires Unit Unit (Fin 0))) :
    classicalPhysicalXi coherentFormationSchedule c J=0 ↔ ClassicalOperational coherentFormationSchedule c J :=
  classicalXi_zero_iff_operational _ _ _

theorem formation_purified_average_return (c : EvaporationClock 2)
    (J : Finset (ClassicalWires Unit Unit (Fin 0))) (d : Unit → Bool) :
    selectedDensity (accessSet (order:=coherentFormationOrder) c J)
      (coherentFormationSchedule.state (classicalFormationPurified (F:=Unit) (Z:=Fin 0) d) c.val)=
        averagedClassicalAccessDensity coherentFormationSchedule c J d :=
  classical_purified_access_return _ _ _ _

theorem empty_classical_primary_converse : classicalPhysicalXi emptyBudgetSchedule 0 ∅=0 ∧
    ClassicalOperational emptyBudgetSchedule 0 ∅ :=
  ⟨empty_classical_physical_bridge,(classicalXi_zero_iff_operational _ _ _).mp empty_classical_physical_bridge⟩

theorem two_diary_initial_classical_residual_nonzero : classicalPhysicalXi twoDiaryConverseSchedule 0 ∅≠0 := by
  intro h
  have hz := (classicalXi_radiation_zero_iff_budget twoDiaryConverseSchedule 0).mp h
  have hi : operationalBudget twoDiaryConverseSchedule 0=2 := by
    simpa using operationalBudget_initial twoDiaryConverseSchedule
  omega

theorem two_diary_terminal_classical_return : classicalPhysicalXi twoDiaryConverseSchedule (terminalClock 3) ∅=0 ∧
    ClassicalOperational twoDiaryConverseSchedule (terminalClock 3) ∅ := by
  have hz := (classicalXi_radiation_zero_iff_budget _ _).mpr (classical_budgets_terminal twoDiaryConverseSchedule).2
  exact ⟨hz,(classicalXi_zero_iff_operational _ _ _).mp hz⟩

/-- The general CPTP control's actual averaged states fail the primary pair
law. Thus the new theorem's common-source input has substantive content. -/
theorem noisyBit_averaged_pair_law_fails :
    ¬(noisyBitStates false=noisyBitStates true ∨
      (noisyBitStates false).matrix*(noisyBitStates true).matrix=0) := by
  rintro (he | ho)
  · have hh := congrArg (fun ρ : Density Qubit => ρ.matrix 0 0) he
    norm_num [noisyBitStates_entry] at hh
  · have hh := congrArg (fun M : CMatrix Qubit Qubit => M 0 0) ho
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,noisyBitStates_entry,Qubit] at hh

theorem general_classical_boundary_retained :
    SixBirdsNeedles.XiCore.xi diagonalQubitProbe noisyBitDiagonalProbe=0 ∧
      ¬OperationalClassicalRecovery noisyBitStates id := general_classical_converse_fails

end SixBirdsBH.Examples
