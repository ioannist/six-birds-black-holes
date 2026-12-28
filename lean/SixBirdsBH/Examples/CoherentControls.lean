import SixBirdsBH.Recovery.CoherentFullAccess
import SixBirdsBH.Examples.BudgetControls

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery

theorem one_diary_coherent_terminal :
    CoherentRecovery (referenceAccess (coherentScheduleState oneDiarySchedule (terminalClock 1) ∅)) :=
  coherent_terminal_recovers oneDiarySchedule

def coherentFormationOrder : ClassicalWires Unit Unit (Fin 0) ≃ Fin 2 :=
  (Fintype.equivFin _).trans (finCongr (by simp [ClassicalWires]))
def coherentFormationSchedule : LegalSchedule coherentFormationOrder := idleSchedule coherentFormationOrder

/-- Nonempty diary and formation, with the same recovered channel for both
original formation values and with E_F kept inaccessible in its source. -/
theorem formation_uniform_coherent_terminal :
    UniformCoherentRecovery coherentFormationSchedule (terminalClock 2) ∅ := by
  obtain ⟨k,M,hM⟩ := coherent_terminal_recovers coherentFormationSchedule
  exact ⟨k,M,coherent_recovery_uniform_formation _ _ _ M hM⟩

theorem empty_coherent_boundary :
    CoherentRecovery (referenceAccess (coherentScheduleState emptyBudgetSchedule (terminalClock 0) ∅)) :=
  coherent_terminal_recovers emptyBudgetSchedule

def qubitDephasing : KrausFamily Qubit Qubit Qubit where
  op b i j := if i=b ∧ j=b then 1 else 0
  complete := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

def dephasedBell : Density (Qubit × Qubit) := (qubitDephasing.withReference Qubit).apply (bellDensity Qubit)

theorem dephasedBell_entries (r s o p : Qubit) :
    dephasedBell.matrix (r,o) (s,p)=if r=o ∧ s=p ∧ r=s then (1/2 : ℂ) else 0 := by
  rw [show dephasedBell.matrix (r,o) (s,p)=
    ((qubitDephasing.withReference Qubit).apply (bellDensity Qubit)).matrix (r,o) (s,p) from rfl,
      qubitDephasing.withReference_entry]
  fin_cases r <;> fin_cases s <;> fin_cases o <;> fin_cases p <;>
    norm_num [qubitDephasing,bell_density_entry,Fin.sum_univ_succ,Qubit]

theorem dephasedBell_loses_x : encodedOperator dephasedBell xMatrix=0 := by
  ext a b
  simp only [encodedOperator,Matrix.smul_apply,Matrix.sum_apply,referenceBlock,dephasedBell_entries]
  fin_cases a <;> fin_cases b <;>
    norm_num [xMatrix,Fin.sum_univ_succ,Qubit]

theorem dephasedBell_no_coherent_recovery : ¬CoherentRecovery dephasedBell := by
  apply coherent_kernel_obstruction dephasedBell xMatrix _ dephasedBell_loses_x
  intro hx
  have hh := congrArg (fun M : CMatrix Qubit Qubit => M 0 1) hx
  norm_num [xMatrix] at hh

end SixBirdsBH.Examples
