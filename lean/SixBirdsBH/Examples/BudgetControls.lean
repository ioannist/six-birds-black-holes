import SixBirdsBH.Recovery.CollapseTimes
import SixBirdsBH.Recovery.BudgetIntervals
import SixBirdsBH.Examples.ScheduleControls

noncomputable section
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery

theorem one_diary_classical_budget_initial :
    descriptiveBudget oneDiarySchedule 0=1 ∧ operationalBudget oneDiarySchedule 0=1 := by
  constructor
  · simpa using descriptiveBudget_initial oneDiarySchedule
  · simpa using operationalBudget_initial oneDiarySchedule

theorem one_diary_missing_radiation_not_recoverable :
    ¬ClassicalDescriptive oneDiarySchedule 0 ∅ ∧ ¬ClassicalOperational oneDiarySchedule 0 ∅ := by
  have hd : ¬ClassicalDescriptive oneDiarySchedule 0 ∅ := by
    intro h
    have hh := (classical_initial_descriptive_iff oneDiarySchedule ∅).mp h ()
    simp at hh
  exact ⟨hd,fun h => hd ((classical_descriptive_iff_operational oneDiarySchedule 0 ∅).mpr h)⟩

theorem one_diary_terminal_uniform_measurement :
    ClassicalOperational oneDiarySchedule (terminalClock 1) ∅ := by
  apply (classical_descriptive_iff_operational oneDiarySchedule (terminalClock 1) ∅).mp
  exact (descriptiveBudget_zero_iff oneDiarySchedule _).mp (classical_budgets_terminal oneDiarySchedule).1

theorem one_diary_classical_collapse :
    descriptiveCollapseTime oneDiarySchedule=1 ∧ operationalCollapseTime oneDiarySchedule=1 := by
  have h0 := one_diary_classical_budget_initial.1
  have hbound := descriptiveCollapseTime_bound oneDiarySchedule
  have hn : descriptiveCollapseTime oneDiarySchedule≠0 := by
    intro hz
    have hb := (descriptiveBudget_zero_iff_after_collapse oneDiarySchedule 0).mpr (by simp [hz])
    omega
  have ht : descriptiveCollapseTime oneDiarySchedule=1 := by omega
  exact ⟨ht,by rwa [← classical_collapse_times_equal]⟩

def emptyBudgetOrder : ClassicalWires (Fin 0) (Fin 0) (Fin 0) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
def emptyBudgetSchedule : LegalSchedule emptyBudgetOrder := ⟨fun t => Fin.elim0 t⟩

theorem empty_budget_and_collapse :
    descriptiveBudget emptyBudgetSchedule 0=0 ∧ operationalBudget emptyBudgetSchedule 0=0 ∧
      descriptiveCollapseTime emptyBudgetSchedule=0 ∧ operationalCollapseTime emptyBudgetSchedule=0 := by
  have hd : descriptiveBudget emptyBudgetSchedule 0=0 := by simpa using descriptiveBudget_initial emptyBudgetSchedule
  have ho : operationalBudget emptyBudgetSchedule 0=0 := by rwa [← classical_budgets_equal]
  have ht : descriptiveCollapseTime emptyBudgetSchedule=0 := by
    have hh := descriptiveCollapseTime_bound emptyBudgetSchedule
    omega
  exact ⟨hd,ho,ht,by rwa [← classical_collapse_times_equal]⟩

end SixBirdsBH.Examples
