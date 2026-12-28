import SixBirdsBH.Recovery.CoherentInitial
import SixBirdsBH.Recovery.CoherentCollapse
import SixBirdsBH.Examples.CoherentControls

noncomputable section
namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery

theorem one_diary_coherent_budget_initial : coherentBudget oneDiarySchedule 0=1 := by
  simpa using coherentBudget_initial oneDiarySchedule

theorem one_diary_coherent_budget_terminal : coherentBudget oneDiarySchedule (terminalClock 1)=0 :=
  coherentBudget_terminal oneDiarySchedule

theorem one_diary_coherent_collapse : coherentCollapseTime oneDiarySchedule=1 := by
  have hi := one_diary_coherent_budget_initial
  have hb := coherentCollapseTime_bound oneDiarySchedule
  have hn : coherentCollapseTime oneDiarySchedule≠0 := by
    intro hz
    have h0 := (coherentBudget_zero_iff_after_collapse oneDiarySchedule 0).mpr (by simp [hz])
    omega
  omega

theorem formation_coherent_budget_initial : coherentBudget coherentFormationSchedule 0=1 := by
  simpa using coherentBudget_initial coherentFormationSchedule

theorem formation_coherent_budget_terminal : coherentBudget coherentFormationSchedule (terminalClock 2)=0 :=
  coherentBudget_terminal coherentFormationSchedule

theorem formation_three_budget_order (c : EvaporationClock 2) :
    descriptiveBudget coherentFormationSchedule c=operationalBudget coherentFormationSchedule c ∧
      operationalBudget coherentFormationSchedule c≤coherentBudget coherentFormationSchedule c :=
  ⟨classical_budgets_equal _ _,(classical_budget_le_coherent _ _).2⟩

theorem formation_coherent_zero_persists (c d : EvaporationClock 2) (hcd : c.val≤d.val)
    (hc : coherentBudget coherentFormationSchedule c=0) : coherentBudget coherentFormationSchedule d=0 :=
  coherent_zero_budget_persistent _ _ _ hcd hc

theorem empty_coherent_budget_collapse :
    coherentBudget emptyBudgetSchedule 0=0 ∧ coherentCollapseTime emptyBudgetSchedule=0 := by
  constructor
  · simpa using coherentBudget_initial emptyBudgetSchedule
  · have hb := coherentCollapseTime_bound emptyBudgetSchedule
    omega

end SixBirdsBH.Examples
