import SixBirdsBH.Adequacy.ClassicalInjectivity
import SixBirdsBH.Recovery.AveragedCatalog
import SixBirdsBH.Recovery.CollapseTimes
import SixBirdsBH.Recovery.BudgetIntervals

noncomputable section
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem primary_average_injective_classical (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hi : Function.Injective (averagedClassicalAccessDensity S c J)) :
    ClassicalOperational S c J := by
  apply (classical_averaged_orthogonal_iff_operational S c J).mp
  intro d e hne
  rcases classical_averaged_equal_or_orthogonal S c J d e with he | ho
  · exact (hne (hi he)).elim
  · exact ho

/-- The classical primary converse consumes the separately proved averaged
catalog law on its actual source, not full coherent adequacy. -/
theorem zero_classicalXi_operational (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : classicalPhysicalXi S c J=0) :
    ClassicalOperational S c J :=
  primary_average_injective_classical S c J (zero_classicalXi_average_injective S c J h)

theorem classicalXi_zero_iff_operational (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : classicalPhysicalXi S c J=0 ↔ ClassicalOperational S c J :=
  ⟨zero_classicalXi_operational S c J,classical_recovery_zero_physicalXi S c J⟩

theorem classicalXi_zero_iff_descriptive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : classicalPhysicalXi S c J=0 ↔ ClassicalDescriptive S c J :=
  (classicalXi_zero_iff_operational S c J).trans (classical_descriptive_iff_operational S c J).symm

theorem classicalXi_zero_iff_average_injective (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : classicalPhysicalXi S c J=0 ↔
      Function.Injective (averagedClassicalAccessDensity S c J) :=
  ⟨zero_classicalXi_average_injective S c J,
    fun hi => classical_recovery_zero_physicalXi S c J (primary_average_injective_classical S c J hi)⟩

theorem classicalXi_radiation_zero_iff_budget (S : LegalSchedule order) (c : EvaporationClock n) :
    classicalPhysicalXi S c ∅=0 ↔ operationalBudget S c=0 := by
  rw [classicalXi_zero_iff_descriptive,← descriptiveBudget_zero_iff,classical_budgets_equal]

theorem classicalXi_at_budget_iff (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      classicalPhysicalXi S c J=0) ↔ operationalBudget S c≤b ∧ b≤n-c.val := by
  have he : (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      classicalPhysicalXi S c J=0) ↔ OperationalAtBudget S c b := by
    constructor
    · rintro ⟨J,hJ,hcard,hXi⟩
      exact ⟨J,hJ,hcard,(classicalXi_zero_iff_operational S c J).mp hXi⟩
    · rintro ⟨J,hJ,hcard,hs⟩
      exact ⟨J,hJ,hcard,(classicalXi_zero_iff_operational S c J).mpr hs⟩
  exact he.trans (operationalAtBudget_iff_interval S c b)

theorem operationalBudget_physical_minimum (S : LegalSchedule order) (c : EvaporationClock n) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧
      J.card=operationalBudget S c ∧ classicalPhysicalXi S c J=0) ∧
    ∀ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J →
      classicalPhysicalXi S c J=0 → operationalBudget S c≤J.card := by
  constructor
  · apply (classicalXi_at_budget_iff S c _).mpr
    refine ⟨le_rfl,?_⟩
    rw [← classical_budgets_equal]
    exact descriptiveBudget_bound S c
  · intro J hJ hXi
    exact ((classicalXi_at_budget_iff S c J.card).mp ⟨J,hJ,rfl,hXi⟩).1

theorem classicalXi_radiation_zero_iff_after_collapse (S : LegalSchedule order) (c : EvaporationClock n) :
    classicalPhysicalXi S c ∅=0 ↔ operationalCollapseTime S≤c.val :=
  (classicalXi_radiation_zero_iff_budget S c).trans (operationalBudget_zero_iff_after_collapse S c)

theorem classicalXi_radiation_zero_persistent (S : LegalSchedule order) (c d : EvaporationClock n)
    (hcd : c.val≤d.val) (h : classicalPhysicalXi S c ∅=0) : classicalPhysicalXi S d ∅=0 :=
  (classicalXi_radiation_zero_iff_after_collapse S d).mpr
    (((classicalXi_radiation_zero_iff_after_collapse S c).mp h).trans hcd)

end SixBirdsBH.Adequacy
