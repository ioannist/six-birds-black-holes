import SixBirdsBH.Recovery.SubsetBudgets

noncomputable section
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

/-- Success at an exact grade means some legal subset of that cardinality
works; it never means that every subset at that grade works. -/
theorem descriptiveAtBudget_iff_interval (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    DescriptiveAtBudget S c b ↔ descriptiveBudget S c≤b ∧ b≤n-c.val := by
  constructor
  · intro hb
    refine ⟨descriptiveBudget_le S c hb,?_⟩
    obtain ⟨J,hJ,hcard,_⟩ := hb
    have hc := Finset.card_le_card ((legal_interior_iff c J).mp hJ)
    rwa [hcard,interiorSet_card] at hc
  · rintro ⟨hmin,hbound⟩
    exact descriptiveAtBudget_upward S c (descriptiveBudget_spec S c) hmin hbound

theorem operationalAtBudget_iff_interval (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    OperationalAtBudget S c b ↔ operationalBudget S c≤b ∧ b≤n-c.val := by
  rw [← successful_budget_iff,← classical_budgets_equal]
  exact descriptiveAtBudget_iff_interval S c b

theorem classical_no_subset_below_minimum (S : LegalSchedule order) (c : EvaporationClock n)
    {b : ℕ} (hb : b<descriptiveBudget S c) :
    ¬DescriptiveAtBudget S c b ∧ ¬OperationalAtBudget S c b := by
  have hn : ¬DescriptiveAtBudget S c b := fun h => Nat.not_le_of_gt hb (descriptiveBudget_le S c h)
  exact ⟨hn,fun h => hn ((successful_budget_iff S c b).mpr h)⟩

theorem classical_initial_grade_iff (S : LegalSchedule order) (b : ℕ) :
    DescriptiveAtBudget S (0 : EvaporationClock n) b ↔ Fintype.card D≤b ∧ b≤n := by
  rw [descriptiveAtBudget_iff_interval,descriptiveBudget_initial]
  simp

end SixBirdsBH.Recovery
