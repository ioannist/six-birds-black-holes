import SixBirdsBH.Recovery.RadiationPersistence

noncomputable section
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction Classical
variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

def DescriptiveZeroAt (S : LegalSchedule order) (t : ℕ) : Prop :=
  ∃ h : t<n+1,descriptiveBudget S ⟨t,h⟩=0

def OperationalZeroAt (S : LegalSchedule order) (t : ℕ) : Prop :=
  ∃ h : t<n+1,operationalBudget S ⟨t,h⟩=0

theorem descriptive_zero_exists (S : LegalSchedule order) : ∃ t,DescriptiveZeroAt S t :=
  ⟨n,by omega,(classical_budgets_terminal S).1⟩

theorem operational_zero_exists (S : LegalSchedule order) : ∃ t,OperationalZeroAt S t :=
  ⟨n,by omega,(classical_budgets_terminal S).2⟩

def descriptiveCollapseTime (S : LegalSchedule order) : ℕ := Nat.find (descriptive_zero_exists S)
def operationalCollapseTime (S : LegalSchedule order) : ℕ := Nat.find (operational_zero_exists S)

theorem descriptiveCollapseTime_spec (S : LegalSchedule order) :
    DescriptiveZeroAt S (descriptiveCollapseTime S) := Nat.find_spec (descriptive_zero_exists S)

theorem operationalCollapseTime_spec (S : LegalSchedule order) :
    OperationalZeroAt S (operationalCollapseTime S) := Nat.find_spec (operational_zero_exists S)

theorem descriptiveCollapseTime_le (S : LegalSchedule order) (c : EvaporationClock n)
    (hz : descriptiveBudget S c=0) : descriptiveCollapseTime S≤c.val :=
  Nat.find_min' _ ⟨c.isLt,hz⟩

theorem operationalCollapseTime_le (S : LegalSchedule order) (c : EvaporationClock n)
    (hz : operationalBudget S c=0) : operationalCollapseTime S≤c.val :=
  Nat.find_min' _ ⟨c.isLt,hz⟩

theorem descriptiveCollapseTime_bound (S : LegalSchedule order) : descriptiveCollapseTime S≤n :=
  descriptiveCollapseTime_le S (terminalClock n) (classical_budgets_terminal S).1

theorem classical_collapse_times_equal (S : LegalSchedule order) :
    descriptiveCollapseTime S=operationalCollapseTime S := by
  apply Nat.le_antisymm
  · obtain ⟨h,hh⟩ := operationalCollapseTime_spec S
    exact descriptiveCollapseTime_le S ⟨_,h⟩ (by rwa [classical_budgets_equal])
  · obtain ⟨h,hh⟩ := descriptiveCollapseTime_spec S
    exact operationalCollapseTime_le S ⟨_,h⟩ (by rwa [← classical_budgets_equal])

theorem descriptiveBudget_zero_iff_after_collapse (S : LegalSchedule order) (c : EvaporationClock n) :
    descriptiveBudget S c=0 ↔ descriptiveCollapseTime S≤c.val := by
  constructor
  · exact descriptiveCollapseTime_le S c
  · intro hc
    obtain ⟨h,hh⟩ := descriptiveCollapseTime_spec S
    exact (classical_zero_budget_persistent S ⟨_,h⟩ c hc hh).1

theorem operationalBudget_zero_iff_after_collapse (S : LegalSchedule order) (c : EvaporationClock n) :
    operationalBudget S c=0 ↔ operationalCollapseTime S≤c.val := by
  rw [← classical_budgets_equal,← classical_collapse_times_equal]
  exact descriptiveBudget_zero_iff_after_collapse S c

theorem classical_no_zero_budget_before_collapse (S : LegalSchedule order) (c : EvaporationClock n)
    (hc : c.val<descriptiveCollapseTime S) :
    descriptiveBudget S c≠0 ∧ operationalBudget S c≠0 := by
  have hd : descriptiveBudget S c≠0 := fun hz => Nat.not_le_of_gt hc (descriptiveCollapseTime_le S c hz)
  exact ⟨hd,by rwa [← classical_budgets_equal]⟩

end SixBirdsBH.Recovery
