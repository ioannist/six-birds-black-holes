import SixBirdsBH.Recovery.InitialAccess
import SixBirdsBH.Recovery.MixedClasses

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction Classical
variable {P : Type*} [Fintype P] [DecidableEq P] {n : ℕ} {order : P ≃ Fin n}

def interiorSet (c : EvaporationClock n) : Finset P :=
  Finset.univ.filter (fun p => c.val≤(order p).val)

theorem legal_interior_iff (c : EvaporationClock n) (J : Finset P) :
    LegalInterior (order:=order) c J ↔ J⊆interiorSet (order:=order) c := by
  simp [LegalInterior,interiorSet,Finset.subset_iff]

theorem interiorSet_legal (c : EvaporationClock n) :
    LegalInterior (order:=order) c (interiorSet (order:=order) c) :=
  (legal_interior_iff c _).mpr Finset.Subset.rfl

theorem interiorSet_card (c : EvaporationClock n) :
    (interiorSet (order:=order) c).card=n-c.val := by
  have he : Selected (interiorSet (order:=order) c) ≃ Hole order c.val :=
    Equiv.subtypeEquivRight (fun p => by simp [interiorSet])
  exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr he).trans (hole_card order c.val))

theorem full_accessSet (c : EvaporationClock n) :
    accessSet (order:=order) c (interiorSet (order:=order) c)=Finset.univ := by
  ext p
  simp [accessSet,radiationSet,interiorSet]
  omega

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z ≃ Fin n}

abbrev ClassicalDescriptive (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  DescriptiveRecovery
    (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst

abbrev ClassicalOperational (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :=
  OperationalClassicalRecovery
    (fun l : (D → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst

theorem classical_descriptive_mono (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    {I J : Finset (ClassicalWires D F Z)} (hIJ : I⊆J) :
    ClassicalDescriptive S c I → ClassicalDescriptive S c J := by
  intro h a b he
  apply h a b
  exact selected_eq_of_larger_eq
    (Finset.union_subset_union Finset.Subset.rfl hIJ) _ _ he

theorem classical_operational_mono (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    {I J : Finset (ClassicalWires D F Z)} (hIJ : I⊆J) :
    ClassicalOperational S c I → ClassicalOperational S c J := by
  intro h
  exact (classical_descriptive_iff_operational S c J).mp
    (classical_descriptive_mono S c hIJ ((classical_descriptive_iff_operational S c I).mpr h))

/-- Full physical access, with no access to any purifying environment, recovers
the classical diary uniformly over formation. Unitarity supplies injectivity. -/
theorem classical_full_access (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    ClassicalDescriptive S c (interiorSet (order:=physicalOrder) c) := by
  intro a b he
  unfold classicalAccessDensity scheduleAccessDensity at he
  rw [full_accessSet] at he
  have hp := congrArg (fun ρ => ρ.reindex (wireBasisEquiv (fullSelectedEquiv (P:=ClassicalWires D F Z)))) he
  dsimp only at hp
  rw [selected_full_return,selected_full_return,S.state_physical_marginal,S.state_physical_marginal,
    classicalScheduleInitial,classicalScheduleInitial,density_tensor_marginal,density_tensor_marginal] at hp
  have hb : classicalConditioned (Z:=Z) a.1 a.2=classicalConditioned (Z:=Z) b.1 b.2 :=
    density_ext (conjugate_injective _ (S.cumulative_isClifford c.val).1 (congrArg Density.matrix hp))
  have hf := flagWord_injective (basisState_injective hb)
  funext q
  exact congrFun hf (Sum.inl q)

def DescriptiveAtBudget (S : LegalSchedule physicalOrder) (c : EvaporationClock n) (b : ℕ) : Prop :=
  ∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=physicalOrder) c J ∧ J.card=b ∧ ClassicalDescriptive S c J

def OperationalAtBudget (S : LegalSchedule physicalOrder) (c : EvaporationClock n) (b : ℕ) : Prop :=
  ∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=physicalOrder) c J ∧ J.card=b ∧ ClassicalOperational S c J

theorem successful_budget_iff (S : LegalSchedule physicalOrder) (c : EvaporationClock n) (b : ℕ) :
    DescriptiveAtBudget S c b ↔ OperationalAtBudget S c b := classical_successful_budget_iff S c b

theorem descriptive_budget_exists (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    ∃ b,DescriptiveAtBudget S c b := by
  exact ⟨_,_,interiorSet_legal c,rfl,classical_full_access S c⟩

theorem operational_budget_exists (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    ∃ b,OperationalAtBudget S c b := by
  obtain ⟨b,hb⟩ := descriptive_budget_exists S c
  exact ⟨b,(successful_budget_iff S c b).mp hb⟩

def descriptiveBudget (S : LegalSchedule physicalOrder) (c : EvaporationClock n) : ℕ :=
  Nat.find (descriptive_budget_exists S c)

def operationalBudget (S : LegalSchedule physicalOrder) (c : EvaporationClock n) : ℕ :=
  Nat.find (operational_budget_exists S c)

theorem descriptiveBudget_spec (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    DescriptiveAtBudget S c (descriptiveBudget S c) := Nat.find_spec (descriptive_budget_exists S c)

theorem operationalBudget_spec (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    OperationalAtBudget S c (operationalBudget S c) := Nat.find_spec (operational_budget_exists S c)

theorem descriptiveBudget_le (S : LegalSchedule physicalOrder) (c : EvaporationClock n) {b : ℕ}
    (hb : DescriptiveAtBudget S c b) : descriptiveBudget S c≤b := Nat.find_min' _ hb

theorem operationalBudget_le (S : LegalSchedule physicalOrder) (c : EvaporationClock n) {b : ℕ}
    (hb : OperationalAtBudget S c b) : operationalBudget S c≤b := Nat.find_min' _ hb

theorem classical_budgets_equal (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    descriptiveBudget S c=operationalBudget S c := by
  apply Nat.le_antisymm
  · exact descriptiveBudget_le S c ((successful_budget_iff S c _).mpr (operationalBudget_spec S c))
  · exact operationalBudget_le S c ((successful_budget_iff S c _).mp (descriptiveBudget_spec S c))

theorem descriptiveBudget_bound (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    descriptiveBudget S c≤n-c.val := by
  apply descriptiveBudget_le S c
  exact ⟨_,interiorSet_legal c,interiorSet_card c,classical_full_access S c⟩

theorem descriptiveAtBudget_upward (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    {a b : ℕ} (ha : DescriptiveAtBudget S c a) (hab : a≤b) (hb : b≤n-c.val) :
    DescriptiveAtBudget S c b := by
  obtain ⟨I,hI,hcard,hs⟩ := ha
  obtain ⟨J,hIJ,hJ,hbJ⟩ := Finset.exists_subsuperset_card_eq (n:=b)
    ((legal_interior_iff c I).mp hI) (by omega) (by rwa [interiorSet_card])
  exact ⟨J,(legal_interior_iff c J).mpr hJ,hbJ,classical_descriptive_mono S c hIJ hs⟩

theorem operationalAtBudget_upward (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    {a b : ℕ} (ha : OperationalAtBudget S c a) (hab : a≤b) (hb : b≤n-c.val) :
    OperationalAtBudget S c b :=
  (successful_budget_iff S c b).mp
    (descriptiveAtBudget_upward S c ((successful_budget_iff S c a).mpr ha) hab hb)

theorem descriptiveBudget_initial (S : LegalSchedule physicalOrder) :
    descriptiveBudget S (0 : EvaporationClock n)=Fintype.card D := by
  apply Nat.le_antisymm
  · apply descriptiveBudget_le S 0
    exact ⟨diarySet,(by intro p _; exact Nat.zero_le _),diarySet_card,classical_initial_successful S⟩
  · obtain ⟨J,_,_,hJ⟩ := descriptiveBudget_spec S (0 : EvaporationClock n)
    have h := classical_initial_card_lower S J hJ
    omega

theorem operationalBudget_initial (S : LegalSchedule physicalOrder) :
    operationalBudget S (0 : EvaporationClock n)=Fintype.card D := by
  rw [← classical_budgets_equal,descriptiveBudget_initial]

theorem classical_budgets_terminal (S : LegalSchedule physicalOrder) :
    descriptiveBudget S (terminalClock n)=0 ∧ operationalBudget S (terminalClock n)=0 := by
  have hb := descriptiveBudget_bound S (terminalClock n)
  constructor
  · simpa [terminalClock] using hb
  · rw [← classical_budgets_equal]
    simpa [terminalClock] using hb

end SixBirdsBH.Recovery
