import SixBirdsBH.Recovery.SubsetBudgets

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P ≃ Fin n}

theorem accessSet_empty (c : EvaporationClock n) :
    accessSet (order:=order) c ∅=radiationSet (order:=order) c := by
  exact Finset.union_empty _

def radiationSelection (c : EvaporationClock n) :
    Selected (radiationSet (order:=order) c) ≃ Radiation order c.val :=
  Equiv.subtypeEquivRight (fun _ => by simp [radiationSet])

def radiationComplement (c : EvaporationClock n) :
    Unselected (radiationSet (order:=order) c) ≃ Hole order c.val :=
  Equiv.subtypeEquivRight (fun _ => by simp [radiationSet])

theorem radiation_chart_diagram (c : EvaporationClock n) :
    (accessChart (E:=E) (radiationSet (order:=order) c)).trans
      (Equiv.prodCongr (wireBasisEquiv (radiationSelection c))
        (Equiv.prodCongr (wireBasisEquiv (radiationComplement c)) (Equiv.refl _)))=
      LegalSchedule.chart (E:=E) order c.val := by
  apply Equiv.ext
  intro p
  rfl

theorem selected_radiation_return (c : EvaporationClock n) (ρ : Density (Basis P × Basis E)) :
    (selectedDensity (radiationSet (order:=order) c) ρ).reindex
      (wireBasisEquiv (radiationSelection c))=(ρ.reindex (LegalSchedule.chart order c.val)).marginalRight := by
  unfold selectedDensity
  rw [← density_marginal_reindex_prod _ _
      (Equiv.prodCongr (wireBasisEquiv (radiationComplement c)) (Equiv.refl (Basis E))),
    density_reindex_trans,radiation_chart_diagram]

theorem selected_radiation_preserved (S : LegalSchedule order) (c : EvaporationClock n)
    (hc : c.val<n) (ρ : Density (Basis P × Basis E)) :
    selectedDensity (radiationSet (order:=order) c) (S.state ρ (c.val+1))=
      selectedDensity (radiationSet (order:=order) c) (S.state ρ c.val) := by
  apply density_reindex_injective (wireBasisEquiv (radiationSelection c))
  rw [selected_radiation_return,selected_radiation_return]
  exact S.radiation_preserved_before_emission ρ c.val hc

theorem radiationSet_mono {c d : EvaporationClock n} (h : c.val≤d.val) :
    radiationSet (order:=order) c⊆radiationSet (order:=order) d := by
  intro p hp
  simp only [radiationSet,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
  omega

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z ≃ Fin n}

theorem classical_radiation_descriptive_step (S : LegalSchedule physicalOrder)
    (c : EvaporationClock n) :
    ClassicalDescriptive S c ∅ → ClassicalDescriptive S (nextClock c) ∅ := by
  intro h
  by_cases hc : c.val<n
  · intro a b he
    apply h a b
    dsimp only [classicalAccessDensity,scheduleAccessDensity] at he ⊢
    rw [accessSet_empty] at he ⊢
    have hcd : c.val≤(nextClock c).val := by rw [nextClock_emission c hc]; omega
    have hr := selected_eq_of_larger_eq (radiationSet_mono (order:=physicalOrder) hcd) _ _ he
    rw [nextClock_emission c hc,selected_radiation_preserved S c hc,
      selected_radiation_preserved S c hc] at hr
    exact hr
  · have ht : c=terminalClock n := by apply Fin.ext; have := c.isLt; dsimp [terminalClock]; omega
    simpa only [ht,nextClock_terminal] using h

theorem classical_radiation_descriptive_persistent (S : LegalSchedule physicalOrder)
    (c d : EvaporationClock n) (hcd : c.val≤d.val) (h : ClassicalDescriptive S c ∅) :
    ClassicalDescriptive S d ∅ := by
  have hchain : ∀ u,c.val≤u → ∀ hu : u<n+1,ClassicalDescriptive S ⟨u,hu⟩ ∅ := by
    intro u hcu
    induction u,hcu using Nat.le_induction with
    | base => intro hu; exact h
    | succ u hcu ih =>
      intro hu
      have hn : u<n+1 := by omega
      have hs := classical_radiation_descriptive_step S ⟨u,hn⟩ (ih hn)
      have he : nextClock (⟨u,hn⟩ : EvaporationClock n)=⟨u+1,hu⟩ := by
        apply Fin.ext
        dsimp [nextClock]
        omega
      rw [he] at hs
      exact hs
  exact hchain d.val hcd d.isLt

theorem classical_radiation_operational_persistent (S : LegalSchedule physicalOrder)
    (c d : EvaporationClock n) (hcd : c.val≤d.val) (h : ClassicalOperational S c ∅) :
    ClassicalOperational S d ∅ :=
  (classical_descriptive_iff_operational S d ∅).mp
    (classical_radiation_descriptive_persistent S c d hcd
      ((classical_descriptive_iff_operational S c ∅).mpr h))

theorem descriptiveBudget_zero_iff (S : LegalSchedule physicalOrder) (c : EvaporationClock n) :
    descriptiveBudget S c=0 ↔ ClassicalDescriptive S c ∅ := by
  constructor
  · intro hz
    obtain ⟨J,_,hJ,hs⟩ := descriptiveBudget_spec S c
    have he : J=∅ := Finset.card_eq_zero.mp (hJ.trans hz)
    simpa only [he] using hs
  · intro h
    have hb := descriptiveBudget_le S c (b:=0) ⟨∅,(by simp [LegalInterior]),rfl,h⟩
    omega

theorem classical_zero_budget_persistent (S : LegalSchedule physicalOrder)
    (c d : EvaporationClock n) (hcd : c.val≤d.val) (hz : descriptiveBudget S c=0) :
    descriptiveBudget S d=0 ∧ operationalBudget S d=0 := by
  have hd := (descriptiveBudget_zero_iff S d).mpr
    (classical_radiation_descriptive_persistent S c d hcd ((descriptiveBudget_zero_iff S c).mp hz))
  exact ⟨hd,by rwa [← classical_budgets_equal]⟩

end SixBirdsBH.Recovery
