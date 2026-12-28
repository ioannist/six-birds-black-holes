import SixBirdsBH.Recovery.CoherentRestriction

noncomputable section
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction Classical
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

abbrev CoherentSuccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) := Decoupled (coherentScheduleState S c J)

def CoherentAtBudget (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) : Prop :=
  ∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧ CoherentSuccess S c J

theorem coherent_budget_exists (S : LegalSchedule order) (c : EvaporationClock n) :
    ∃ b,CoherentAtBudget S c b :=
  ⟨_,_,interiorSet_legal c,rfl,coherent_full_access_decoupled S c⟩

/-- Mathematical minimum over actual legal subsets, with the physical coherent
criterion. No efficient subset search or decoder implementation is inferred. -/
def coherentBudget (S : LegalSchedule order) (c : EvaporationClock n) : ℕ :=
  Nat.find (coherent_budget_exists S c)

theorem coherentBudget_spec (S : LegalSchedule order) (c : EvaporationClock n) :
    CoherentAtBudget S c (coherentBudget S c) := Nat.find_spec (coherent_budget_exists S c)

theorem coherentBudget_le (S : LegalSchedule order) (c : EvaporationClock n) {b : ℕ}
    (hb : CoherentAtBudget S c b) : coherentBudget S c≤b := Nat.find_min' _ hb

theorem coherentBudget_excludes_smaller (S : LegalSchedule order) (c : EvaporationClock n)
    {b : ℕ} (hb : b<coherentBudget S c) : ¬CoherentAtBudget S c b := by
  intro hs
  exact Nat.not_lt_of_ge (coherentBudget_le S c hs) hb

theorem coherentBudget_bound (S : LegalSchedule order) (c : EvaporationClock n) :
    coherentBudget S c≤n-c.val := by
  apply coherentBudget_le S c
  exact ⟨_,interiorSet_legal c,interiorSet_card c,coherent_full_access_decoupled S c⟩

theorem coherentAtBudget_upward (S : LegalSchedule order) (c : EvaporationClock n)
    {a b : ℕ} (ha : CoherentAtBudget S c a) (hab : a≤b) (hb : b≤n-c.val) :
    CoherentAtBudget S c b := by
  obtain ⟨I,hI,hcard,hs⟩ := ha
  obtain ⟨J,hIJ,hJ,hbJ⟩ := Finset.exists_subsuperset_card_eq (n:=b)
    ((legal_interior_iff c I).mp hI) (by omega) (by rwa [interiorSet_card])
  exact ⟨J,(legal_interior_iff c J).mpr hJ,hbJ,coherent_success_mono S c hIJ hs⟩

theorem coherentAtBudget_iff_interval (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    CoherentAtBudget S c b ↔ coherentBudget S c≤b ∧ b≤n-c.val := by
  constructor
  · intro h
    refine ⟨coherentBudget_le S c h,?_⟩
    obtain ⟨J,hJ,hcard,_⟩ := h
    have hc := Finset.card_le_card ((legal_interior_iff c J).mp hJ)
    rw [interiorSet_card,hcard] at hc
    exact hc
  · rintro ⟨ha,hb⟩
    exact coherentAtBudget_upward S c (coherentBudget_spec S c) ha hb

theorem coherentBudget_zero_iff (S : LegalSchedule order) (c : EvaporationClock n) :
    coherentBudget S c=0 ↔ CoherentSuccess S c ∅ := by
  constructor
  · intro h
    obtain ⟨J,_,hc,hs⟩ := coherentBudget_spec S c
    rw [h] at hc
    have he := Finset.card_eq_zero.mp hc
    rwa [he] at hs
  · intro hs
    have hb : CoherentAtBudget S c 0 := ⟨∅,(by simp [LegalInterior]),rfl,hs⟩
    exact Nat.eq_zero_of_le_zero (coherentBudget_le S c hb)

theorem coherentBudget_terminal (S : LegalSchedule order) :
    coherentBudget S (terminalClock n)=0 := by
  have hb := coherentBudget_bound S (terminalClock n)
  simpa [terminalClock] using hb

end SixBirdsBH.Recovery
