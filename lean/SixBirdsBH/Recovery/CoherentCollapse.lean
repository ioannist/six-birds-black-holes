import SixBirdsBH.Recovery.CoherentPersistence
import SixBirdsBH.Recovery.CoherentClassicalOrder
import SixBirdsBH.Recovery.CollapseTimes

noncomputable section
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction Classical
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def CoherentZeroAt (S : LegalSchedule order) (t : ℕ) : Prop :=
  ∃ h : t<n+1,coherentBudget S ⟨t,h⟩=0

theorem coherent_zero_exists (S : LegalSchedule order) : ∃ t,CoherentZeroAt S t :=
  ⟨n,by omega,coherentBudget_terminal S⟩

def coherentCollapseTime (S : LegalSchedule order) : ℕ := Nat.find (coherent_zero_exists S)

theorem coherentCollapseTime_spec (S : LegalSchedule order) :
    CoherentZeroAt S (coherentCollapseTime S) := Nat.find_spec (coherent_zero_exists S)

theorem coherentCollapseTime_le (S : LegalSchedule order) (c : EvaporationClock n)
    (hz : coherentBudget S c=0) : coherentCollapseTime S≤c.val := Nat.find_min' _ ⟨c.isLt,hz⟩

theorem coherentCollapseTime_bound (S : LegalSchedule order) : coherentCollapseTime S≤n :=
  coherentCollapseTime_le S (terminalClock n) (coherentBudget_terminal S)

theorem coherentBudget_zero_iff_after_collapse (S : LegalSchedule order) (c : EvaporationClock n) :
    coherentBudget S c=0 ↔ coherentCollapseTime S≤c.val := by
  constructor
  · exact coherentCollapseTime_le S c
  · intro hc
    obtain ⟨h,hh⟩ := coherentCollapseTime_spec S
    exact coherent_zero_budget_persistent S ⟨_,h⟩ c hc hh

theorem classical_collapse_le_coherent (S : LegalSchedule order) :
    descriptiveCollapseTime S≤coherentCollapseTime S ∧ operationalCollapseTime S≤coherentCollapseTime S := by
  obtain ⟨h,hh⟩ := coherentCollapseTime_spec S
  have hb := (classical_budget_le_coherent S ⟨_,h⟩).1
  rw [hh] at hb
  have hz := Nat.eq_zero_of_le_zero hb
  have hd := descriptiveCollapseTime_le S ⟨_,h⟩ hz
  exact ⟨hd,by rwa [← classical_collapse_times_equal]⟩

theorem coherent_no_zero_before_collapse (S : LegalSchedule order) (c : EvaporationClock n)
    (hc : c.val<coherentCollapseTime S) : coherentBudget S c≠0 :=
  fun hz => Nat.not_le_of_gt hc (coherentCollapseTime_le S c hz)

end SixBirdsBH.Recovery
