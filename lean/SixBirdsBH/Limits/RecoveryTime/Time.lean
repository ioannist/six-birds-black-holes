import SixBirdsBH.Limits.RecoveryTime.Early
import SixBirdsBH.Recovery.CoherentCollapse

/-! UNCHECKED. Existing genuine minimum and persistence return; no duplicate
collapse-time definition. Actual zero-interior success is the event. -/
noncomputable section
namespace SixBirdsBH.Limits.RecoveryTime
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {N : ℕ} {order : ClassicalWires D F Z≃Fin N}

theorem classical_collapse_iff_source (S : LegalSchedule order) (c : EvaporationClock N) :
    descriptiveCollapseTime S≤c.val ↔ ClassicalSuccess S c ∅ :=
  (descriptiveBudget_zero_iff_after_collapse S c).symm.trans (descriptiveBudget_zero_iff S c)

theorem operational_collapse_iff_source (S : LegalSchedule order) (c : EvaporationClock N) :
    operationalCollapseTime S≤c.val ↔ ClassicalSuccess S c ∅ := by
  rw [←classical_collapse_times_equal]
  exact classical_collapse_iff_source S c

theorem quantum_collapse_iff_source (S : LegalSchedule order) (c : EvaporationClock N) :
    coherentCollapseTime S≤c.val ↔ CoherentSuccess S c ∅ :=
  (coherentBudget_zero_iff_after_collapse S c).symm.trans (coherentBudget_zero_iff S c)

theorem classical_late_iff_source (S : LegalSchedule order) (c : EvaporationClock N) :
    c.val<descriptiveCollapseTime S ↔ ¬ClassicalSuccess S c ∅ := by
  rw [←classical_collapse_iff_source]
  omega

theorem quantum_late_iff_source (S : LegalSchedule order) (c : EvaporationClock N) :
    c.val<coherentCollapseTime S ↔ ¬CoherentSuccess S c ∅ := by
  rw [←quantum_collapse_iff_source]
  omega

#print axioms classical_collapse_iff_source
#print axioms operational_collapse_iff_source
#print axioms quantum_collapse_iff_source
#print axioms classical_late_iff_source
#print axioms quantum_late_iff_source
end SixBirdsBH.Limits.RecoveryTime
