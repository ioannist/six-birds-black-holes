import SixBirdsBH.Adequacy.ZeroResidualInjectivity
import SixBirdsBH.Recovery.CoherentStabilizer
import SixBirdsBH.Recovery.CoherentCollapse

noncomputable section
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The coherent converse on the original finite Clifford source. The whole
physical/E_F complement remains inaccessible; no generic CPTP converse is used. -/
theorem zero_physicalXi_coherent_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : physicalXi S c J=0) : CoherentSuccess S c J :=
  primary_operator_injective_decoupled S c J (zero_physicalXi_operator_injective S c J h)

theorem physicalXi_zero_iff_coherent_success (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : physicalXi S c J=0 ↔ CoherentSuccess S c J :=
  ⟨zero_physicalXi_coherent_success S c J,coherent_recovery_zero_physicalXi S c J⟩

theorem physicalXi_zero_iff_coherent_channel (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : physicalXi S c J=0 ↔
      CoherentRecovery (referenceAccess (coherentScheduleState S c J)) :=
  (physicalXi_zero_iff_coherent_success S c J).trans (coherent_schedule_decoupled_iff_recovery S c J)

theorem physicalXi_zero_iff_uniform_coherent (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : physicalXi S c J=0 ↔ UniformCoherentRecovery S c J :=
  (physicalXi_zero_iff_coherent_success S c J).trans (coherent_schedule_uniform_iff S c J)

theorem physicalXi_radiation_zero_iff_budget (S : LegalSchedule order) (c : EvaporationClock n) :
    physicalXi S c ∅=0 ↔ coherentBudget S c=0 :=
  (physicalXi_zero_iff_coherent_success S c ∅).trans (coherentBudget_zero_iff S c).symm

/-- Legal interior-qubit access grades for zero physical residual are exactly
the original operational coherent budget interval. This is not scalar repair
rank or decoder circuit depth. -/
theorem physicalXi_at_budget_iff (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧
      J.card=b ∧ physicalXi S c J=0) ↔ coherentBudget S c≤b ∧ b≤n-c.val := by
  have he : (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧
      J.card=b ∧ physicalXi S c J=0) ↔ CoherentAtBudget S c b := by
    constructor
    · rintro ⟨J,hJ,hcard,hXi⟩
      exact ⟨J,hJ,hcard,(physicalXi_zero_iff_coherent_success S c J).mp hXi⟩
    · rintro ⟨J,hJ,hcard,hs⟩
      exact ⟨J,hJ,hcard,(physicalXi_zero_iff_coherent_success S c J).mpr hs⟩
  exact he.trans (coherentAtBudget_iff_interval S c b)

theorem coherentBudget_physical_minimum (S : LegalSchedule order) (c : EvaporationClock n) :
    (∃ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J ∧
      J.card=coherentBudget S c ∧ physicalXi S c J=0) ∧
    ∀ J : Finset (ClassicalWires D F Z),LegalInterior (order:=order) c J →
      physicalXi S c J=0 → coherentBudget S c≤J.card := by
  constructor
  · exact (physicalXi_at_budget_iff S c _).mpr ⟨le_rfl,coherentBudget_bound S c⟩
  · intro J hJ hXi
    exact ((physicalXi_at_budget_iff S c J.card).mp ⟨J,hJ,rfl,hXi⟩).1

/-- The residual transition is exactly the coherent recovery collapse time
on this primary physical family, without identifying it with Page/saturation. -/
theorem physicalXi_radiation_zero_iff_after_collapse (S : LegalSchedule order) (c : EvaporationClock n) :
    physicalXi S c ∅=0 ↔ coherentCollapseTime S≤c.val :=
  (physicalXi_radiation_zero_iff_budget S c).trans (coherentBudget_zero_iff_after_collapse S c)

theorem physicalXi_radiation_zero_persistent (S : LegalSchedule order)
    (c d : EvaporationClock n) (hcd : c.val≤d.val) (h : physicalXi S c ∅=0) : physicalXi S d ∅=0 :=
  (physicalXi_radiation_zero_iff_after_collapse S d).mpr
    (((physicalXi_radiation_zero_iff_after_collapse S c).mp h).trans hcd)

end SixBirdsBH.Adequacy
