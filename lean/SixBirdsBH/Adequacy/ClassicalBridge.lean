import SixBirdsBH.Adequacy.ClassicalTangent
import SixBirdsBH.Adequacy.RecoveryBridge
import SixBirdsBH.Recovery.RadiationPersistence

noncomputable section
set_option maxHeartbeats 600000
open scoped InnerProductSpace
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsNeedles.XiCore
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Residual on the actual encoded diagonal family with the inherited physical
HS metric and the same original selected partial trace. -/
def classicalPhysicalXi (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    HS.TracelessSpace (Basis D) →L[ℝ] HS.TracelessSpace (Basis D) :=
  xi (classicalDiaryProbe S c) (classicalAccessProbe S c J)

/-- The total formation-uniform projective measure/prepare channel supplies
an actual linear factor on diagonal directions before XiCore is applied. -/
theorem classical_physical_factor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : ClassicalOperational S c J) :
    ∃ k : ℕ,∃ M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) (Fin k),
      classicalDiaryProbe S c=M.tracelessMap.toContinuousLinearMap ∘L classicalAccessProbe S c J := by
  obtain ⟨k,M,hM⟩ := classical_physical_diagonal_left_inverse S c J h
  refine ⟨k,M,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (classicalEncodingEquiv S c).surjective x
  rw [classicalDiaryProbe_encoded,ContinuousLinearMap.comp_apply,classicalAccessProbe_encoded]
  apply Subtype.ext
  apply HS.toMatrix_injective
  change HS.toMatrix v.val.val=krausMap M.op
    (krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val.val))
  exact (hM _ v.property).symm

theorem classicalPhysicalXi_nonnegative (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    Loewner (G:=HS.TracelessSpace (Basis D)) 0 (classicalPhysicalXi S c J) :=
  xi_nonneg (classicalDiaryProbe S c) (classicalAccessProbe S c J)

theorem classicalPhysicalXi_zero_iff_kernel (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : classicalPhysicalXi S c J=0 ↔
      (classicalAccessProbe S c J).ker≤(classicalDiaryProbe S c).ker := by
  have h := exact_adequacy (classicalDiaryProbe S c) (classicalAccessProbe S c J)
  exact h.1.trans (h.2.1.trans h.2.2)

theorem classical_recovery_zero_physicalXi (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : ClassicalOperational S c J) :
    classicalPhysicalXi S c J=0 := by
  obtain ⟨k,M,hM⟩ := classical_physical_factor S c J h
  have he := exact_adequacy (classicalDiaryProbe S c) (classicalAccessProbe S c J)
  exact he.1.mpr (he.2.1.mpr ⟨M.tracelessMap.toContinuousLinearMap,hM⟩)

theorem classical_zero_budget_zero_physicalXi (S : LegalSchedule order) (c : EvaporationClock n)
    (hz : operationalBudget S c=0) : classicalPhysicalXi S c ∅=0 := by
  apply classical_recovery_zero_physicalXi S c ∅
  apply (classical_descriptive_iff_operational S c ∅).mp
  exact (descriptiveBudget_zero_iff S c).mp ((classical_budgets_equal S c).trans hz)

theorem classical_schur_decoder_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : ClassicalOperational S c J) :
    classicalDiaryProbe S c=decoder (classicalDiaryProbe S c) (classicalAccessProbe S c J) ∘L
      classicalAccessProbe S c J :=
  (exact_adequacy (classicalDiaryProbe S c) (classicalAccessProbe S c J)).1.mp
    (classical_recovery_zero_physicalXi S c J h)

end SixBirdsBH.Adequacy
