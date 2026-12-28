import SixBirdsBH.Adequacy.PhysicalTangent
import SixBirdsQGGR.Adequacy.LinearRepair
import SixBirdsQGGR.Adequacy.HermitianAdapter

noncomputable section
set_option maxHeartbeats 600000
open scoped BigOperators Matrix InnerProductSpace
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery SixBirdsNeedles.XiCore
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The actual Schur residual in the inherited physical HS geometry.
No source labels or artificially switched projection occur in this definition. -/
def physicalXi (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    HS.TracelessSpace (Basis D) →L[ℝ] HS.TracelessSpace (Basis D) :=
  xi (diaryProbe S c) (accessProbe S c J)

/-- One physical recovery channel induces a continuous real-linear decoder
on the concrete traceless encoded image and its actual partial-trace probe. -/
theorem coherent_physical_factor (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J) :
    ∃ k : ℕ,∃ M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) (Fin k),
      diaryProbe S c=M.tracelessMap.toContinuousLinearMap ∘L accessProbe S c J := by
  obtain ⟨k,M,hM⟩ := coherent_physical_left_inverse S c J h
  refine ⟨k,M,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (encodingEquiv S c).surjective x
  rw [diaryProbe_encoded,ContinuousLinearMap.comp_apply,accessProbe_encoded]
  apply Subtype.ext
  apply HS.toMatrix_injective
  change HS.toMatrix v.val=krausMap M.op (krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val))
  exact (hM (HS.toMatrix v.val)).symm

theorem physicalXi_nonnegative (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Loewner (G:=HS.TracelessSpace (Basis D)) 0 (physicalXi S c J) :=
  xi_nonneg (diaryProbe S c) (accessProbe S c J)

theorem physicalXi_zero_iff_kernel (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    physicalXi S c J=0 ↔ (accessProbe S c J).ker≤(diaryProbe S c).ker := by
  have h := exact_adequacy (diaryProbe S c) (accessProbe S c J)
  exact h.1.trans (h.2.1.trans h.2.2)

/-- Operational coherent success forces exact linear adequacy on the actual
encoded physical directions. The generic residual theorem is applied only
after the physical carrier and relation-preserving decoder have been proved. -/
theorem coherent_recovery_zero_physicalXi (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J) : physicalXi S c J=0 := by
  obtain ⟨k,M,hM⟩ := coherent_physical_factor S c J h
  have he := exact_adequacy (diaryProbe S c) (accessProbe S c J)
  exact he.1.mpr (he.2.1.mpr ⟨M.tracelessMap.toContinuousLinearMap,hM⟩)

theorem coherent_zero_budget_zero_physicalXi (S : LegalSchedule order) (c : EvaporationClock n)
    (hz : coherentBudget S c=0) : physicalXi S c ∅=0 :=
  coherent_recovery_zero_physicalXi S c ∅ ((coherentBudget_zero_iff S c).mp hz)

/-- Where the physical bridge holds, XiCore's actual pseudoinverse decoder
has exact action on the original physical image. It is a linear decoder;
CPTP status is supplied separately by coherent_physical_factor. -/
theorem schur_decoder_physical_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J) :
    diaryProbe S c=decoder (diaryProbe S c) (accessProbe S c J) ∘L accessProbe S c J :=
  (exact_adequacy (diaryProbe S c) (accessProbe S c J)).1.mp
    (coherent_recovery_zero_physicalXi S c J h)

end SixBirdsBH.Adequacy
