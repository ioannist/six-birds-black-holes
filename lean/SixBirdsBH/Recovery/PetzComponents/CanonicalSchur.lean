import SixBirdsBH.Recovery.PetzComponents.CanonicalMetric
import SixBirdsBH.Adequacy.RecoveryBridge

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open scoped BigOperators Matrix InnerProductSpace InnerProduct
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Adequacy SixBirdsNeedles.XiCore
open P2OriginalCanonicalMetric

namespace P2OriginalCanonicalSchur
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : Nat} {order : ClassicalWires D F Z ≃ Fin n}

/-- The SAME canonical access channel on actual logical traceless directions. -/
def originalLogicalAccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    HS.TracelessSpace (Basis D) →L[ℝ]
      HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) :=
  (accessEncodingChannel S c J).tracelessMap.toContinuousLinearMap

/-- Actual canonical probes intertwine on every physical encoded direction. -/
theorem logicalAccess_diary (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (x : EncodedDirections S c) :
    originalLogicalAccess S c J (diaryProbe S c x)=accessProbe S c J x := by
  obtain ⟨v,rfl⟩ := (encodingEquiv S c).surjective x
  rw [diaryProbe_encoded,accessProbe_encoded]
  rfl

/-- The entire actual access range agrees, including singular/zero maps. -/
theorem physical_access_same_range (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (accessProbe S c J).range=(originalLogicalAccess S c J).range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨diaryProbe S c x,logicalAccess_diary S c J x⟩
  · rintro ⟨v,rfl⟩
    exact ⟨encodingEquiv S c v,accessProbe_encoded S c J v⟩

/-- The derived physical1/f metric transports the ACTUAL minimum lift into
logical kernel-orthogonal directions. No orthogonality/adjoint law is assumed. -/
theorem diary_pinv_orthogonal (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (y : HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J)))) :
    diaryProbe S c (pinv (accessProbe S c J) y) ∈
      (originalLogicalAccess S c J).kerᗮ := by
  classical
  apply ((originalLogicalAccess S c J).ker.mem_orthogonal _).mpr
  intro v hv
  change originalLogicalAccess S c J v=0 at hv
  have hk : encodingEquiv S c v ∈ (accessProbe S c J).ker := by
    change accessProbe S c J (encodingEquiv S c v)=0
    rw [accessProbe_encoded]
    exact hv
  have hi := (accessProbe S c J).ker.inner_right_of_mem_orthogonal hk
    (pinv_mem_ker_orthogonal (accessProbe S c J) y)
  obtain ⟨w,hw⟩ := (encodingEquiv S c).surjective (pinv (accessProbe S c J) y)
  have hm := canonical_encodingEquiv_inner S c v w
  rw [hw] at hm
  have hz : (Fintype.card (F → Bool) : ℝ)⁻¹*inner ℝ v w=0 := hm.symm.trans hi
  have hn : (Fintype.card (F → Bool) : ℝ)≠0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hD : diaryProbe S c (pinv (accessProbe S c J) y)=w := by
    rw [← hw,diaryProbe_encoded]
  rw [hD]
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hn)

/-- Actual feasible minimum-lift uniqueness earns the full source cancellation. -/
theorem diary_pinv_access_apply (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (y : HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J)))) :
    diaryProbe S c (pinv (accessProbe S c J) y)=
      pinv (originalLogicalAccess S c J) y := by
  letI : FiniteDimensional ℝ (EncodedDirections S c) := encodedDirectionsFinite S c
  letI : FiniteDimensional ℝ (HS.TracelessSpace (Basis D)) := HS.tracelessSpaceFinite (Basis D)
  letI : FiniteDimensional ℝ (accessProbe S c J).range :=
    LinearMap.finiteDimensional_range (accessProbe S c J).toLinearMap
  letI : CompleteSpace (accessProbe S c J).range :=
    completeSpace_coe_iff_isComplete.mpr ((accessProbe S c J).range.complete_of_finiteDimensional)
  letI : (accessProbe S c J).range.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (accessProbe S c J).range
  letI : FiniteDimensional ℝ (originalLogicalAccess S c J).range :=
    LinearMap.finiteDimensional_range (originalLogicalAccess S c J).toLinearMap
  letI : CompleteSpace (originalLogicalAccess S c J).range :=
    completeSpace_coe_iff_isComplete.mpr
      ((originalLogicalAccess S c J).range.complete_of_finiteDimensional)
  letI : (originalLogicalAccess S c J).range.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (originalLogicalAccess S c J).range
  apply eq_of_apply_eq_of_mem_ker_orthogonal (originalLogicalAccess S c J)
    (diary_pinv_orthogonal S c J y)
    (pinv_mem_ker_orthogonal (originalLogicalAccess S c J) y)
  rw [logicalAccess_diary,apply_pinv,apply_pinv]
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := (originalLogicalAccess S c J).range)
  · exact (le_of_eq (physical_access_same_range S c J))
      ((accessProbe S c J).range.starProjection_apply_mem y)
  · intro w hw
    exact (accessProbe S c J).range.starProjection_inner_eq_zero y w
      ((le_of_eq (physical_access_same_range S c J).symm) hw)

/-- Canonical XiCore decoder, in its ORIGINAL inherited physical metric,
is exactly the Moore-Penrose inverse of the SAME logical access channel.
No Xi=0, recoverability, spectral, or desired equality premise is supplied. -/
theorem canonical_decoder_is_original_logical_pinv
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    decoder (diaryProbe S c) (accessProbe S c J)=
      pinv (originalLogicalAccess S c J) := by
  calc
    decoder (diaryProbe S c) (accessProbe S c J)=
        diaryProbe S c ∘L pinv (accessProbe S c J) := by
      simp only [decoder,ContinuousLinearMap.comp_assoc,adjoint_pinv_gram_eq_pinv]
    _=pinv (originalLogicalAccess S c J) :=
      ContinuousLinearMap.ext (diary_pinv_access_apply S c J)

end P2OriginalCanonicalSchur

#print axioms P2OriginalCanonicalSchur.originalLogicalAccess
#print axioms P2OriginalCanonicalSchur.logicalAccess_diary
#print axioms P2OriginalCanonicalSchur.physical_access_same_range
#print axioms P2OriginalCanonicalSchur.diary_pinv_orthogonal
#print axioms P2OriginalCanonicalSchur.diary_pinv_access_apply
#print axioms P2OriginalCanonicalSchur.canonical_decoder_is_original_logical_pinv
