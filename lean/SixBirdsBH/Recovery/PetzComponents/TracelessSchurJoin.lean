import SixBirdsBH.Recovery.PetzComponents.TripleProduct
import SixBirdsBH.Recovery.PetzComponents.TracelessAdjoint
import SixBirdsBH.Recovery.PetzComponents.CanonicalSchur

/- UNFROZEN SOURCE DRAFT. No imports of private objects are adopted here.
All private imports are prospective fresh providers. Do not freeze/build before
current Triple24 proper114 kernel PASS. No raw-adjoint restriction is assumed. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace InnerProduct
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Adequacy SixBirdsNeedles.XiCore
open P2OriginalCompletedRecovery P2OriginalGoodAdjoint
open P2OriginalTripleProduct P2OriginalTracelessAdjoint

namespace P2OriginalTracelessSchurJoin
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : Nat} {order : ClassicalWires D F Z ≃ Fin n}

-- Taking trace uses actual channel completeness on BOTH occurrences of N.
theorem actual_adjoint_gram_trace
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) (Basis D)) :
    Matrix.trace (krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ)
      (krausMap (accessEncodingChannel S c J).op P)) =
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))*Matrix.trace P := by
  classical
  have h := congrArg Matrix.trace (actual_channel_triple_product S c J P)
  simpa only [trace_krausMap _ (accessEncodingChannel S c J).complete,
    Matrix.trace_smul,smul_eq_mul] using h

-- This is an EARNED image-specific tracelessness law, not general adjoint restriction.
theorem actual_adjoint_gram_on_traceless
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (v : HS.TracelessSpace (Basis D)) :
    Matrix.trace (krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ)
      (krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val))) = 0 := by
  rw [actual_adjoint_gram_trace,HS.traceless_trace,mul_zero]

-- TP of the ACTUAL completed family forces the actual fallback coefficient zero.
-- This holds on N(P) for every complex P; no support/desired probability premise.
theorem actual_fallback_trace_on_image_zero
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) (Basis D)) :
    Matrix.trace ((1-originalSupport S c J)*
      krausMap (accessEncodingChannel S c J).op P) = 0 := by
  classical
  have h := congrArg Matrix.trace (original_completed_map_actual_adjoint S c J
    (krausMap (accessEncodingChannel S c J).op P))
  have hc := original_coefficient_ne_zero S c J
  have hcancel :
      (((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹)*
        (((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))*Matrix.trace P) =
      Matrix.trace P := by
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  simp only [trace_krausMap _ (originalCompletedFamily S c J).complete,
    trace_krausMap _ (accessEncodingChannel S c J).complete,
    Matrix.trace_add,Matrix.trace_smul,(maximallyMixed (Basis D)).trace_one,
    smul_eq_mul,mul_one,actual_adjoint_gram_trace,hcancel] at h
  have hq : Matrix.trace P+(0 : ℂ)=Matrix.trace P+
      Matrix.trace ((1-originalSupport S c J)*
        krausMap (accessEncodingChannel S c J).op P) := by
    simpa only [add_zero] using h
  exact (add_left_cancel hq).symm

-- Exact actual recovery formula on the original encoded image, all entries intact.
theorem actual_completed_on_image
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) (Basis D)) :
    krausMap (originalCompletedFamily S c J).op
      (krausMap (accessEncodingChannel S c J).op P) =
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹ •
        krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ)
          (krausMap (accessEncodingChannel S c J).op P) := by
  classical
  rw [original_completed_map_actual_adjoint,actual_fallback_trace_on_image_zero,
    zero_smul,add_zero]

theorem actual_complex_NRN
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) (Basis D)) :
    krausMap (accessEncodingChannel S c J).op
      (krausMap (originalCompletedFamily S c J).op
        (krausMap (accessEncodingChannel S c J).op P)) =
      krausMap (accessEncodingChannel S c J).op P := by
  classical
  rw [actual_completed_on_image,krausMap_smul,actual_channel_triple_product,
    smul_smul,inv_mul_cancel₀ (original_coefficient_ne_zero S c J),one_smul]

-- Both restrictions are the canonical direct TP traceless maps, not recentered maps.
theorem actual_traceless_NRN_apply
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (v : HS.TracelessSpace (Basis D)) :
    logicalAccess S c J (completedRecovery S c J (logicalAccess S c J v)) =
      logicalAccess S c J v := by
  apply Subtype.ext
  apply HS.toMatrix_injective
  change krausMap (accessEncodingChannel S c J).op
    (krausMap (originalCompletedFamily S c J).op
      (krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val))) =
    krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val)
  exact actual_complex_NRN S c J (HS.toMatrix v.val)

theorem actual_traceless_NRN
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    logicalAccess S c J ∘L completedRecovery S c J ∘L logicalAccess S c J =
      logicalAccess S c J := by
  apply ContinuousLinearMap.ext
  intro v
  exact actual_traceless_NRN_apply S c J v

-- Earn N₀ N₀† N₀=c N₀ AFTER the actual trace/fallback bridge above.
theorem actual_traceless_adjoint_triple
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    logicalAccess S c J ∘L ((logicalAccess S c J)†) ∘L logicalAccess S c J =
      ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J) • logicalAccess S c J := by
  rw [original_traceless_adjoint]
  simp only [ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,
    actual_traceless_NRN]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_traceless_adjoint_reverse_triple
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ((logicalAccess S c J)†) ∘L logicalAccess S c J ∘L ((logicalAccess S c J)†) =
      ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J) • ((logicalAccess S c J)†) := by
  have h := congrArg ContinuousLinearMap.adjoint (actual_traceless_adjoint_triple S c J)
  simpa [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,
    map_smulₛₗ,starRingEnd_apply] using h

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_recovery_penrose_two
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    completedRecovery S c J ∘L logicalAccess S c J ∘L completedRecovery S c J =
      completedRecovery S c J := by
  simp only [original_recovery_is_scaled_traceless_adjoint,
    ContinuousLinearMap.comp_smul,ContinuousLinearMap.smul_comp,
    smul_smul,ContinuousLinearMap.comp_assoc]
  rw [actual_traceless_adjoint_reverse_triple (D:=D) (F:=F) (Z:=Z)
    (n:=n) (order:=order) S c J]
  simp only [smul_smul,mul_assoc,inv_mul_cancel₀ (ne_of_gt (original_scale_pos S c J)),mul_one]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_recovery_penrose_three
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (logicalAccess S c J ∘L completedRecovery S c J)† =
      logicalAccess S c J ∘L completedRecovery S c J := by
  simp [original_recovery_is_scaled_traceless_adjoint,
    ContinuousLinearMap.adjoint_comp,map_smulₛₗ,starRingEnd_apply]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem actual_recovery_penrose_four
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (completedRecovery S c J ∘L logicalAccess S c J)† =
      completedRecovery S c J ∘L logicalAccess S c J := by
  simp [original_recovery_is_scaled_traceless_adjoint,
    ContinuousLinearMap.adjoint_comp,map_smulₛₗ,starRingEnd_apply]

theorem actual_completed_recovery_is_pinv
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    completedRecovery S c J = pinv (logicalAccess S c J) := by
  exact pinv_unique (logicalAccess S c J) (completedRecovery S c J)
    (actual_traceless_NRN S c J) (actual_recovery_penrose_two S c J)
    (actual_recovery_penrose_three S c J) (actual_recovery_penrose_four S c J)

-- This rfl is ONLY between the two literal definitions of the SAME forward N₀.
-- It is not a claim that full-complex adjoint restricts definitionally to N₀†.
theorem actual_forward_map_is_original_logical_access
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    logicalAccess S c J = P2OriginalCanonicalSchur.originalLogicalAccess S c J := rfl

theorem original_canonical_decoder_is_completed_recovery
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    decoder (diaryProbe S c) (accessProbe S c J) = completedRecovery S c J := by
  rw [P2OriginalCanonicalSchur.canonical_decoder_is_original_logical_pinv,
    ← actual_forward_map_is_original_logical_access]
  exact (actual_completed_recovery_is_pinv S c J).symm

-- Explicit physical constructor return, on ALL access traceless directions, no Xi premise.
theorem original_canonical_decoder_is_actual_completed_CPTP_restriction
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    decoder (diaryProbe S c) (accessProbe S c J) =
      (originalCompletedFamily S c J).tracelessMap.toContinuousLinearMap :=
  original_canonical_decoder_is_completed_recovery S c J

end P2OriginalTracelessSchurJoin

#print axioms P2OriginalTracelessSchurJoin.actual_adjoint_gram_trace
#print axioms P2OriginalTracelessSchurJoin.actual_adjoint_gram_on_traceless
#print axioms P2OriginalTracelessSchurJoin.actual_fallback_trace_on_image_zero
#print axioms P2OriginalTracelessSchurJoin.actual_completed_on_image
#print axioms P2OriginalTracelessSchurJoin.actual_complex_NRN
#print axioms P2OriginalTracelessSchurJoin.actual_traceless_NRN_apply
#print axioms P2OriginalTracelessSchurJoin.actual_traceless_NRN
#print axioms P2OriginalTracelessSchurJoin.actual_traceless_adjoint_triple
#print axioms P2OriginalTracelessSchurJoin.actual_traceless_adjoint_reverse_triple
#print axioms P2OriginalTracelessSchurJoin.actual_recovery_penrose_two
#print axioms P2OriginalTracelessSchurJoin.actual_recovery_penrose_three
#print axioms P2OriginalTracelessSchurJoin.actual_recovery_penrose_four
#print axioms P2OriginalTracelessSchurJoin.actual_completed_recovery_is_pinv
#print axioms P2OriginalTracelessSchurJoin.actual_forward_map_is_original_logical_access
#print axioms P2OriginalTracelessSchurJoin.original_canonical_decoder_is_completed_recovery
#print axioms P2OriginalTracelessSchurJoin.original_canonical_decoder_is_actual_completed_CPTP_restriction
