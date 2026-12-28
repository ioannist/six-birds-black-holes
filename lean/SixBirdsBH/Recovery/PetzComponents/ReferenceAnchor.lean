import SixBirdsBH.Recovery.PetzComponents.SupportedPetz

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open P2OriginalCompletedRecovery P2OriginalGoodAdjoint P2OriginalSupportedPetz

namespace P2OriginalSupportedPetzReferenceAnchor

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem actualAdjoint_one (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    actualAdjoint S c J 1=(1 : CMatrix (Basis D) (Basis D)) := by
  classical
  unfold actualAdjoint krausMap
  simpa only [Matrix.mul_one,Matrix.conjTranspose_conjTranspose] using
    (accessEncodingChannel S c J).complete

theorem actualAdjoint_support (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    actualAdjoint S c J (originalSupport S c J)=(1 : CMatrix (Basis D) (Basis D)) := by
  classical
  simpa only [Matrix.mul_one,originalSupport_square,actualAdjoint_one] using
    actualAdjoint_compression S c J
      (1 : CMatrix (Basis (Selected (accessSet (order:=order) c J)))
        (Basis (Selected (accessSet (order:=order) c J))))

theorem actualAdjoint_output (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    actualAdjoint S c J (originalOutput S c J)=
      originalAlpha S c J • (1 : CMatrix (Basis D) (Basis D)) := by
  rw [originalOutput_eq,actualAdjoint_real_smul,actualAdjoint_support]

theorem output_offsupport_zero (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (1-originalSupport S c J)*originalOutput S c J=0 := by
  rw [originalOutput_eq,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,
    originalSupport_square,sub_self,smul_zero]

theorem ordinaryPetz_output (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ordinaryPetz S c J (originalOutput S c J)=(maximallyMixed (Basis D)).matrix := by
  have hα : originalAlpha S c J≠0 := ne_of_gt (originalAlpha_pos S c J)
  have hc : ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)⁻¹*
      originalAlpha S c J=(Fintype.card (Basis D) : ℝ)⁻¹ := by
    rw [mul_inv,mul_assoc,inv_mul_cancel₀ hα,mul_one]
  rw [ordinaryPetz_real_coefficient,actualAdjoint_output,smul_smul,hc]
  exact (uniform_matrix_real (Basis D)).symm

theorem actual_completed_output (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    krausMap (originalCompletedFamily S c J).op (originalOutput S c J)=
      (maximallyMixed (Basis D)).matrix := by
  rw [actual_completed_is_uniform_Petz,ordinaryPetz_output,output_offsupport_zero,
    Matrix.trace_zero,zero_smul,add_zero]

theorem actual_completed_reference (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (originalCompletedFamily S c J).apply (accessMarginal (coherentScheduleState S c J))=
      maximallyMixed (Basis D) := by
  apply density_ext
  exact actual_completed_output S c J

theorem actual_completed_channel_reference (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    krausMap (originalCompletedFamily S c J).op
      (krausMap (accessEncodingChannel S c J).op (maximallyMixed (Basis D)).matrix)=
      (maximallyMixed (Basis D)).matrix := by
  rw [originalOutput_is_channel_reference,actual_completed_output]

end P2OriginalSupportedPetzReferenceAnchor

#print axioms P2OriginalSupportedPetzReferenceAnchor.actualAdjoint_one
#print axioms P2OriginalSupportedPetzReferenceAnchor.actualAdjoint_support
#print axioms P2OriginalSupportedPetzReferenceAnchor.actualAdjoint_output
#print axioms P2OriginalSupportedPetzReferenceAnchor.output_offsupport_zero
#print axioms P2OriginalSupportedPetzReferenceAnchor.ordinaryPetz_output
#print axioms P2OriginalSupportedPetzReferenceAnchor.actual_completed_output
#print axioms P2OriginalSupportedPetzReferenceAnchor.actual_completed_reference
#print axioms P2OriginalSupportedPetzReferenceAnchor.actual_completed_channel_reference
