import SixBirdsBH.Recovery.PetzComponents.TracelessSchurJoin
import SixBirdsBH.Recovery.PetzComponents.ReferenceAnchor

/- UNFROZEN SOURCE candidate. Join16/fresh155 and Anchor8/fresh81 are
   explicitly UNACCEPTED source dependencies pending ROOT actual recognition.
   This affine identity does not assert Xi=0, success, or full Ref/E_F recovery. -/
noncomputable section
open scoped BigOperators Matrix InnerProductSpace Classical ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Adequacy SixBirdsNeedles.XiCore
open P2OriginalCompletedRecovery P2OriginalTracelessSchurJoin
open P2OriginalSupportedPetzReferenceAnchor

namespace P2OriginalCanonicalAffineRecovery

section DensityCarrier
variable {I : Type*} [Fintype I] [DecidableEq I]

/- The original density's entire Hermitian matrix in the canonical HS carrier. -/
def densityHS (ρ : Density I) : HS.HermitianSpace I :=
  HS.hermitianEquiv I ⟨ρ.matrix,by
    change ρ.matrixᴴ=ρ.matrix
    exact ρ.positive.isHermitian.eq⟩

theorem densityHS_matrix (ρ : Density I) : HS.toMatrix (densityHS ρ)=ρ.matrix := rfl

theorem realTrace_densityHS (ρ : Density I) : HS.realTrace I (densityHS ρ)=1 := by
  change (Matrix.trace ρ.matrix).re=1
  rw [ρ.trace_one]
  rfl

end DensityCarrier

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/- Omega is the actual original access channel applied to the fixed sigma=I/d. -/
def accessReference (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    Density (Basis (Selected (accessSet (order:=order) c J))) :=
  (accessEncodingChannel S c J).apply (maximallyMixed (Basis D))

theorem accessReference_is_original_output (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :
    accessReference S c J=accessMarginal (coherentScheduleState S c J) :=
  original_uniform_output S c J

/- The actual reference anchor is consumed from Anchor8, not assumed as a field. -/
theorem actual_reference_hs_recovered (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :
    (originalCompletedFamily S c J).hermitianMap (densityHS (accessReference S c J))=
      densityHS (maximallyMixed (Basis D)) := by
  apply HS.toMatrix_injective
  change krausMap (originalCompletedFamily S c J).op
    (krausMap (accessEncodingChannel S c J).op (maximallyMixed (Basis D)).matrix)=
      (maximallyMixed (Basis D)).matrix
  exact actual_completed_channel_reference S c J

/- Every Hermitian input is centered using ITS real trace and the actual Omega.
   Membership in the actual traceless carrier is earned from trace(Omega)=1. -/
def centeredAccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : HS.HermitianSpace (Basis (Selected (accessSet (order:=order) c J)))) :
    HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) :=
  ⟨Y-HS.realTrace _ Y • densityHS (accessReference S c J),by
    change HS.realTrace _ (Y-HS.realTrace _ Y • densityHS (accessReference S c J))=0
    rw [map_sub,map_smul,realTrace_densityHS]
    simp only [smul_eq_mul,mul_one,sub_self]⟩

theorem centeredAccess_matrix (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (Y : HS.HermitianSpace (Basis (Selected (accessSet (order:=order) c J)))) :
    HS.toMatrix (centeredAccess S c J Y).val=
      HS.toMatrix Y-HS.realTrace _ Y • (accessReference S c J).matrix := rfl

theorem centeredDensity_matrix (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (Y : Density (Basis (Selected (accessSet (order:=order) c J)))) :
    HS.toMatrix (centeredAccess S c J (densityHS Y)).val=
      Y.matrix-(accessReference S c J).matrix := by
  rw [centeredAccess_matrix,densityHS_matrix,realTrace_densityHS,one_smul]

/- ALL Hermitian inputs, including arbitrary real trace, singular/lost directions.
   The decoder is the EXISTING canonical XiCore decoder with the original metric. -/
theorem canonical_hermitian_recovery (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (Y : HS.HermitianSpace (Basis (Selected (accessSet (order:=order) c J)))) :
    (originalCompletedFamily S c J).hermitianMap Y=
      HS.realTrace _ Y • densityHS (maximallyMixed (Basis D))+
        (decoder (diaryProbe S c) (accessProbe S c J) (centeredAccess S c J Y)).val := by
  rw [original_canonical_decoder_is_actual_completed_CPTP_restriction]
  change (originalCompletedFamily S c J).hermitianMap Y=
    HS.realTrace _ Y • densityHS (maximallyMixed (Basis D))+
      (originalCompletedFamily S c J).hermitianMap
        (Y-HS.realTrace _ Y • densityHS (accessReference S c J))
  rw [map_sub,map_smul,actual_reference_hs_recovered]
  abel

/- On physical densities the scalar coefficient is exactly1; no state is rescaled. -/
theorem canonical_density_recovery (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (Y : Density (Basis (Selected (accessSet (order:=order) c J)))) :
    ((originalCompletedFamily S c J).apply Y).matrix=
      (maximallyMixed (Basis D)).matrix+
        HS.toMatrix (decoder (diaryProbe S c) (accessProbe S c J)
          (centeredAccess S c J (densityHS Y))).val := by
  have h := congrArg (fun v : HS.HermitianSpace (Basis D) => HS.toMatrix v)
    (canonical_hermitian_recovery S c J (densityHS Y))
  simpa only [KrausFamily.hermitianMap_matrix,HS.toMatrix_add,HS.toMatrix_smul,
    densityHS_matrix,realTrace_densityHS,one_smul] using h

/- Positivity comes from equality to the SAME actual CPTP output, not a new law. -/
theorem canonical_density_formula_positive (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (Y : Density (Basis (Selected (accessSet (order:=order) c J)))) :
    ((maximallyMixed (Basis D)).matrix+
      HS.toMatrix (decoder (diaryProbe S c) (accessProbe S c J)
        (centeredAccess S c J (densityHS Y))).val).PosSemidef := by
  rw [← canonical_density_recovery S c J Y]
  exact ((originalCompletedFamily S c J).apply Y).positive

theorem canonical_density_formula_trace_one (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z))
    (Y : Density (Basis (Selected (accessSet (order:=order) c J)))) :
    Matrix.trace ((maximallyMixed (Basis D)).matrix+
      HS.toMatrix (decoder (diaryProbe S c) (accessProbe S c J)
        (centeredAccess S c J (densityHS Y))).val)=1 := by
  rw [← canonical_density_recovery S c J Y]
  exact ((originalCompletedFamily S c J).apply Y).trace_one

end P2OriginalCanonicalAffineRecovery

#print axioms P2OriginalCanonicalAffineRecovery.densityHS
#print axioms P2OriginalCanonicalAffineRecovery.densityHS_matrix
#print axioms P2OriginalCanonicalAffineRecovery.realTrace_densityHS
#print axioms P2OriginalCanonicalAffineRecovery.accessReference
#print axioms P2OriginalCanonicalAffineRecovery.accessReference_is_original_output
#print axioms P2OriginalCanonicalAffineRecovery.actual_reference_hs_recovered
#print axioms P2OriginalCanonicalAffineRecovery.centeredAccess
#print axioms P2OriginalCanonicalAffineRecovery.centeredAccess_matrix
#print axioms P2OriginalCanonicalAffineRecovery.centeredDensity_matrix
#print axioms P2OriginalCanonicalAffineRecovery.canonical_hermitian_recovery
#print axioms P2OriginalCanonicalAffineRecovery.canonical_density_recovery
#print axioms P2OriginalCanonicalAffineRecovery.canonical_density_formula_positive
#print axioms P2OriginalCanonicalAffineRecovery.canonical_density_formula_trace_one
