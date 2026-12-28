import SixBirdsBH.Recovery.PetzComponents.SupportedPetz
import SixBirdsBH.Recovery.PetzComponents.CanonicalAffineRecovery
import SixBirdsBH.Recovery.PetzComponents.NextUniformComplexReference

/- SOURCE PROPOSAL ONLY, authored by /root/pair_repair_finish.
   Proposed public destination: SixBirdsBH/Adequacy/Petz.lean.
   No canonical file is installed by this packet. No compilation, independent
   review, original-row promotion, or kernel/physics credit is claimed.

   SupportedPetz and CanonicalAffineRecovery have accepted component evidence.
   NextUniformComplexReference is genuinely SOURCE-reviewed but kernel-pending.
   Its uses below therefore remain future applicability, not accepted results.

   This is an earned conjunction about actual existing maps. No record field,
   decoder variable, desired inverse, desired Bell return, alternate metric,
   support assumption, or arbitrary faithful reference is a new premise.
   The completed Petz identification and physical metric are unconditional.
   Only the final two exact-return clauses require actual physicalXi=0. -/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder MatrixOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Adequacy SixBirdsNeedles.XiCore
open P2OriginalCompletedRecovery P2OriginalSupportedPetz
open P2OriginalCanonicalAffineRecovery P2OriginalUniformComplexReferenceProposal

namespace SixBirdsBH.Adequacy.OriginalPetz

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Proposed original P2.PETZ return on the actual finite Clifford family.
The reference is fixed sigma0=I/d. Omega is the actual averaged channel output.
The supported CFC-root Petz map is completed by its specified uniform fallback.
That SAME completed map equals the original physical-metric affine XiCore
decoder, is positive and trace preserving at every finite reference extension,
and, when the actual physical residual is zero, returns every complex logical
operator for each formation and every mixed/entangled reference input. -/
theorem original_P2_Petz_public_return
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    accessEncodingChannel S c J=uniformFamily (conditionedAccessChannel S c J) ∧
    (maximallyMixed (Basis D)).matrix=
      Matrix.diagonal (fun _ => (Fintype.card (Basis D) : ℂ)⁻¹) ∧
    ((accessReference S c J).matrix=originalOutput S c J ∧
      (accessReference S c J).matrix=
        krausMap (accessEncodingChannel S c J).op (maximallyMixed (Basis D)).matrix) ∧
    (originalOutput S c J*flatInverse S c J*originalOutput S c J=originalOutput S c J ∧
      flatInverse S c J*originalOutput S c J*flatInverse S c J=flatInverse S c J ∧
      (originalOutput S c J*flatInverse S c J)ᴴ=originalOutput S c J*flatInverse S c J ∧
      (flatInverse S c J*originalOutput S c J)ᴴ=flatInverse S c J*originalOutput S c J) ∧
    (∀ Y : CMatrix (Basis (Selected (accessSet (order:=order) c J)))
        (Basis (Selected (accessSet (order:=order) c J))),
      (ordinaryPetz S c J Y=
        CFC.sqrt ((maximallyMixed (Basis D)).matrix) *
          krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ)
            (CFC.sqrt (flatInverse S c J)*Y*CFC.sqrt (flatInverse S c J)) *
              CFC.sqrt ((maximallyMixed (Basis D)).matrix)) ∧
      ordinaryPetz S c J Y=krausMap (ordinaryPetzKraus S c J) Y ∧
      Matrix.trace (ordinaryPetz S c J Y)=Matrix.trace (originalSupport S c J*Y)) ∧
    (∀ Y : CMatrix (Basis (Selected (accessSet (order:=order) c J)))
        (Basis (Selected (accessSet (order:=order) c J))),
      krausMap (originalCompletedFamily S c J).op Y=
        ordinaryPetz S c J Y+
          Matrix.trace ((1-originalSupport S c J)*Y) • (maximallyMixed (Basis D)).matrix) ∧
    (∀ (T : Type*) [Fintype T] [DecidableEq T]
        (Y : CMatrix (T × Basis (Selected (accessSet (order:=order) c J)))
          (T × Basis (Selected (accessSet (order:=order) c J)))),
      (Y.PosSemidef →
        (krausMap ((originalCompletedFamily S c J).withReference T).op Y).PosSemidef) ∧
      Matrix.trace (krausMap ((originalCompletedFamily S c J).withReference T).op Y)=
        Matrix.trace Y) ∧
    (physicalXi S c J=xi (diaryProbe S c) (accessProbe S c J) ∧
      ∀ Y : HS.HermitianSpace (Basis (Selected (accessSet (order:=order) c J))),
        (originalCompletedFamily S c J).hermitianMap Y=
          HS.realTrace _ Y • densityHS (maximallyMixed (Basis D))+
            (decoder (diaryProbe S c) (accessProbe S c J) (centeredAccess S c J Y)).val) ∧
    (physicalXi S c J=0 → ∀ (f : F → Bool) (P : CMatrix (Basis D) (Basis D)),
      krausMap (originalCompletedFamily S c J).op
        (krausMap (conditionedAccessChannel S c J f).op P)=P) ∧
    (physicalXi S c J=0 → ∀ (T : Type*) [Fintype T] [DecidableEq T]
        (f : F → Bool) (ρ : Density (T × Basis D)),
      ((originalCompletedFamily S c J).withReference T).apply
        (((conditionedAccessChannel S c J f).withReference T).apply ρ)=ρ) := by
  refine ⟨rfl,rfl,?_,flatInverse_Penrose S c J,?_,
    actual_completed_is_uniform_Petz S c J,?_,⟨rfl,canonical_hermitian_recovery S c J⟩,?_,?_⟩
  · exact ⟨originalOutput_is_channel_reference S c J,rfl⟩
  · intro Y
    exact ⟨rfl,ordinaryPetz_as_kraus S c J Y,ordinaryPetz_supported_trace S c J Y⟩
  · intro T _ _ Y
    constructor
    · intro hY
      exact krausMap_positive _ Y hY
    · exact trace_krausMap ((originalCompletedFamily S c J).withReference T).op
        ((originalCompletedFamily S c J).withReference T).complete Y
  · intro hXi f P
    exact original_completed_conditioned_left_inverse_of_Xi_zero S c J hXi f P
  · intro hXi T _ _ f ρ
    exact original_completed_arbitrary_reference_conditioned_return S c J hXi f ρ

end SixBirdsBH.Adequacy.OriginalPetz

#print axioms SixBirdsBH.Adequacy.OriginalPetz.original_P2_Petz_public_return
