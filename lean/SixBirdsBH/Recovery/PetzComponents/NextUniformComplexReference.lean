import SixBirdsBH.Recovery.PetzComponents.NamedFullReturn
import SixBirdsBH.Recovery.ResponseObstruction
import SixBirdsBH.Recovery.LogicalEncoding

/- SOURCE PROPOSAL ONLY, authored by /root/narrow_successor.
   Not compiled, independently reviewed, accepted, or integrated.
   The imports name the already accepted mathematical source namespaces;
   no private object, runtime path, or old build authorization is selected.
   The first helper consumes the existing semantic CoherentSuccess criterion.
   The two Xi0 endpoints derive that criterion from the actual physical Xi.
   No new decoder or supplied Bell-return equality appears in their premises.
   An actual ROOT-owned dependency plan and genuine nonauthor source review
   are required before any execution or kernel claim.

   The completed recovery is the SAME fixed-sigma=I/d supported-Petz plus
   fallback family identified in the accepted SupportedPetz source.
   The final statement preserves every complex off-diagonal reference block.
   It does not assert arbitrary faithful Petz reference states, bare-map
   global trace preservation, or completion of the original P2 obligation. -/

noncomputable section
open scoped BigOperators Matrix
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Adequacy P2OriginalCompletedRecovery P2OriginalNamedFullReturn

namespace P2OriginalUniformComplexReferenceProposal

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem original_completed_conditioned_left_inverse
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hd : CoherentSuccess S c J)
    (f : F → Bool) (P : CMatrix (Basis D) (Basis D)) :
    krausMap (originalCompletedFamily S c J).op
      (krausMap (conditionedAccessChannel S c J f).op P)=P := by
  rw [← conditionedAccessChannel_response]
  exact (originalCompletedFamily S c J).recovery_left_inverse
    (conditionedReferenceAccess S c J f)
    (original_named_uniform_formation S c J hd f) P

theorem original_completed_conditioned_left_inverse_of_Xi_zero
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hXi : physicalXi S c J=0)
    (f : F → Bool) (P : CMatrix (Basis D) (Basis D)) :
    krausMap (originalCompletedFamily S c J).op
      (krausMap (conditionedAccessChannel S c J f).op P)=P :=
  original_completed_conditioned_left_inverse S c J
    (zero_physicalXi_coherent_success S c J hXi) f P

theorem original_completed_arbitrary_reference_conditioned_return
    {T : Type*} [Fintype T] [DecidableEq T]
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hXi : physicalXi S c J=0)
    (f : F → Bool) (ρ : Density (T × Basis D)) :
    ((originalCompletedFamily S c J).withReference T).apply
      (((conditionedAccessChannel S c J f).withReference T).apply ρ)=ρ := by
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  letI : Nonempty T := ⟨r⟩
  have hb : referenceBlock
      (((originalCompletedFamily S c J).withReference T).apply
        (((conditionedAccessChannel S c J f).withReference T).apply ρ)) r s=
      referenceBlock ρ r s := by
    rw [← (originalCompletedFamily S c J).referenceBlock_apply,
      ← (conditionedAccessChannel S c J f).referenceBlock_apply]
    exact original_completed_conditioned_left_inverse_of_Xi_zero
      S c J hXi f (referenceBlock ρ r s)
  exact congrArg (fun M : CMatrix (Basis D) (Basis D) => M a b) hb

end P2OriginalUniformComplexReferenceProposal
