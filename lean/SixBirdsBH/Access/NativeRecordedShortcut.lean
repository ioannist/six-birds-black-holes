import SixBirdsBH.Access.BellShortcut
import SixBirdsBH.Access.EncodedExterior
import SixBirdsBH.Instruments.MatchedImplementations

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding SixBirdsBH.Instruments

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem encoded_partner_recorded_shortcut (σ : Density A) (U : CMatrix Qubit Qubit)
    (hU : IsEncoding U) :
    (luders (liftedEarlyTarget U hU) (lifted_early_projective U hU)).recorded.apply (matchedBellSource σ U hU)=
      (luders liftedOutgoingRecord lifted_outgoing_projective).recorded.apply (matchedBellSource σ U hU) := by
  apply matched_recorded_channels _ _ _ _ (lifted_early_outgoing_commute U hU)
  intro t z he
  rw [lifted_bell_joint_probability,if_neg he]

/-- Full recorded-source return at the original preterminal physical cut.
Only B is measured in the replacement; measuring C as well changes this claim. -/
theorem native_partner_recorded_shortcut :
    (luders (liftedEarlyTarget phasePartnerUnitary phase_partner_isometry)
      (lifted_early_projective phasePartnerUnitary phase_partner_isometry)).recorded.apply
        ((encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex encodedCutChart)=
      (luders liftedOutgoingRecord lifted_outgoing_projective).recorded.apply
        ((encodedPartnerSchedule.atCut (phaseInitial false) 2).reindex encodedCutChart) := by
  rw [encoded_actual_cut_return,encoded_partner_prepared_return]
  exact encoded_partner_recorded_shortcut _ _ _

theorem native_radiation_recorded_shortcut :
    (luders (earlyTarget phasePartnerUnitary phase_partner_isometry)
      (early_target_projective phasePartnerUnitary phase_partner_isometry)).recorded.apply
        (encodedCurrentRadiation.reindex encodedRadiationBasis)=
      (luders outgoingRecord outgoing_record_projective).recorded.apply
        (encodedCurrentRadiation.reindex encodedRadiationBasis) := by
  rw [encoded_current_radiation_return]
  apply matched_recorded_channels _ _ _ _ (early_outgoing_commute _ _)
  intro t z he
  rw [encoded_bell_joint_probability,if_neg he]

end SixBirdsBH.Access
