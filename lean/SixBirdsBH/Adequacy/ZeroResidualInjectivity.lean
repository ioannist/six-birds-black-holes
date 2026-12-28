import SixBirdsBH.Adequacy.RecoveryBridge
import SixBirdsBH.Recovery.OperatorInjectivity

noncomputable section
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem zero_physicalXi_traceless_injective (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : physicalXi S c J=0) :
    Function.Injective (accessEncodingChannel S c J).tracelessMap := by
  have hk := (physicalXi_zero_iff_kernel S c J).mp h
  intro v w he
  have hz : (accessEncodingChannel S c J).tracelessMap (v-w)=0 := by rw [map_sub,he,sub_self]
  have hl : accessProbe S c J (encodingEquiv S c (v-w))=0 := (accessProbe_encoded S c J (v-w)).trans hz
  have hd := hk hl
  have hv : v-w=0 := (diaryProbe_encoded S c (v-w)).symm.trans hd
  exact sub_eq_zero.mp hv

theorem zero_physicalXi_operator_injective (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : physicalXi S c J=0) :
    Function.Injective (encodedOperator (referenceAccess (coherentScheduleState S c J))) := by
  have hi := (accessEncodingChannel S c J).operatorMap_injective_of_traceless
    (zero_physicalXi_traceless_injective S c J h)
  intro P Q he
  apply hi
  simpa only [accessEncodingChannel_response] using he

end SixBirdsBH.Adequacy
