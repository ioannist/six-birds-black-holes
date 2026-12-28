import SixBirdsBH.Access.Partner.TargetFirst
import SixBirdsBH.Instruments.TargetFirstCriterion

noncomputable section
namespace SixBirdsBH.P74AllCapTargetFirst
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Decoding
open SixBirdsBH.Exploration.PartnerHistory SixBirdsBH.P74AllCapZero
open SixBirdsBH.P9FinitePVMTargetFirst

/-- Actual original native applicability of the independent finite-PVM iff.
The generic theorem is a fresh Source prerequisite, never a private-export adoption. -/
theorem no_actual_whole_branch_tag {B : Type*} (a : ℕ)
    (f : (BellOutcome × Basis (AncillaWires Bool a)) → B) (decode : B → Qubit) :
    ∀ d : Bool,¬∀ (t : Qubit) (r : Unit × (BellOutcome × Basis (AncillaWires Bool a))),
      (targetNative a).branch (t,r) (preparedPhysical d).matrix=
        if t=decode (f r.2) then (nativeContext a).branch r (preparedPhysical d).matrix else 0 := by
  intro d htag
  have hcore := target_first_exact_branch_iff (nativeContext a)
    (referencePOVM (R:=BellOutcome) partnerPOVM)
    (reference_povm_projective partnerPOVM partner_projective)
    (fun r=>decode (f r.2)) (preparedPhysical d)
  have hz := hcore.mpr (by
    simpa only [targetNative,partnerLuders,reference_luders] using htag)
  apply zeroerror_failure a f decode d
  simpa only [targetNative,partnerLuders,reference_luders] using hz
end SixBirdsBH.P74AllCapTargetFirst
