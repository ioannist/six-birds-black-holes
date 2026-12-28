import SixBirdsBH.Recovery.LogicalEncoding
import SixBirdsBH.Recovery.ChannelOperator

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def physicalEncodingChannel (S : LegalSchedule order) (t : ℕ) :
    KrausFamily (Basis D) (Basis (ClassicalWires D F Z)) ((F → Bool) × (Unit × Unit)) :=
  uniformFamily (conditionedPhysicalChannel S t)

def accessEncodingChannel (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    KrausFamily (Basis D) (Basis (Selected (accessSet (order:=order) c J)))
      ((F → Bool) × ((Unit × Unit) × Basis (Unselected (accessSet (order:=order) c J)))) :=
  uniformFamily (conditionedAccessChannel S c J)

/-- The inaccessible formation mixture is the original physical channel,
not a decoder branch with access to the unknown formation label. -/
theorem accessEncodingChannel_choi (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ((accessEncodingChannel S c J).withReference (Basis D)).apply (bellDensity (Basis D))=
      referenceAccess (coherentScheduleState S c J) := by
  apply density_ext
  rw [accessEncodingChannel,uniformFamily_reference]
  simp_rw [conditionedAccessChannel_choi]
  exact (coherent_referenceAccess_average S c J).symm

/-- Full response on every logical matrix, including off-diagonal inputs,
returned to the original prepare/evolve/discard construction. -/
theorem accessEncodingChannel_response (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) _) :
    encodedOperator (referenceAccess (coherentScheduleState S c J)) P=
      krausMap (accessEncodingChannel S c J).op P := by
  rw [← accessEncodingChannel_choi S c J,← KrausFamily.encodedOperator_apply,encodedOperator_bell]

/-- The selected probe really is partial trace of the full physical encoded
operator. This identity is valid for all matrices, not just states. -/
theorem accessEncodingChannel_partialTrace (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (P : CMatrix (Basis D) _) :
    krausMap (accessEncodingChannel S c J).op P=
      partialTraceRight ((krausMap (physicalEncodingChannel S c.val).op P).submatrix
        (physicalSelectionChart (accessSet (order:=order) c J)).symm
        (physicalSelectionChart (accessSet (order:=order) c J)).symm) := by
  rw [← traceFamily_map]
  unfold accessEncodingChannel physicalEncodingChannel
  rw [uniformFamily_map,uniformFamily_map,krausMap_smul,krausMap_sum]
  apply congrArg ((Fintype.card (F → Bool) : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro f _
  exact (conditionedPhysicalChannel S c.val f).comp_map _ P

/-- Recovery gives a genuine physical linear left inverse on the entire
logical matrix space, after the original physical partial trace. -/
theorem coherent_physical_left_inverse (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J) :
    ∃ k : ℕ,∃ M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) (Fin k),
      ∀ P : CMatrix (Basis D) _,krausMap M.op (krausMap (accessEncodingChannel S c J).op P)=P := by
  obtain ⟨k,M,hM⟩ := (coherent_schedule_decoupled_iff_recovery S c J).mp h
  refine ⟨k,M,?_⟩
  intro P
  rw [← accessEncodingChannel_response]
  exact M.recovery_left_inverse _ hM P

theorem coherent_physical_relation_preservation (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (h : CoherentSuccess S c J)
    (P Q : CMatrix (Basis D) _)
    (he : krausMap (accessEncodingChannel S c J).op P=krausMap (accessEncodingChannel S c J).op Q) : P=Q := by
  obtain ⟨k,M,hM⟩ := coherent_physical_left_inverse S c J h
  rw [← hM P,← hM Q,he]

end SixBirdsBH.Recovery
