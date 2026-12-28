import SixBirdsBH.Adequacy.QuantumLinear

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Logical Hermitian trace-zero directions mapped into the actual complete
physical preparation/evolution channel, with formation averaged. -/
def physicalEmbedding (S : LegalSchedule order) (c : EvaporationClock n) :
    HS.TracelessSpace (Basis D) →ₗ[ℝ] HS.TracelessSpace (Basis (ClassicalWires D F Z)) :=
  (physicalEncodingChannel S c.val).tracelessMap

theorem physicalEmbedding_injective (S : LegalSchedule order) (c : EvaporationClock n) :
    Function.Injective (physicalEmbedding S c) := by
  intro v w he
  apply Subtype.ext
  apply HS.toMatrix_injective
  apply coherent_physical_relation_preservation S c (interiorSet (order:=order) c)
    (coherent_full_access_decoupled S c)
  rw [accessEncodingChannel_partialTrace,accessEncodingChannel_partialTrace]
  have hh := congrArg (fun x : HS.TracelessSpace (Basis (ClassicalWires D F Z)) => HS.toMatrix x.val) he
  exact congrArg (fun P => partialTraceRight (P.submatrix
    (physicalSelectionChart (accessSet (order:=order) c (interiorSet (order:=order) c))).symm
    (physicalSelectionChart (accessSet (order:=order) c (interiorSet (order:=order) c))).symm)) hh

/-- An actual subspace of physical matrix perturbations, not a free space of
catalog labels. Its metric is the inherited ordinary Hilbert-Schmidt metric. -/
def encodedDirectionSubmodule (S : LegalSchedule order) (c : EvaporationClock n) :
    Submodule ℝ (HS.TracelessSpace (Basis (ClassicalWires D F Z))) :=
  LinearMap.range (physicalEmbedding S c)

abbrev EncodedDirections (S : LegalSchedule order) (c : EvaporationClock n) :=
  encodedDirectionSubmodule S c

instance encodedDirectionsNormed (S : LegalSchedule order) (c : EvaporationClock n) :
    NormedAddCommGroup (EncodedDirections S c) := Submodule.normedAddCommGroup _

instance encodedDirectionsInner (S : LegalSchedule order) (c : EvaporationClock n) :
    InnerProductSpace ℝ (EncodedDirections S c) := Submodule.innerProductSpace _

instance encodedDirectionsFinite (S : LegalSchedule order) (c : EvaporationClock n) :
    FiniteDimensional ℝ (EncodedDirections S c) :=
  FiniteDimensional.of_injective (encodedDirectionSubmodule S c).subtype Subtype.val_injective

instance encodedDirectionsComplete (S : LegalSchedule order) (c : EvaporationClock n) :
    CompleteSpace (EncodedDirections S c) := FiniteDimensional.complete ℝ _

def encodingEquiv (S : LegalSchedule order) (c : EvaporationClock n) :
    HS.TracelessSpace (Basis D) ≃ₗ[ℝ] EncodedDirections S c :=
  LinearEquiv.ofInjective (physicalEmbedding S c) (physicalEmbedding_injective S c)

def diaryProbe (S : LegalSchedule order) (c : EvaporationClock n) :
    EncodedDirections S c →L[ℝ] HS.TracelessSpace (Basis D) :=
  (encodingEquiv S c).symm.toLinearMap.toContinuousLinearMap

def accessProbe (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    EncodedDirections S c →L[ℝ] HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) :=
  (((traceFamily (physicalSelectionChart (accessSet (order:=order) c J))).tracelessMap).comp
    (encodedDirectionSubmodule S c).subtype).toContinuousLinearMap

theorem diaryProbe_encoded (S : LegalSchedule order) (c : EvaporationClock n) (v : HS.TracelessSpace (Basis D)) :
    diaryProbe S c (encodingEquiv S c v)=v := (encodingEquiv S c).symm_apply_apply v

/-- The physical probe is exactly the original encoded access channel on
this concrete image, not the sibling's native pinching observation. -/
theorem accessProbe_encoded (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (v : HS.TracelessSpace (Basis D)) :
    accessProbe S c J (encodingEquiv S c v)=(accessEncodingChannel S c J).tracelessMap v := by
  apply Subtype.ext
  apply HS.toMatrix_injective
  change krausMap (traceFamily (physicalSelectionChart (accessSet (order:=order) c J))).op
      (krausMap (physicalEncodingChannel S c.val).op (HS.toMatrix v.val))=
    krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val)
  rw [traceFamily_map,accessEncodingChannel_partialTrace]

/-- Actual original quantum preparation at an explicitly chosen logical
base state. This is defined for every density, beyond stabilizer catalogs. -/
def encodedBase (S : LegalSchedule order) (c : EvaporationClock n) (τ : Density (Basis D)) :
    Density (Basis (ClassicalWires D F Z)) := (physicalEncodingChannel S c.val).apply τ

/-- Ordinary HS audit currency on actual physical directions. -/
def physicalAudit (S : LegalSchedule order) (c : EvaporationClock n)
    (v w : EncodedDirections S c) : ℝ := inner ℝ v w

/-- The audit operator is identity in the inherited physical HS geometry;
its nontrivial coordinate Gram is determined by the actual encoding. -/
def auditOperator (S : LegalSchedule order) (c : EvaporationClock n) :
    EncodedDirections S c →L[ℝ] EncodedDirections S c := ContinuousLinearMap.id ℝ _

theorem auditOperator_pairing (S : LegalSchedule order) (c : EvaporationClock n)
    (v w : EncodedDirections S c) : inner ℝ v (auditOperator S c w)=physicalAudit S c v w := rfl

theorem physicalAudit_nonnegative (S : LegalSchedule order) (c : EvaporationClock n)
    (v : EncodedDirections S c) : 0≤physicalAudit S c v v := real_inner_self_nonneg

theorem physicalAudit_null_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (v : EncodedDirections S c) : physicalAudit S c v v=0 ↔ v=0 := by
  exact inner_self_eq_zero

/-- There is no discarded nonzero audit-null direction. Both probes descend
to the (trivial) legal null quotient by their actual linearity. -/
theorem physical_null_legal (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (v : EncodedDirections S c)
    (hv : physicalAudit S c v v=0) : accessProbe S c J v=0 ∧ diaryProbe S c v=0 := by
  rw [(physicalAudit_null_iff S c v).mp hv]
  exact ⟨(accessProbe S c J).map_zero,(diaryProbe S c).map_zero⟩

end SixBirdsBH.Adequacy
