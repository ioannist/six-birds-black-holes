import SixBirdsBH.Adequacy.EncodedPaths
import SixBirdsBH.Recovery.ClassicalEncoding

noncomputable section
open scoped BigOperators Matrix InnerProductSpace ComplexOrder
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery

/-- Actual diagonal traceless Hermitian logical operators. -/
def diagonalLogicalSubmodule (I : Type*) [Fintype I] : Submodule ℝ (HS.TracelessSpace I) where
  carrier := {v | (HS.toMatrix v.val).IsDiag}
  zero_mem' := by change (0 : CMatrix I I).IsDiag; exact Matrix.isDiag_zero
  add_mem' := by
    intro v w hv hw
    change (HS.toMatrix v.val+HS.toMatrix w.val).IsDiag
    exact hv.add hw
  smul_mem' := by
    intro s v hv
    change (s • HS.toMatrix v.val).IsDiag
    exact hv.smul s

abbrev DiagonalLogical (I : Type*) [Fintype I] := diagonalLogicalSubmodule I

instance diagonalLogicalNormed (I : Type*) [Fintype I] : NormedAddCommGroup (DiagonalLogical I) :=
  Submodule.normedAddCommGroup _
instance diagonalLogicalInner (I : Type*) [Fintype I] : InnerProductSpace ℝ (DiagonalLogical I) :=
  Submodule.innerProductSpace _
instance diagonalLogicalFinite (I : Type*) [Fintype I] : FiniteDimensional ℝ (DiagonalLogical I) :=
  FiniteDimensional.of_injective (diagonalLogicalSubmodule I).subtype Subtype.val_injective
instance diagonalLogicalComplete (I : Type*) [Fintype I] : CompleteSpace (DiagonalLogical I) :=
  FiniteDimensional.complete ℝ _

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- The already constructed physical encoding, restricted to diagonal logical
directions. No catalog-label carrier replaces the physical matrix image. -/
def classicalEmbedding (S : LegalSchedule order) (c : EvaporationClock n) :
    DiagonalLogical (Basis D) →ₗ[ℝ] EncodedDirections S c :=
  (encodingEquiv S c).toLinearMap.comp (diagonalLogicalSubmodule (Basis D)).subtype

theorem classicalEmbedding_injective (S : LegalSchedule order) (c : EvaporationClock n) :
    Function.Injective (classicalEmbedding S c) :=
  (encodingEquiv S c).injective.comp Subtype.val_injective

def classicalDirectionSubmodule (S : LegalSchedule order) (c : EvaporationClock n) :
    Submodule ℝ (EncodedDirections S c) := LinearMap.range (classicalEmbedding S c)

abbrev ClassicalDirections (S : LegalSchedule order) (c : EvaporationClock n) := classicalDirectionSubmodule S c

instance classicalDirectionsNormed (S : LegalSchedule order) (c : EvaporationClock n) :
    NormedAddCommGroup (ClassicalDirections S c) := Submodule.normedAddCommGroup _
instance classicalDirectionsInner (S : LegalSchedule order) (c : EvaporationClock n) :
    InnerProductSpace ℝ (ClassicalDirections S c) := Submodule.innerProductSpace _
instance classicalDirectionsFinite (S : LegalSchedule order) (c : EvaporationClock n) :
    FiniteDimensional ℝ (ClassicalDirections S c) :=
  FiniteDimensional.of_injective (classicalDirectionSubmodule S c).subtype Subtype.val_injective
instance classicalDirectionsComplete (S : LegalSchedule order) (c : EvaporationClock n) :
    CompleteSpace (ClassicalDirections S c) := FiniteDimensional.complete ℝ _

def classicalEncodingEquiv (S : LegalSchedule order) (c : EvaporationClock n) :
    DiagonalLogical (Basis D) ≃ₗ[ℝ] ClassicalDirections S c :=
  LinearEquiv.ofInjective (classicalEmbedding S c) (classicalEmbedding_injective S c)

def classicalInclusion (S : LegalSchedule order) (c : EvaporationClock n) :
    ClassicalDirections S c →L[ℝ] EncodedDirections S c :=
  (classicalDirectionSubmodule S c).subtype.toContinuousLinearMap

def classicalDiaryProbe (S : LegalSchedule order) (c : EvaporationClock n) :
    ClassicalDirections S c →L[ℝ] HS.TracelessSpace (Basis D) :=
  diaryProbe S c ∘L classicalInclusion S c

def classicalAccessProbe (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    ClassicalDirections S c →L[ℝ] HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) :=
  accessProbe S c J ∘L classicalInclusion S c

theorem classicalDiaryProbe_encoded (S : LegalSchedule order) (c : EvaporationClock n)
    (v : DiagonalLogical (Basis D)) : classicalDiaryProbe S c (classicalEncodingEquiv S c v)=v.val :=
  diaryProbe_encoded S c v.val

theorem classicalAccessProbe_encoded (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (v : DiagonalLogical (Basis D)) :
    classicalAccessProbe S c J (classicalEncodingEquiv S c v)=(accessEncodingChannel S c J).tracelessMap v.val :=
  accessProbe_encoded S c J v.val

theorem classicalDiaryProbe_diagonal (S : LegalSchedule order) (c : EvaporationClock n)
    (x : ClassicalDirections S c) : (HS.toMatrix (classicalDiaryProbe S c x).val).IsDiag := by
  obtain ⟨v,rfl⟩ := (classicalEncodingEquiv S c).surjective x
  rw [classicalDiaryProbe_encoded]
  exact v.property

def classicalAudit (S : LegalSchedule order) (c : EvaporationClock n)
    (x y : ClassicalDirections S c) : ℝ := physicalAudit S c x.val y.val

theorem classicalAudit_inner (S : LegalSchedule order) (c : EvaporationClock n)
    (x y : ClassicalDirections S c) : classicalAudit S c x y=inner ℝ x y := rfl

theorem classicalAudit_nonnegative (S : LegalSchedule order) (c : EvaporationClock n)
    (x : ClassicalDirections S c) : 0≤classicalAudit S c x x := real_inner_self_nonneg

theorem classicalAudit_null_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (x : ClassicalDirections S c) : classicalAudit S c x x=0 ↔ x=0 := by
  rw [classicalAudit_inner]
  exact inner_self_eq_zero

theorem classical_null_legal (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (x : ClassicalDirections S c)
    (hx : classicalAudit S c x x=0) : classicalAccessProbe S c J x=0 ∧ classicalDiaryProbe S c x=0 := by
  have hz := (classicalAudit_null_iff S c x).mp hx
  subst x
  exact ⟨(classicalAccessProbe S c J).map_zero,(classicalDiaryProbe S c).map_zero⟩

/-- Genuine diagonal logical densities at every positive-definite diagonal
base, and their actual physical encoded affine paths. -/
theorem classical_density_paths (S : LegalSchedule order) (c : EvaporationClock n)
    (τ : Density (Basis D)) (hτ : τ.matrix.PosDef) (hdiag : τ.matrix.IsDiag)
    (x : ClassicalDirections S c) :
    ∃ ε : ℝ,0<ε ∧ ∀ s : ℝ,|s|<ε → ∃ σ : Density (Basis D),σ.matrix.IsDiag ∧
      σ.matrix=τ.matrix+s • HS.toMatrix (classicalDiaryProbe S c x).val ∧
      ((physicalEncodingChannel S c.val).apply σ).matrix=(encodedBase S c τ).matrix+
        s • HS.toMatrix x.val.val.val := by
  obtain ⟨v,rfl⟩ := (classicalEncodingEquiv S c).surjective x
  obtain ⟨ε,hε,hpath⟩ := positive_base_perturbation τ hτ v.val
  refine ⟨ε,hε,?_⟩
  intro s hs
  let σ : Density (Basis D) := ⟨τ.matrix+s • HS.toMatrix v.val.val,(hpath s hs).1,(hpath s hs).2⟩
  refine ⟨σ,hdiag.add (v.property.smul s),?_,?_⟩
  · rw [classicalDiaryProbe_encoded]
  · change krausMap (physicalEncodingChannel S c.val).op (τ.matrix+s • HS.toMatrix v.val.val)=
      krausMap (physicalEncodingChannel S c.val).op τ.matrix+
        s • krausMap (physicalEncodingChannel S c.val).op (HS.toMatrix v.val.val)
    rw [krausMap_add]
    congr 1
    simpa only [Complex.coe_smul] using krausMap_smul (physicalEncodingChannel S c.val).op (s : ℂ) (HS.toMatrix v.val.val)

end SixBirdsBH.Adequacy
