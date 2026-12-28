import SixBirdsBH.Horizon.SectorCode
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Basis

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (I E : S → Type*) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]

abbrev SharedLogical := (s : S) × (I s × E s)
abbrev SharedInterior := (s : S) × I s
abbrev SharedExterior := (s : S) × E s

/-- The same sector label is carried on both physical sides. Exterior
logical dimensions are arbitrary and may vary from sector to sector. -/
def sharedCenterPlacement (x : SharedLogical I E) : SharedInterior I × SharedExterior E :=
  (⟨x.1,x.2.1⟩,⟨x.1,x.2.2⟩)

theorem shared_center_placement_injective : Function.Injective (sharedCenterPlacement I E) := by
  rintro ⟨s,i,e⟩ ⟨t,j,f⟩ h
  have hs : s=t := congrArg (fun p => p.1.1) h
  subst t
  have hi : i=j := by
    have hh := congrArg Prod.fst h
    simpa [sharedCenterPlacement] using hh
  have he : e=f := by
    have hh := congrArg Prod.snd h
    simpa [sharedCenterPlacement] using hh
  subst j
  subst f
  rfl

def sharedCenterEncoding :
    CMatrix (SharedInterior I × SharedExterior E) (SharedLogical I E) :=
  fun p x => if p=sharedCenterPlacement I E x then 1 else 0

theorem shared_center_encoding_isometry : IsEncoding (sharedCenterEncoding I E) := by
  ext x y
  simp [sharedCenterEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mul_ite, Matrix.one_apply, (shared_center_placement_injective I E).eq_iff, eq_comm]

/-- Block restriction of an arbitrary physical exterior operator. -/
def sharedExteriorRestriction (A : CMatrix (SharedExterior E) (SharedExterior E)) :
    ∀ s, CMatrix (E s) (E s) := fun s e f => A ⟨s,e⟩ ⟨s,f⟩

/-- The full logical exterior algebra, including noncommuting within-sector
operators whenever a logical exterior has dimension greater than one. -/
def sharedExteriorBlocks (X : ∀ s, CMatrix (E s) (E s)) :
    CMatrix (SharedLogical I E) (SharedLogical I E) :=
  Matrix.blockDiagonal' (fun s => (1 : CMatrix (I s) (I s)) ⊗ₖ X s)

theorem shared_center_compression_entry
    (A : CMatrix (SharedExterior E) (SharedExterior E)) (x y : SharedLogical I E) :
    ((sharedCenterEncoding I E)ᴴ *
      ((1 : CMatrix (SharedInterior I) (SharedInterior I)) ⊗ₖ A) *
      sharedCenterEncoding I E) x y =
    (1 : CMatrix (SharedInterior I) (SharedInterior I))
      (sharedCenterPlacement I E x).1 (sharedCenterPlacement I E y).1 *
      A (sharedCenterPlacement I E x).2 (sharedCenterPlacement I E y).2 := by
  simp [sharedCenterEncoding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kronecker_apply, ite_mul, mul_ite]

/-- Compression of the entire physical exterior matrix algebra is computed
from the graph isometry. No block-algebra conclusion is an input premise. -/
theorem shared_center_exterior_compression
    (A : CMatrix (SharedExterior E) (SharedExterior E)) :
    (sharedCenterEncoding I E)ᴴ *
      ((1 : CMatrix (SharedInterior I) (SharedInterior I)) ⊗ₖ A) *
      sharedCenterEncoding I E = sharedExteriorBlocks I E (sharedExteriorRestriction E A) := by
  ext ⟨s,i,e⟩ ⟨t,j,f⟩
  rw [shared_center_compression_entry]
  by_cases hst : s=t
  · subst t
    simp [sharedCenterPlacement, sharedExteriorBlocks, sharedExteriorRestriction,
      Matrix.kronecker_apply, Matrix.one_apply]
  · simp [sharedCenterPlacement, sharedExteriorBlocks, sharedExteriorRestriction,
      Matrix.blockDiagonal'_apply_ne _ _ _ hst, Matrix.one_apply, Sigma.mk.inj_iff, hst]

theorem shared_exterior_restriction_surjective : Function.Surjective (sharedExteriorRestriction E) := by
  intro X
  refine ⟨Matrix.blockDiagonal' X, ?_⟩
  funext s e f
  exact Matrix.blockDiagonal'_apply_eq X s e f

/-- Every logical exterior block family is exposed by an actual physical
exterior operator, including arbitrary off-diagonal entries within a sector. -/
theorem shared_center_exterior_exposure (X : ∀ s, CMatrix (E s) (E s)) :
    (sharedCenterEncoding I E)ᴴ *
      ((1 : CMatrix (SharedInterior I) (SharedInterior I)) ⊗ₖ Matrix.blockDiagonal' X) *
      sharedCenterEncoding I E = sharedExteriorBlocks I E X := by
  rw [shared_center_exterior_compression]
  congr 1
  funext s e f
  exact Matrix.blockDiagonal'_apply_eq X s e f

theorem shared_center_exterior_algebra_exact :
    Set.range (fun A : CMatrix (SharedExterior E) (SharedExterior E) =>
      (sharedCenterEncoding I E)ᴴ *
        ((1 : CMatrix (SharedInterior I) (SharedInterior I)) ⊗ₖ A) *
        sharedCenterEncoding I E) = Set.range (sharedExteriorBlocks I E) := by
  ext M
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨sharedExteriorRestriction E A,(shared_center_exterior_compression I E A).symm⟩
  · rintro ⟨X,rfl⟩
    exact ⟨Matrix.blockDiagonal' X,shared_center_exterior_exposure I E X⟩

theorem shared_exterior_blocks_injective [∀ s, Nonempty (I s)] :
    Function.Injective (sharedExteriorBlocks I E) := by
  intro X Y h
  funext s e f
  let i : I s := Classical.choice inferInstance
  have he := congrArg (fun M : CMatrix (SharedLogical I E) (SharedLogical I E) =>
    M ⟨s,(i,e)⟩ ⟨s,(i,f)⟩) h
  simpa [sharedExteriorBlocks, Matrix.kronecker_apply] using he

theorem shared_exterior_blocks_mul (X Y : ∀ s, CMatrix (E s) (E s)) :
    sharedExteriorBlocks I E (fun s => X s * Y s) =
      sharedExteriorBlocks I E X * sharedExteriorBlocks I E Y := by
  unfold sharedExteriorBlocks
  rw [← Matrix.blockDiagonal'_mul]
  congr 1
  funext s
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem shared_exterior_blocks_commute_iff [∀ s, Nonempty (I s)]
    (X Y : ∀ s, CMatrix (E s) (E s)) :
    Commute (sharedExteriorBlocks I E X) (sharedExteriorBlocks I E Y) ↔
      ∀ s, Commute (X s) (Y s) := by
  change sharedExteriorBlocks I E X * sharedExteriorBlocks I E Y =
    sharedExteriorBlocks I E Y * sharedExteriorBlocks I E X ↔ _
  rw [← shared_exterior_blocks_mul, ← shared_exterior_blocks_mul,
    (shared_exterior_blocks_injective I E).eq_iff]
  exact funext_iff

/-- The center of the actual logical exterior block algebra consists exactly
of one scalar per sector, even when the exterior blocks are noncommutative. -/
theorem shared_exterior_center_iff_scalar [∀ s, Nonempty (I s)]
    (X : ∀ s, CMatrix (E s) (E s)) :
    (∀ Y, Commute (sharedExteriorBlocks I E X) (sharedExteriorBlocks I E Y)) ↔
      ∃ f : S → ℂ, X = fun s => Matrix.scalar (E s) (f s) := by
  classical
  constructor
  · intro h
    have hs (s : S) : X s ∈ Set.range (Matrix.scalar (E s)) := by
      apply Matrix.mem_range_scalar_of_commute_single
      intro e f _
      have hc := (shared_exterior_blocks_commute_iff I E X
        (Function.update 0 s (Matrix.single e f 1))).mp
          (h (Function.update 0 s (Matrix.single e f 1))) s
      simpa using hc.symm
    choose f hf using hs
    exact ⟨f, funext (fun s => (hf s).symm)⟩
  · rintro ⟨f,rfl⟩ Y
    apply (shared_exterior_blocks_commute_iff I E _ Y).mpr
    intro s
    exact Matrix.scalar_commute (f s) (fun _ => Commute.all _ _) (Y s)

/-- The declared logarithm of interior dimension is an actual central
operator. Exterior logical dimension does not enter this coefficient. -/
def sharedLogDimension : CMatrix (SharedLogical I E) (SharedLogical I E) :=
  sharedExteriorBlocks I E
    (fun s => Matrix.scalar (E s) (Real.log (Fintype.card (I s)) : ℂ))

theorem shared_log_dimension_central [∀ s, Nonempty (I s)] :
    ∀ Y, Commute (sharedLogDimension I E) (sharedExteriorBlocks I E Y) := by
  apply (shared_exterior_center_iff_scalar I E _).mpr
  exact ⟨fun s => (Real.log (Fintype.card (I s)) : ℂ), rfl⟩

/-- A basis catalog entry is prepared through the same general shared-center
isometry, rather than through a code with trivial logical exterior blocks. -/
def sharedCenterCatalog (x : SharedLogical I E) :
    Density (SharedInterior I × SharedExterior E) :=
  (basisState x).encode (sharedCenterEncoding I E) (shared_center_encoding_isometry I E)

theorem shared_center_catalog_basis (x : SharedLogical I E) :
    sharedCenterCatalog I E x = basisState (sharedCenterPlacement I E x) := by
  apply density_ext
  ext a b
  simp [sharedCenterCatalog, Density.encode, sharedCenterEncoding, basisState, Density.pure,
    Matrix.vecMulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_ite]
  have ht (z : SharedLogical I E) :
      (if b=sharedCenterPlacement I E z then
        if z=x then if a=sharedCenterPlacement I E x then (1 : ℂ) else 0 else 0 else 0) =
      if z=x then
        (if b=sharedCenterPlacement I E x then if a=sharedCenterPlacement I E x then 1 else 0 else 0)
      else 0 := by
    by_cases hz : z=x <;> simp [hz]
  simp_rw [ht]
  simp

def sharedFixedExteriorCatalog (e₀ : ∀ s, E s) (x : SharedInterior I) :
    Density (SharedInterior I × SharedExterior E) :=
  sharedCenterCatalog I E ⟨x.1,(x.2,e₀ x.1)⟩

theorem shared_fixed_exterior_catalog_return (e₀ : ∀ s, E s) (x : SharedInterior I) :
    ((sharedFixedExteriorCatalog I E e₀ x).reindex
      (Equiv.prodComm (SharedInterior I) (SharedExterior E))).marginalRight =
        basisState (⟨x.1,e₀ x.1⟩ : SharedExterior E) := by
  unfold sharedFixedExteriorCatalog
  rw [shared_center_catalog_basis, basisState_reindex, ← basisState_tensor, density_tensor_marginal]
  rfl

end SixBirdsBH.Horizon
