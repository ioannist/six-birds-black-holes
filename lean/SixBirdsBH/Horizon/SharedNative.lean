import SixBirdsBH.Horizon.SharedCenter
import SixBirdsBH.Horizon.NativeArea

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Architecture

local instance sharedNativeSigmaNonempty {A : Type*} [Nonempty A] {F : A → Type*}
    [∀ a, Nonempty (F a)] : Nonempty ((a : A) × F a) := by
  let a : A := Classical.choice inferInstance
  exact ⟨⟨a,Classical.choice inferInstance⟩⟩

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (I E : S → Type*) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]

/-- Both finite physical factors are encoded into their actual one-hot qubit
registers; the full logical exterior is retained. -/
def sharedNativeProductEncoding :
    CMatrix (Basis (SharedInterior I) × Basis (SharedExterior E))
      (SharedInterior I × SharedExterior E) :=
  (oneHotEncoding (S:=SharedInterior I)) ⊗ₖ (oneHotEncoding (S:=SharedExterior E))

theorem shared_native_product_isometry : IsEncoding (sharedNativeProductEncoding I E) :=
  local_product_isometry _ _ one_hot_encoding_isometry one_hot_encoding_isometry

/-- A physical realization of the entire arbitrary-exterior shared-center
code, including states outside the fixed-exterior catalog. -/
def sharedNativeEncoding :
    CMatrix (Basis (SharedInterior I) × Basis (SharedExterior E)) (SharedLogical I E) :=
  sharedNativeProductEncoding I E * sharedCenterEncoding I E

theorem shared_native_encoding_isometry : IsEncoding (sharedNativeEncoding I E) := by
  change (sharedNativeProductEncoding I E * sharedCenterEncoding I E)ᴴ *
    (sharedNativeProductEncoding I E * sharedCenterEncoding I E) = 1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (sharedCenterEncoding I E)ᴴ *
      ((sharedNativeProductEncoding I E)ᴴ * sharedNativeProductEncoding I E) *
        sharedCenterEncoding I E := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [shared_native_product_isometry, Matrix.mul_one, shared_center_encoding_isometry]

theorem shared_native_product_exterior_pullback
    (A : CMatrix (Basis (SharedExterior E)) (Basis (SharedExterior E))) :
    (sharedNativeProductEncoding I E)ᴴ *
      ((1 : CMatrix (Basis (SharedInterior I)) (Basis (SharedInterior I))) ⊗ₖ A) *
        sharedNativeProductEncoding I E =
      (1 : CMatrix (SharedInterior I) (SharedInterior I)) ⊗ₖ
        ((oneHotEncoding (S:=SharedExterior E))ᴴ * A * oneHotEncoding) := by
  unfold sharedNativeProductEncoding
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, one_hot_encoding_isometry]

theorem shared_native_exterior_compression
    (A : CMatrix (Basis (SharedExterior E)) (Basis (SharedExterior E))) :
    (sharedNativeEncoding I E)ᴴ *
      ((1 : CMatrix (Basis (SharedInterior I)) (Basis (SharedInterior I))) ⊗ₖ A) *
        sharedNativeEncoding I E =
      sharedExteriorBlocks I E (sharedExteriorRestriction E
        ((oneHotEncoding (S:=SharedExterior E))ᴴ * A * oneHotEncoding)) := by
  unfold sharedNativeEncoding
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (sharedCenterEncoding I E)ᴴ *
      ((sharedNativeProductEncoding I E)ᴴ *
        ((1 : CMatrix (Basis (SharedInterior I)) (Basis (SharedInterior I))) ⊗ₖ A) *
          sharedNativeProductEncoding I E) * sharedCenterEncoding I E := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [shared_native_product_exterior_pullback, shared_center_exterior_compression]

theorem shared_native_exterior_exposure (X : ∀ s, CMatrix (E s) (E s)) :
    ∃ A : CMatrix (Basis (SharedExterior E)) (Basis (SharedExterior E)),
      (sharedNativeEncoding I E)ᴴ *
        ((1 : CMatrix (Basis (SharedInterior I)) (Basis (SharedInterior I))) ⊗ₖ A) *
          sharedNativeEncoding I E = sharedExteriorBlocks I E X := by
  let J := oneHotEncoding (S:=SharedExterior E)
  refine ⟨J * Matrix.blockDiagonal' X * Jᴴ, ?_⟩
  rw [shared_native_exterior_compression]
  have hp : Jᴴ * (J * Matrix.blockDiagonal' X * Jᴴ) * J = Matrix.blockDiagonal' X := by
    calc
      _ = (Jᴴ * J) * Matrix.blockDiagonal' X * (Jᴴ * J) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show Jᴴ * J = 1 from one_hot_encoding_isometry]; simp
  rw [hp]
  congr 1
  funext s e f
  exact Matrix.blockDiagonal'_apply_eq X s e f

/-- This representative has the same logarithmic interior dimension on
every exterior basis state of a sector. It differs off the fixed catalog
from the graph code's zero-on-unreached-fibers observable. -/
def sharedNativeLogDimension : CMatrix (Basis (SharedExterior E)) (Basis (SharedExterior E)) :=
  (oneHotEncoding (S:=SharedExterior E)) *
    Matrix.blockDiagonal' (fun s => Matrix.scalar (E s) (Real.log (Fintype.card (I s)) : ℂ)) *
      (oneHotEncoding (S:=SharedExterior E))ᴴ

theorem shared_native_log_dimension_pullback :
    (oneHotEncoding (S:=SharedExterior E))ᴴ * sharedNativeLogDimension I E * oneHotEncoding =
      Matrix.blockDiagonal' (fun s => Matrix.scalar (E s) (Real.log (Fintype.card (I s)) : ℂ)) := by
  unfold sharedNativeLogDimension
  calc
    _ = ((oneHotEncoding (S:=SharedExterior E))ᴴ * oneHotEncoding) *
      Matrix.blockDiagonal' (fun s => Matrix.scalar (E s) (Real.log (Fintype.card (I s)) : ℂ)) *
        ((oneHotEncoding (S:=SharedExterior E))ᴴ * oneHotEncoding) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [one_hot_encoding_isometry]; simp

theorem shared_native_log_dimension_compression :
    (sharedNativeEncoding I E)ᴴ *
      ((1 : CMatrix (Basis (SharedInterior I)) (Basis (SharedInterior I))) ⊗ₖ
        sharedNativeLogDimension I E) * sharedNativeEncoding I E = sharedLogDimension I E := by
  rw [shared_native_exterior_compression, shared_native_log_dimension_pullback]
  unfold sharedLogDimension
  congr 1
  funext s e f
  exact Matrix.blockDiagonal'_apply_eq _ s e f

theorem shared_native_log_dimension_central [∀ s, Nonempty (I s)] :
    ∀ Y, Commute
      ((sharedNativeEncoding I E)ᴴ *
        ((1 : CMatrix (Basis (SharedInterior I)) (Basis (SharedInterior I))) ⊗ₖ
          sharedNativeLogDimension I E) * sharedNativeEncoding I E)
      (sharedExteriorBlocks I E Y) := by
  rw [shared_native_log_dimension_compression]
  exact shared_log_dimension_central I E

def sharedNativeSector (e₀ : ∀ s, E s) (x : SharedInterior I) : SharedExterior E :=
  ⟨x.1,e₀ x.1⟩

theorem shared_native_sector_eq_iff (e₀ : ∀ s, E s) (x y : SharedInterior I) :
    sharedNativeSector I E e₀ x = sharedNativeSector I E e₀ y ↔ x.1=y.1 := by
  constructor
  · exact congrArg Sigma.fst
  · intro h
    rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    change s=t at h
    subst t
    rfl

theorem shared_native_product_basis (x : SharedInterior I × SharedExterior E) :
    (basisState x).encode (sharedNativeProductEncoding I E) (shared_native_product_isometry I E) =
      basisState (oneHotBasis x.1, oneHotBasis x.2) := by
  apply density_ext
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [rectangular_basis_encoded_matrix]
  by_cases ha : a=oneHotBasis x.1 <;> by_cases hb : b=oneHotBasis x.2 <;>
    by_cases hc : c=oneHotBasis x.1 <;> by_cases hd : d=oneHotBasis x.2 <;>
    simp [sharedNativeProductEncoding, oneHotEncoding, Matrix.kronecker_apply,
      basisState, Density.pure, Matrix.vecMulVec, ha, hb, hc, hd]

variable [Nonempty S] [∀ s, Nonempty (E s)]

/-- The actual sector-first current radiation distinguishes exactly the
center sector on the catalog with fixed exterior data. -/
theorem shared_native_current_iff (e₀ : ∀ s, E s) (x y : SharedInterior I) :
    sectorCurrentRadiation (sharedNativeSector I E e₀) x =
      sectorCurrentRadiation (sharedNativeSector I E e₀) y ↔ x.1=y.1 := by
  rw [sector_native_current_iff, shared_native_sector_eq_iff]

theorem shared_native_future_iff (cap : ℕ) (e₀ : ∀ s, E s) (x y : SharedInterior I) :
    TerminalLawEq cap (sectorSchedule (sharedNativeSector I E e₀))
      (sectorInitial (S:=SharedExterior E) x) (sectorInitial (S:=SharedExterior E) y) ↔ x=y :=
  sector_native_future_iff cap _ x y

/-- The entire original-cut physical density, including the remaining hole,
is the tensor-one-hot encoding of the general code's catalog density. -/
theorem shared_native_catalog_physical_return (e₀ : ∀ s, E s) (x : SharedInterior I) :
    (retainedPhysical sectorEmissionOrder (sectorSchedule (sharedNativeSector I E e₀))
      (sectorInitial (S:=SharedExterior E) x) (Fintype.card (SharedExterior E))).reindex
        (sumBasisEquiv (SharedInterior I) (SharedExterior E)) =
      (sharedFixedExteriorCatalog I E e₀ x).encode
        (sharedNativeProductEncoding I E) (shared_native_product_isometry I E) := by
  rw [sector_physical_return, basisState_reindex, sharedFixedExteriorCatalog,
    shared_center_catalog_basis, shared_native_product_basis]
  congr 1

theorem shared_native_catalog_current_return (e₀ : ∀ s, E s) (x : SharedInterior I) :
    sectorCurrentRadiation (sharedNativeSector I E e₀) x =
      (((sharedFixedExteriorCatalog I E e₀ x).reindex
        (Equiv.prodComm (SharedInterior I) (SharedExterior E))).marginalRight).encode
          oneHotEncoding one_hot_encoding_isometry := by
  rw [shared_fixed_exterior_catalog_return, one_hot_encoded_basis,
    sector_current_radiation_return]
  rfl

theorem shared_native_log_dimension_catalog_expectation (e₀ : ∀ s, E s) (x : SharedInterior I) :
    Matrix.trace (sharedNativeLogDimension I E *
      (sectorCurrentRadiation (sharedNativeSector I E e₀) x).matrix) =
        (Real.log (Fintype.card (I x.1)) : ℂ) := by
  rw [sector_current_radiation_return, ← one_hot_encoded_basis]
  change Matrix.trace (sharedNativeLogDimension I E *
    (oneHotEncoding * (basisState (sharedNativeSector I E e₀ x)).matrix * oneHotEncodingᴴ)) = _
  rw [trace_encoded_pairing, shared_native_log_dimension_pullback]
  simp [sharedNativeSector, basisState, Density.pure, Matrix.vecMulVec, Matrix.trace,
    Matrix.mul_apply, Matrix.scalar_apply, ite_mul, mul_ite]

def sharedNativeFiberEquiv (e₀ : ∀ s, E s) (s : S) :
    {x : SharedInterior I // sharedNativeSector I E e₀ x = ⟨s,e₀ s⟩} ≃ I s where
  toFun h := by
    rcases h with ⟨⟨t,i⟩,he⟩
    have ht : t=s := congrArg Sigma.fst he
    subst t
    exact i
  invFun i := ⟨⟨s,i⟩,rfl⟩
  left_inv h := by
    rcases h with ⟨⟨t,i⟩,he⟩
    have ht : t=s := congrArg Sigma.fst he
    subst t
    rfl
  right_inv _ := rfl

variable [∀ s, Nonempty (I s)]

theorem shared_native_fiber_card (e₀ : ∀ s, E s) (x : SharedInterior I) :
    fiberCard (sharedNativeSector I E e₀) (sharedNativeSector I E e₀ x) =
      Fintype.card (I x.1) := by
  rw [← sector_fiber_dimension]
  exact Fintype.card_congr (sharedNativeFiberEquiv I E e₀ x.1)

/-- The expectation uses the true central operator of the arbitrary-exterior
code and the average of the original native current densities. -/
theorem shared_native_uniform_dimension_expectation (e₀ : ∀ s, E s) :
    Matrix.trace (sharedNativeLogDimension I E *
      (nativeUniformCurrent (sharedNativeSector I E e₀)).matrix) =
        (fiberVolume (sharedNativeSector I E e₀) : ℂ) := by
  change Matrix.trace (sharedNativeLogDimension I E *
    ((Fintype.card (SharedInterior I) : ℝ)⁻¹ •
      ∑ x,(sectorCurrentRadiation (sharedNativeSector I E e₀) x).matrix)) = _
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp only [Finset.mul_sum, Matrix.trace_sum]
  simp_rw [shared_native_log_dimension_catalog_expectation]
  simp [Complex.real_smul, fiberVolume, Complex.ofReal_mul, Complex.ofReal_sum,
    shared_native_fiber_card]

/-- Only the fixed-catalog averaged expectations agree. No equality of the
two observables on the general shared-center code is asserted. -/
theorem shared_native_catalog_area_expectations_agree (e₀ : ∀ s, E s) :
    Matrix.trace (sharedNativeLogDimension I E *
      (nativeUniformCurrent (sharedNativeSector I E e₀)).matrix) =
    Matrix.trace (nativeLogFiberArea (sharedNativeSector I E e₀) *
      (nativeUniformCurrent (sharedNativeSector I E e₀)).matrix) := by
  rw [shared_native_uniform_dimension_expectation, native_uniform_area_expectation]

end SixBirdsBH.Horizon
