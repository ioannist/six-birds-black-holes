import SixBirdsBH.Recovery.InitialAccess
import SixBirdsBH.Evaporation.FiniteBell

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {H S : Type*} [Fintype H] [DecidableEq H] [Fintype S] [DecidableEq S]

/-- A finite shared-center code with one exterior logical dimension per
sector. The logical interior multiplicity is the actual cardinal of q's fiber. -/
def sectorEncoding (q : H → S) : CMatrix (H × S) H :=
  fun p h => if p=(h,q h) then 1 else 0

theorem sector_encoding_isometry (q : H → S) : IsEncoding (sectorEncoding q) := by
  ext h j
  simp [sectorEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Prod.mk.injEq,ite_mul,mul_ite,Matrix.one_apply]
  by_cases he : h=j
  · subst j; simp
  · simp [he,Ne.symm he]

def sectorCatalog (q : H → S) (h : H) : Density (H × S) :=
  (basisState h).encode (sectorEncoding q) (sector_encoding_isometry q)

theorem sector_catalog_basis (q : H → S) (h : H) :
    sectorCatalog q h=basisState (h,q h) := by
  apply density_ext
  ext a b
  simp [sectorCatalog,Density.encode,sectorEncoding,basisState,Density.pure,Matrix.vecMulVec,
    Matrix.mul_apply,Matrix.conjTranspose_apply,ite_mul,mul_ite]
  have ht (x : H) :
      (if b=(x,q x) then if x=h then if a=(h,q h) then (1 : ℂ) else 0 else 0 else 0)=
        if x=h then (if b=(h,q h) then if a=(h,q h) then 1 else 0 else 0) else 0 := by
    by_cases hx : x=h <;> simp [hx]
  simp_rw [ht]
  simp

def sectorExterior (q : H → S) (h : H) : Density S :=
  ((sectorCatalog q h).reindex (Equiv.prodComm H S)).marginalRight

theorem sector_exterior_basis (q : H → S) (h : H) :
    sectorExterior q h=basisState (q h) := by
  unfold sectorExterior
  rw [sector_catalog_basis,basisState_reindex,← basisState_tensor,density_tensor_marginal]
  rfl

theorem sector_current_iff (q : H → S) (h j : H) :
    sectorExterior q h=sectorExterior q j ↔ q h=q j := by
  rw [sector_exterior_basis,sector_exterior_basis]
  exact ⟨fun he => basisState_injective he,fun he => congrArg basisState he⟩

theorem sector_catalog_injective (q : H → S) : Function.Injective (sectorCatalog q) := by
  intro h j he
  rw [sector_catalog_basis,sector_catalog_basis] at he
  exact congrArg Prod.fst (basisState_injective he)

def sectorDiagonal (q : H → S) (f : S → ℂ) : CMatrix H H :=
  Matrix.diagonal (fun h => f (q h))

/-- Compress the entire actual exterior matrix algebra, not only its basis
projectors. The repeated block values are derived from the code isometry. -/
theorem sector_exterior_compression (q : H → S) (A : CMatrix S S) :
    (sectorEncoding q)ᴴ*((1 : CMatrix H H) ⊗ₖ A)*sectorEncoding q=
      sectorDiagonal q (fun s => A s s) := by
  ext h j
  simp [sectorEncoding,sectorDiagonal,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,Matrix.diagonal_apply,
    Prod.mk.injEq,ite_mul,mul_ite]
  by_cases he : h=j
  · subst j; simp
  · simp [he,Ne.symm he]

/-- Every declared center element is a compression of an actual exterior
operator, so the preceding inclusion is exact. -/
theorem sector_center_exposed (q : H → S) (f : S → ℂ) :
    (sectorEncoding q)ᴴ*((1 : CMatrix H H) ⊗ₖ Matrix.diagonal f)*sectorEncoding q=
      sectorDiagonal q f := by
  rw [sector_exterior_compression]
  simp [sectorDiagonal]

theorem sector_exterior_algebra_exact (q : H → S) :
    Set.range (fun A : CMatrix S S =>
      (sectorEncoding q)ᴴ*((1 : CMatrix H H) ⊗ₖ A)*sectorEncoding q)=
      Set.range (sectorDiagonal q) := by
  apply Set.ext
  intro M
  constructor
  · rintro ⟨A,rfl⟩
    exact ⟨fun s => A s s,(sector_exterior_compression q A).symm⟩
  · rintro ⟨f,rfl⟩
    exact ⟨Matrix.diagonal f,sector_center_exposed q f⟩

/-- Current equality is also exactly equality of all actual exterior
expectations; no catalog label is a second observation input. -/
theorem sector_current_expectations_iff (q : H → S) (h j : H) :
    (∀ A : CMatrix S S,
      Matrix.trace (((1 : CMatrix H H) ⊗ₖ A)*(sectorCatalog q h).matrix)=
        Matrix.trace (((1 : CMatrix H H) ⊗ₖ A)*(sectorCatalog q j).matrix)) ↔ q h=q j := by
  have hv (a : H) (A : CMatrix S S) :
      Matrix.trace (((1 : CMatrix H H) ⊗ₖ A)*(sectorCatalog q a).matrix)=A (q a) (q a) := by
    rw [sector_catalog_basis]
    simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.trace,Matrix.mul_apply,
      Matrix.kronecker_apply,Fintype.sum_prod_type]
  simp_rw [hv]
  constructor
  · intro he
    by_contra hn
    have hh := he ((basisState (q h)).matrix)
    simp [basisState,Density.pure,Matrix.vecMulVec,hn,Ne.symm hn] at hh
  · intro he A
    rw [he]

/-- The logical code basis is the declared direct sum of the actual sector
fibers, giving the interior multiplicities without an installed dimension. -/
def sectorDecomposition (q : H → S) : H ≃ (s : S) × {h : H // q h=s} where
  toFun h := ⟨q h,⟨h,rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨s,h,hh⟩
    subst s
    rfl

end SixBirdsBH.Horizon
