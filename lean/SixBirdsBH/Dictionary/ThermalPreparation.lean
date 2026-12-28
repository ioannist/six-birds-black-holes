import SixBirdsBH.Dictionary.ThermalPackages
import SixBirdsBH.Recovery.QuantumChannel

/-! Total finite measure-and-prepare implementation of energy packaging on
the actual native eigenstate catalog. The fresh measurement record is traced.
It agrees with mean-matched Γ on this catalog only; mixtures are not asserted
to have that nonlinear return. The mixed outputs do not supply a perfect
single-shot readout of package identity. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Recovery

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def preparationOp (p : I → FiniteLaw O) (k : O × I) : CMatrix O I :=
  fun a b => if a=k.1 then if b=k.2 then (Real.sqrt ((p k.2).mass k.1) : ℂ) else 0 else 0

theorem preparation_sqrt_square (p : I → FiniteLaw O) (i : I) (a : O) :
    (Real.sqrt ((p i).mass a) : ℂ)*(Real.sqrt ((p i).mass a) : ℂ)=((p i).mass a : ℂ) := by
  norm_cast
  exact Real.mul_self_sqrt ((p i).nonneg a)

def preparationFamily (p : I → FiniteLaw O) : KrausFamily I O (O × I) where
  op := preparationOp p
  complete := by
    ext a b
    by_cases hab : a=b
    · subst b
      simp [preparationOp,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,ite_mul,mul_ite,preparation_sqrt_square]
      exact_mod_cast (p a).total
    · simp [preparationOp,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,ite_mul,mul_ite,hab,Ne.symm hab,Matrix.one_apply]

theorem preparation_basis_return (p : I → FiniteLaw O) (i : I) :
    (preparationFamily p).apply (basisState i)=lawDensity (p i) := by
  apply density_ext
  ext a b
  by_cases hab : a=b
  · subst b
    simp [KrausFamily.apply,krausMap,preparationFamily,preparationOp,basisState,Density.pure,
      Matrix.vecMulVec,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,preparation_sqrt_square,lawDensity]
  · simp [KrausFamily.apply,krausMap,preparationFamily,preparationOp,basisState,Density.pure,
      Matrix.vecMulVec,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,hab,Ne.symm hab,lawDensity,Matrix.diagonal_apply]

def numberPreparation (n : ℕ) : KrausFamily (Basis (Fin n)) (Basis (Fin n))
    (Basis (Fin n) × Basis (Fin n)) :=
  preparationFamily (fun b => canonicalNumberLaw n (numberCost n b))

theorem number_preparation_eigenstate_return {n : ℕ} (b : Basis (Fin n)) :
    (numberPreparation n).apply (basisState b)=thermalNumberPackage (basisState b) := by
  rw [numberPreparation,preparation_basis_return]
  unfold thermalNumberPackage canonicalNumberDensity
  rw [number_energy_basis]

/-- A single declared CPTP map for each width, no unknown-diary argument,
reproduces the actually computed Gibbs package at every original host state. -/
theorem native_number_preparation_return (x : H4Host) :
    (numberPreparation (actualCut x)).apply (nativeWindowState x)=
      thermalNumberPackage (nativeWindowState x) := by
  have ht : 1≤actualCut x := by unfold actualCut;omega
  unfold nativeWindowState
  rw [native_current_basis_return (actualCut x) (actualCutBound x) ht]
  exact number_preparation_eigenstate_return _

end SixBirdsBH.Dictionary.ThermalPackaging
