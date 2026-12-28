import SixBirdsBH.Limits.OptimizedBudget.TupleSupport
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Pi

/-! Actual blank-correction differences, grouped by their coefficient kernel.
The quotient basis and its coordinate matrix depend ONLY on that kernel.
Its images are independent radicals, and encode each correction array in
the kernel class injectively. No rank, representation, or count is assumed.
All statements include an empty row or blank-wire carrier. -/
noncomputable section
open scoped BigOperators CharTwo
namespace SixBirdsBH.Limits.OptimizedBudget.TupleCorrectionKernels
attribute [local instance] Classical.propDecidable

abbrev Coeff (ell : ℕ) := Fin ell → ZMod 2
abbrev Corrections (Z : Type*) (ell : ℕ) := Fin ell → (Z → ZMod 2)
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {ell : ℕ}

def coefficientMap (eta theta : Corrections Z ell) : Coeff ell →ₗ[ZMod 2] (Z → ZMod 2) :=
  ∑ i, (LinearMap.proj i).smulRight (eta i + theta i)

theorem coefficientMap_apply (eta theta : Corrections Z ell) (a : Coeff ell) :
    coefficientMap eta theta a = ∑ i, a i • (eta i + theta i) := by
  simp only [coefficientMap,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

theorem coefficientMap_single (eta theta : Corrections Z ell) (i : Fin ell) :
    coefficientMap eta theta (Pi.single i 1) = eta i + theta i := by
  rw [coefficientMap_apply]
  simp only [Pi.single_apply]
  simp [Finset.sum_add_distrib,Finset.sum_ite_eq']

def kernel (eta theta : Corrections Z ell) : Submodule (ZMod 2) (Coeff ell) :=
  LinearMap.ker (coefficientMap eta theta)

private theorem correction_add_self (v : Z → ZMod 2) : v+v=0 := by
  funext z
  exact CharTwo.add_self_eq_zero (v z)

def quotientRank (K : Submodule (ZMod 2) (Coeff ell)) : ℕ :=
  Module.finrank (ZMod 2) (Coeff ell ⧸ K)

def quotientBasis (K : Submodule (ZMod 2) (Coeff ell)) :
    Module.Basis (Fin (quotientRank K)) (ZMod 2) (Coeff ell ⧸ K) :=
  Module.finBasis (ZMod 2) (Coeff ell ⧸ K)

def basisLift (K : Submodule (ZMod 2) (Coeff ell)) (a : Fin (quotientRank K)) : Coeff ell :=
  Classical.choose (K.mkQ_surjective (quotientBasis K a))

theorem basisLift_spec (K : Submodule (ZMod 2) (Coeff ell)) (a : Fin (quotientRank K)) :
    K.mkQ (basisLift K a) = quotientBasis K a :=
  Classical.choose_spec (K.mkQ_surjective (quotientBasis K a))

/-- This entire coefficient matrix is fixed before eta or theta is supplied. -/
def coefficients (K : Submodule (ZMod 2) (Coeff ell))
    (a : Fin (quotientRank K)) (i : Fin ell) : ZMod 2 :=
  (quotientBasis K).repr (K.mkQ (Pi.single i 1)) a

def radicals (K : Submodule (ZMod 2) (Coeff ell)) (eta theta : Corrections Z ell)
    (a : Fin (quotientRank K)) : Z → ZMod 2 :=
  coefficientMap eta theta (basisLift K a)

def quotientMap (K : Submodule (ZMod 2) (Coeff ell)) (eta theta : Corrections Z ell)
    (hker : kernel eta theta = K) : (Coeff ell ⧸ K) →ₗ[ZMod 2] (Z → ZMod 2) :=
  K.liftQ (coefficientMap eta theta) (by rw [←hker]; exact le_rfl)

theorem quotientMap_mkQ (K : Submodule (ZMod 2) (Coeff ell)) (eta theta : Corrections Z ell)
    (hker : kernel eta theta = K) (a : Coeff ell) :
    quotientMap K eta theta hker (K.mkQ a) = coefficientMap eta theta a := rfl

theorem quotientMap_injective (K : Submodule (ZMod 2) (Coeff ell))
    (eta theta : Corrections Z ell) (hker : kernel eta theta = K) :
    Function.Injective (quotientMap K eta theta hker) := by
  apply LinearMap.ker_eq_bot.mp
  exact K.ker_liftQ_eq_bot (coefficientMap eta theta) _ (by rw [←hker]; exact le_rfl)

theorem quotientMap_basis (K : Submodule (ZMod 2) (Coeff ell))
    (eta theta : Corrections Z ell) (hker : kernel eta theta = K) (a : Fin (quotientRank K)) :
    quotientMap K eta theta hker (quotientBasis K a) = radicals K eta theta a := by
  rw [←basisLift_spec K a,quotientMap_mkQ]
  rfl

/-- Independent quotient coordinates give independent ACTUAL blank radicals. -/
theorem radicals_linearIndependent (K : Submodule (ZMod 2) (Coeff ell))
    (eta theta : Corrections Z ell) (hker : kernel eta theta = K) :
    LinearIndependent (ZMod 2) (radicals K eta theta) := by
  have h := (quotientBasis K).linearIndependent.map' (quotientMap K eta theta hker)
    (LinearMap.ker_eq_bot.mpr (quotientMap_injective K eta theta hker))
  simpa only [Function.comp_def,quotientMap_basis] using h

/-- Exact row representation with a coefficient matrix depending only on K. -/
theorem difference_representation (K : Submodule (ZMod 2) (Coeff ell))
    (eta theta : Corrections Z ell) (hker : kernel eta theta = K) (i : Fin ell) :
    eta i + theta i = ∑ a, coefficients K a i • radicals K eta theta a := by
  have h := congrArg (quotientMap K eta theta hker)
    ((quotientBasis K).sum_repr (K.mkQ (Pi.single i 1)))
  simpa only [map_sum,map_smul,quotientMap_basis,quotientMap_mkQ,
    coefficientMap_single,coefficients] using h.symm

/-- The quotient dimension and kernel dimension exhaust the original rows. -/
theorem quotientRank_add_kernel_finrank (K : Submodule (ZMod 2) (Coeff ell)) :
    quotientRank K + Module.finrank (ZMod 2) K = ell := by
  have h := K.finrank_quotient_add_finrank
  simpa only [quotientRank,Coeff,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h

theorem kernel_eq_top_iff (eta theta : Corrections Z ell) :
    kernel eta theta = ⊤ ↔ theta = eta := by
  change LinearMap.ker (coefficientMap eta theta) = ⊤ ↔ theta = eta
  rw [LinearMap.ker_eq_top]
  constructor
  · intro h
    funext i
    have hd : eta i + theta i = 0 := by
      simpa only [coefficientMap_single,LinearMap.zero_apply] using
        congrArg (fun f : Coeff ell →ₗ[ZMod 2] (Z → ZMod 2) => f (Pi.single i 1)) h
    exact add_left_cancel (hd.trans (correction_add_self (eta i)).symm)
  · rintro rfl
    apply LinearMap.ext
    intro a
    simp only [coefficientMap_apply,correction_add_self,smul_zero,Finset.sum_const_zero,
      LinearMap.zero_apply]

abbrev KernelClass (eta : Corrections Z ell) (K : Submodule (ZMod 2) (Coeff ell)) :=
  {theta : Corrections Z ell // kernel eta theta = K}

def kernelCode (eta : Corrections Z ell) (K : Submodule (ZMod 2) (Coeff ell)) :
    KernelClass eta K → (Fin (quotientRank K) → (Z → ZMod 2)) :=
  fun theta => radicals K eta theta.val

theorem kernelCode_injective (eta : Corrections Z ell) (K : Submodule (ZMod 2) (Coeff ell)) :
    Function.Injective (kernelCode eta K) := by
  intro theta psi h
  apply Subtype.ext
  funext i
  apply add_left_cancel (a := eta i)
  rw [difference_representation K eta theta.val theta.property,
    difference_representation K eta psi.val psi.property]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun u : Z → ZMod 2 => coefficients K a i • u) (congrFun h a)

/-- No Gaussian coefficient count is needed: independent quotient images
encode every correction array in this exact kernel class. -/
theorem kernel_class_card_le (eta : Corrections Z ell) (K : Submodule (ZMod 2) (Coeff ell)) :
    Fintype.card (KernelClass eta K) ≤ (2 ^ Fintype.card Z) ^ quotientRank K := by
  have h := Fintype.card_le_of_injective (kernelCode eta K) (kernelCode_injective eta K)
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

/-- Every vector of K annihilates the difference, so corresponding linear
combinations of the two actual correction arrays agree. -/
theorem kernel_projection_equal (eta theta : Corrections Z ell)
    (K : Submodule (ZMod 2) (Coeff ell)) (hker : kernel eta theta = K)
    (a : Coeff ell) (ha : a ∈ K) :
    (∑ i, a i • eta i) = ∑ i, a i • theta i := by
  have hz : coefficientMap eta theta a = 0 := by
    change a ∈ kernel eta theta
    rwa [hker]
  rw [coefficientMap_apply] at hz
  simp_rw [smul_add] at hz
  rw [Finset.sum_add_distrib] at hz
  have he : (∑ i, a i • theta i) = ∑ i, a i • eta i := by
    simpa only [←add_assoc,correction_add_self,zero_add,add_zero] using
      congrArg (fun v : Z → ZMod 2 => (∑ i, a i • eta i) + v) hz
  exact he.symm

end SixBirdsBH.Limits.OptimizedBudget.TupleCorrectionKernels
