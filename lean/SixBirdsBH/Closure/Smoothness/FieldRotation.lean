import SixBirdsBH.Closure.Smoothness.Geometry
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Internal-rotation algebra for the actual two-species causal transfer.
Matrices here act on REAL FIELD COMPONENTS, not on a two-level quantum
state. The actual hyperbolic retarded/source and Weyl-algebra return is the
separate CausalFieldCapture construction. No trapped-memory, finite native
compiler, microscopic species availability or global Fock unitary is inferred.
-/
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker BigOperators

namespace SixBirdsBH.Closure.Smoothness.FieldRotation

def generator : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]
def rotation (theta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos theta,Real.sin theta;-Real.sin theta,Real.cos theta]

theorem generator_square : generator*generator= -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [generator,Matrix.mul_apply,Fin.sum_univ_succ]

theorem rotation_orthogonal (theta : ℝ) :
    (rotation theta).transpose*rotation theta=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    nlinarith [Real.sin_sq_add_cos_sq theta]

/-- The declared interaction's normalization earns its actual endpoint.
The SECOND species receives the first; the first receives minus the probe.
Both its field and momentum have the same transformation. -/
theorem endpoint : rotation (-Real.pi/2)= (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation,neg_div,Real.cos_neg,Real.sin_neg]

theorem endpoint_components (phi chi : ℝ) :
    rotation (-Real.pi/2) *ᵥ (![phi,chi] : Fin 2 → ℝ) = ![-chi,phi] := by
  rw [endpoint]
  ext i
  fin_cases i <;> simp [Matrix.mulVec,Fin.sum_univ_succ]

/-- Identical componentwise free coefficients commute with the physical
internal rotation. This holds for ANY coefficient matrix at each time;
neither stationarity nor equality of input states is a hypothesis. -/
theorem identical_free_commutes {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (theta : ℝ) :
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))*
      ((1 : Matrix I I ℝ) ⊗ₖ rotation theta) =
    ((1 : Matrix I I ℝ) ⊗ₖ rotation theta)*
      (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

/-- Actual derivative of the ansatz R(theta(t)); its generator is precisely
kappa J, with theta'=kappa. This is a calculated ODE, not a swap premise. -/
theorem rotation_hasDerivAt {theta : ℝ → ℝ} {kappa t : ℝ}
    (htheta : HasDerivAt theta kappa t) (i j : Fin 2) :
    HasDerivAt (fun s => rotation (theta s) i j)
      (kappa*(generator*rotation (theta t)) i j) t := by
  fin_cases i <;> fin_cases j
  · simpa [rotation,generator,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm] using htheta.cos
  · simpa [rotation,generator,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm] using htheta.sin
  · simpa [rotation,generator,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm] using htheta.sin.neg
  · simpa [rotation,generator,Matrix.mul_apply,Fin.sum_univ_succ,mul_comm] using htheta.cos

#print axioms generator
#print axioms rotation
#print axioms generator_square
#print axioms rotation_orthogonal
#print axioms endpoint
#print axioms endpoint_components
#print axioms identical_free_commutes
#print axioms rotation_hasDerivAt

end SixBirdsBH.Closure.Smoothness.FieldRotation
