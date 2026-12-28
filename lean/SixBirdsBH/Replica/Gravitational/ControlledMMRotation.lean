import SixBirdsBH.Replica.Gravitational.PacketOccupiedFrame
import SixBirdsBH.Replica.Gravitational.LaunchWord
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

open NormedSpace

theorem scalar_exp (c : ℂ) :
    exp (c • (1 : CMatrix I I)) = Complex.exp c • (1 : CMatrix I I) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal,Matrix.smul_one_eq_diagonal,
    Pi.exp_def,Complex.exp_eq_exp_ℂ]

theorem eigen {G : CMatrix L L} {V : CMatrix L I} {z : ℂ} (h : G*V = z • V)
    (a : ℂ) : exp (a • G)*V = Complex.exp (a*z) • V := by
  have he : G*V = V*(z • (1 : CMatrix I I)) := by rw [Matrix.mul_smul,Matrix.mul_one,h]
  rw [PacketCircuit.Realized.exp_intertwines _ _ _ he,smul_smul,scalar_exp,
    Matrix.mul_smul,Matrix.mul_one]

/-- A quarter turn on the actual two occupied columns leaves
no residual phase on their common retained reference. -/
theorem turn {G : CMatrix L L} {X Y : CMatrix L I} (hx : G*X = Y)
    (hy : G*Y = -X) :
    exp (((Real.pi:ℂ)/2) • G)*X = Y := by
  have h₁ : G * (X - Complex.I • Y) = Complex.I • (X - Complex.I • Y) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,hx,hy,smul_neg,smul_sub,smul_smul,
      Complex.I_mul_I,neg_one_smul]
    abel
  have h₂ : G * (X + Complex.I • Y) = (-Complex.I) • (X + Complex.I • Y) := by
    rw [Matrix.mul_add,Matrix.mul_smul,hx,hy,smul_neg,neg_smul,smul_add,smul_smul,
      Complex.I_mul_I,neg_one_smul]
    abel
  have hp := eigen h₁ ((Real.pi:ℂ)/2)
  have hm := eigen h₂ ((Real.pi:ℂ)/2)
  rw [Matrix.mul_sub,Matrix.mul_smul,Complex.exp_pi_div_two_mul_I,smul_sub,smul_smul,
    Complex.I_mul_I,neg_one_smul] at hp
  rw [Matrix.mul_add,Matrix.mul_smul,mul_neg,Complex.exp_neg,Complex.exp_pi_div_two_mul_I,
    Complex.inv_I,neg_smul,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul] at hm
  ext i j
  have h := congrArg (fun A => A i j) (congrArg₂ (· + ·) hp hm)
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply] at h
  linear_combination h / 2

#print axioms scalar_exp
#print axioms eigen
#print axioms turn
end SixBirdsBH.Replica.Gravitational.ControlledMM
