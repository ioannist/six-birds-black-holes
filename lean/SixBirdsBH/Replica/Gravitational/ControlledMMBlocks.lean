import SixBirdsBH.Replica.Gravitational.ControlledMMRotation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

structure Pair (X Y : CMatrix L I) : Prop where
  left : Xᴴ * X = 1
  right : Yᴴ * Y = 1
  sep : Xᴴ * Y = 0

def J (X Y : CMatrix L I) := Y*Xᴴ
def P (X Y : CMatrix L I) := X*Xᴴ + Y*Yᴴ
def K (X Y : CMatrix L I) (κ : ℝ) :=
  (Complex.I*κ) • (J X Y - (J X Y)ᴴ)

def drive (X Y : CMatrix L I) (H : CMatrix L L) (κ : ℝ) :=
  K X Y κ - H*P X Y - P X Y*H + P X Y*H*P X Y

namespace Pair
variable {X Y : CMatrix L I} (f : Pair X Y)
include f
omit [Fintype I] [DecidableEq L] in
theorem swap : Pair Y X :=
  ⟨f.right,f.left,by simpa using congrArg Matrix.conjTranspose f.sep⟩

theorem jump : (J X Y)ᴴ * J X Y = X * Xᴴ ∧ J X Y * (J X Y)ᴴ = Y * Yᴴ ∧
    (X * Xᴴ) * (Y * Yᴴ) = 0 := by
  simp only [J,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ Y,← Matrix.mul_assoc Xᴴ X,← Matrix.mul_assoc Xᴴ Y,
    f.left,f.right,f.sep,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,and_self]

theorem supported : P X Y * X = X ∧ P X Y * Y = Y := by
  simp only [P,Matrix.add_mul,Matrix.mul_assoc,f.left,f.right,f.sep,f.swap.sep,
    Matrix.mul_zero,Matrix.mul_one,zero_add,add_zero,and_self]

theorem generator (κ : ℝ) :
    K X Y κ * X = (Complex.I*κ) • Y ∧
    K X Y κ * Y = -(Complex.I*κ) • X := by
  simp only [K,J,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,
    Matrix.sub_mul,Matrix.mul_assoc,f.left,f.right,f.sep,f.swap.sep,
    Matrix.mul_zero,Matrix.mul_one,sub_zero,zero_sub,smul_neg,neg_smul,and_self]

omit f [DecidableEq I] [DecidableEq L] in theorem reduce {V : CMatrix L I} (H : CMatrix L L) (κ : ℝ)
    (h : P X Y * V = V) : (H + drive X Y H κ) * V = K X Y κ * V := by
  rw [drive]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,h]
  abel

theorem both (H : CMatrix L L) (κ : ℝ) :
    (H + drive X Y H κ) * X = (Complex.I*κ) • Y ∧
    (H + drive X Y H κ) * Y = -(Complex.I*κ) • X := by
  rw [reduce H κ f.supported.1,reduce H κ f.supported.2]
  exact f.generator κ
end Pair

#print axioms Pair
#print axioms J
#print axioms P
#print axioms K
#print axioms drive
#print axioms Pair.swap
#print axioms Pair.jump
#print axioms Pair.supported
#print axioms Pair.generator
#print axioms Pair.reduce
#print axioms Pair.both
end SixBirdsBH.Replica.Gravitational.ControlledMM
