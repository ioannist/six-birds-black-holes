import SixBirdsBH.Closure.Smoothness.RetimedOccupied

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open WholeRadiationChart
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]

theorem total (V : Frame I J) :
    joint V R*(joint V R)ᴴ = (1 : Square R) ⊗ₖ (V.V*V.Vᴴ) := by
  rw [joint,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem old (O : Square R) (F : Square J) :
    Commute ((1 : Square R) ⊗ₖ F) (O ⊗ₖ (1 : Square J)) := by
  unfold Commute SemiconjBy
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

/-- A local compressed entry with an arbitrary untouched bank.
Iterating puts a tested rail inside an arbitrary finite tensor. -/
theorem lift_test (V : Frame I J) (O : Square J) (k : ℂ)
    (h : V.Vᴴ * O * V.V = k • (1 : Square I)) :
    let P := joint V R*(joint V R)ᴴ
    P*((1 : Square R) ⊗ₖ O)*P = k • P := by
  rw [total]
  dsimp only
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,compressed V O k h,
    Matrix.kronecker_smul,Matrix.one_mul,Matrix.one_mul]

theorem two (P : Square I) (Q : Square J) (hp : P*P = P) (hq : Q*Q = Q) :
    let U := P ⊗ₖ Q
    U*U = U ∧ U*(P ⊗ₖ (1:Square J)) = U ∧ (P ⊗ₖ (1:Square J))*U = U ∧
      U*((1:Square I) ⊗ₖ Q) = U ∧ ((1:Square I) ⊗ₖ Q)*U = U := by
  dsimp only
  simp only [← Matrix.mul_kronecker_mul,hp,hq,Matrix.one_mul,Matrix.mul_one,and_self]
end Source

#print axioms Source.total
#print axioms Source.old
#print axioms Source.lift_test
#print axioms Source.two
end SixBirdsBH.Closure.Smoothness.NarrowStation
