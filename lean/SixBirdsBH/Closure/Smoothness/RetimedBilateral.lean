import SixBirdsBH.Closure.Smoothness.RetimedReachedTrace
import SixBirdsBH.Closure.Smoothness.RetimedSourcePieces
import SixBirdsBH.Closure.Smoothness.RetimedHistoryStress

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

open SixBirdsBH.Singularity.MatchedSource
open Scale
attribute [local instance] Sheet.finite Sheet.dec
variable {K P : Type} [Fintype K]

/-- Actual differential and point-splitting rows for one species.
Names can stand for distinct derivatives, either order, the
identity, or a full propagated linear test. No symmetry quotient. -/
structure PairProbe (D K : Type) where
  left : K → D
  right : K → D
  weight : K → K → Fin 4 → Fin 4 → ℂ

namespace PairProbe
variable (p : PairProbe D K)

def response (m : Moments D) (a b : K) : Form := fun i j =>
  (p.weight a b i j * m.two (p.left a) (p.right b)).re

def kernel (m : Moments D) : (K → ℝ) →ₗ[ℝ] (K → ℝ) →ₗ[ℝ] Form :=
  LinearMap.mk₂ ℝ
    (fun x y => ∑ a, ∑ b, (x a * y b) • p.response m a b)
    (by intro x z y; simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
    (by intro t x y; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc,
        Finset.smul_sum, smul_smul])
    (by intro x y z; simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
    (by intro t x y; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (x _),
        Finset.smul_sum, smul_smul])

/-- Contract the joint matrices on the reached physical state.
The actual operator is formed before evaluating its expectation. -/
def operator (n : Sheet D) (x y : K → ℝ) (i j : Fin 4) : Square n.basis :=
  ∑ a, ∑ b, (((x a * y b:ℝ):ℂ) * p.weight a b i j) •
    (n.fields (p.left a) * n.fields (p.right b))

def point (n : Sheet D) (x y : K → ℝ) : Form := fun i j =>
  (eval n.state (p.operator n x y i j)).re

theorem ordered (n : Sheet D) (x y : K → ℝ) :
    p.point n x y = p.kernel n.read x y := by
  ext i j
  change _ = (∑ a, ∑ b, (x a * y b) • p.response n.read a b) i j
  simp only [point,operator,map_sum,map_smul,smul_eq_mul, Complex.re_sum,
    Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc,Complex.re_ofReal_mul]
  rfl
end PairProbe
end Live
end Source

#print axioms Source.Live.PairProbe.response
#print axioms Source.Live.PairProbe.kernel
#print axioms Source.Live.PairProbe.operator
#print axioms Source.Live.PairProbe.point
#print axioms Source.Live.PairProbe.ordered
end SixBirdsBH.Closure.Smoothness.NarrowStation
