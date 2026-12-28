import SixBirdsBH.Closure.Smoothness.RetimedReachedInsertion
import SixBirdsBH.Evaporation.CatalogPreparation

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
namespace Mate

/-- Two legal joint observations on a fixed unit vector.
The columns have a strictly positive two-by-two real Gram
determinant 16/25 in both cases. -/
def first : Square (Fin 3) := !![0,1,0;1,0,0;0,0,0]
def second (s : ℝ) : Square (Fin 3) :=
  !![0,s,4/5;s,0,0;4/5,0,0]

def sample (s : ℝ) : Sheet Bool :=
  record (basisState (0 : Fin 3)).matrix (fun b => if b then second s else first)

def crossed : PairProbe Bool Unit :=
  ⟨fun _ => false,fun _ => true,fun _ _ _ _ => 1⟩

theorem on_row (s : ℝ) :
    (sample s).read.one false = 0 ∧ (sample s).read.one true = 0 ∧
    (sample s).read.two false false = 1 ∧
    (sample s).read.two true true = (s:ℂ)^2 + 16/25 ∧
    (sample s).read.two false true = (s:ℂ) := by
  change
    let V := (basisState (0 : Fin 3)).matrix
    eval V first = 0 ∧ eval V (second s) = 0 ∧ eval V (first*first) = 1 ∧
    eval V (second s * second s) = (s:ℂ)^2 + 16/25 ∧
    eval V (first * second s) = (s:ℂ)
  norm_num [eval,Matrix.trace, Matrix.diag_apply,basisState,Density.pure,
    Matrix.vecMulVec_apply, Matrix.mul_apply, first,second,Fin.sum_univ_succ]
  ring

theorem visible (s : ℝ) (i j : Fin 4) :
    crossed.point (sample s) 1 1 i j = s := by
  rw [PairProbe.ordered]
  change ((∑ a : Unit, ∑ b : Unit, ((1 : Unit → ℝ) a * (1 : Unit → ℝ) b) •
    crossed.response (sample s).read a b) : Form) i j = s
  simp [PairProbe.response,crossed,(on_row s).2.2.2.2]

theorem test (i j : Fin 4) :
    let a := sample (3/5)
    let b := sample (-(3/5))
    a.read.one = b.read.one ∧ (∀ t, a.read.two t t = b.read.two t t) ∧
    crossed.point a 1 1 i j ≠ crossed.point b 1 1 i j := by
  intro a b
  refine ⟨?_,?_,?_⟩
  · funext t
    cases t
    · exact (on_row _).1.trans (on_row _).1.symm
    · exact (on_row _).2.1.trans (on_row _).2.1.symm
  · intro t
    cases t
    · exact (on_row _).2.2.1.trans (on_row _).2.2.1.symm
    · dsimp [a,b]
      rw [(on_row _).2.2.2.1,(on_row (-(3/5))).2.2.2.1]
      push_cast
      ring
  · dsimp [a,b]
    rw [visible,visible]
    norm_num
end Mate
end Live
end Source

#print axioms Source.Live.Mate.first
#print axioms Source.Live.Mate.second
#print axioms Source.Live.Mate.sample
#print axioms Source.Live.Mate.on_row
#print axioms Source.Live.Mate.visible
#print axioms Source.Live.Mate.test
end SixBirdsBH.Closure.Smoothness.NarrowStation
