import SixBirdsBH.Closure.Smoothness.RetimedPhysicalCalibration
import SixBirdsBH.Closure.Smoothness.RetimedDatedCosts
import SixBirdsBH.Closure.Smoothness.GuardedStoppedRecord
import SixBirdsBH.Closure.Smoothness.GuardedOperandMeasured

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Spine

def block (X : Square (R × I)) (r s : R) : Square I :=
  X.submatrix (Prod.mk r) (Prod.mk s)

def lift (R : Type) (T : Square I → Square J) (X : Square (R × I)) :
    Square (R × J) := Matrix.of fun i j => T (block X i.1 j.1) i.2 j.2

def rest (X : Square (R × I)) := ∑ r : R, block X r r
def ref (X : Square (R × I)) : Square R :=
  Matrix.of fun r s => (block X r s).trace

/-- All four indices are retained. The local law is on arbitrary
matrices, including the off-diagonal blocks of any reference. -/
structure Map (I J : Type) [Fintype I] [Fintype J] where
  act : Square I → Square J
  sums : ∀ {A : Type} [Fintype A] (x : A → Square I), act (∑ i, x i) = ∑ i, act (x i)
  keeps : ∀ X, (act X).trace = X.trace
  cp : ∀ {R : Type} [Fintype R] [DecidableEq R] (X : Square (R × I)),
    X.PosSemidef → (lift R act X).PosSemidef

namespace Map
variable (u : Map I J)

theorem spectator (X : Square (R × I)) : ref (lift R u.act X) = ref X := by
  ext i j
  exact u.keeps (block X i j)

theorem forget (X : Square (R × I)) : rest (lift R u.act X) = u.act (rest X) :=
  (u.sums (fun i => block X i i)).symm

theorem normalized (X : Square (R × I)) : (lift R u.act X).trace = X.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ => u.keeps (block X r r)

def joint (X : Density (R × I)) : Density (R × J) where
  matrix := lift R u.act X.matrix
  positive := u.cp _ X.positive
  trace_one := (u.normalized _).trans X.trace_one

def stay (I : Type) [Fintype I] : Map I I where
  act := id
  sums _ := rfl
  keeps _ := rfl
  cp _ h := h

def through (v : Map J Z) : Map I Z where
  act := v.act ∘ u.act
  sums x := by simp only [Function.comp_apply,u.sums,v.sums]
  keeps X := (v.keeps _).trans (u.keeps X)
  cp _ h := v.cp _ (u.cp _ h)

theorem continuation (v : Map J Z) (X : Density (R × I)) :
    (u.through v).joint X = v.joint (u.joint X) := by
  apply density_ext
  rfl

end Map
end Spine

#print axioms Spine.Map.spectator
#print axioms Spine.Map.forget
#print axioms Spine.Map.normalized
#print axioms Spine.Map.joint
#print axioms Spine.Map.through
#print axioms Spine.Map.continuation
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
