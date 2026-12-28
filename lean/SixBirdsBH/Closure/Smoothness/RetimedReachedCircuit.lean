import SixBirdsBH.Closure.Smoothness.RetimedPhysicalSteps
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

variable [Fintype D]

abbrev Rows (D : Type) := List (Moments D → Moments D)
def applyRows (z : Moments D) (rows : Rows D) := rows.foldl (fun x f => f x) z

/-- Drop an identity only after the actual operation has acted on
    the reached *state*. Its private data still enter all later moves. -/
def MoveOn.coefficients {x y : Sheet D} {u : Moments D → Moments D}
    (m : MoveOn D I x y u) : Rows D := by
  cases m with
  | linear _ _ L => exact [transport L]
  | label => exact []
  | unitary => exact []
  | retired => exact []
  | writer _ _ _ _ s _ _ _ _ => exact [s.advance]

theorem MoveOn.changed {x y : Sheet D} {u : Moments D → Moments D}
    (m : MoveOn D I x y u) : y.read = applyRows x.read m.coefficients := by
  rw [m.read]
  cases m <;> rfl

inductive Circuit (D I : Type) [Fintype D] [Fintype I] : Sheet D → Type 1 where
  | halt (x : Sheet D) : Circuit D I x
  | act {x y : Sheet D} {u : Moments D → Moments D}
      (m : MoveOn D I x y u) (rest : Circuit D I y) : Circuit D I x

namespace Circuit
variable {x : Sheet D}
def last : {x : Sheet D} → Circuit D I x → Sheet D
  | _, .halt a => a
  | _, .act _ l => last l

def coefficients : {x : Sheet D} → Circuit D I x → Rows D
  | _, .halt _ => []
  | _, .act m l => m.coefficients ++ coefficients l

theorem computed (v : Circuit D I x) :
    v.last.read = applyRows x.read v.coefficients := by
  induction v with
  | halt => rfl
  | act m l ih =>
    rw [last,ih,m.changed,coefficients]
    simp only [applyRows,List.foldl_append]

theorem matched {y : Sheet D} (v : Circuit D I x) (w : Circuit D I y)
    (h : x.read = y.read) (hc : v.coefficients = w.coefficients) :
    v.last.read = w.last.read := by rw [v.computed,w.computed,h,hc]

open SixBirdsBH.Singularity.MatchedSource
theorem contracted {y : Sheet D} (v : Circuit D I x) (w : Circuit D I y)
    (h : x.read = y.read) (hc : v.coefficients = w.coefficients)
    {K : Type} [Fintype K] (r : K → D) (c : Form)
    (a : K → Fin 4 → Fin 4 → ℂ) (b : K → K → Fin 4 → Fin 4 → ℂ) :
    stress r c a b v.last.read = stress r c a b w.last.read :=
  congrArg _ (matched v w h hc)
end Circuit
end Live
end Source

#print axioms Source.Live.applyRows
#print axioms Source.Live.MoveOn.coefficients
#print axioms Source.Live.MoveOn.changed
#print axioms Source.Live.Circuit
#print axioms Source.Live.Circuit.last
#print axioms Source.Live.Circuit.coefficients
#print axioms Source.Live.Circuit.computed
#print axioms Source.Live.Circuit.matched
#print axioms Source.Live.Circuit.contracted
end SixBirdsBH.Closure.Smoothness.NarrowStation
