import SixBirdsBH.Closure.Smoothness.RetimedInsertions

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

open SixBirdsBH.Singularity.MatchedSource Scale

/-- At one spacetime mask and one finite regulator, keep the same
preparation. Different settings live in the internal programme
blocks. The sizes, physical tests and supports can change when
the regulator changes. Nothing in this structure is a tensor
or an equality between two observed entries. -/
structure Exposure (W : Type) where
  D : Type
  K : Type
  P : Type
  S : Type
  I : Type
  fi : Fintype I
  ki : Fintype K
  di : DecidableEq I
  c : Cauchy S D I
  f : List (P × Menu)
  w : List (Command S)
  prepared : Sheet D
  mask : Mask D K P
  out : W → Sheet D
  held : W → List ℂ
  running : W → List Balance
  actual : W → List (P × ℝ)
  issued : ∀ j, Deployed c f w prepared (out j) (held j) (running j) (actual j)

attribute [local instance] Exposure.fi Exposure.ki Exposure.di
namespace Exposure
variable {W : Type} (e : Exposure W)

def price (j : W) := e.mask.physical (e.out j) (e.held j) (e.actual j)
def chart (j : W) := e.mask.regulated (e.out j).read (e.held j) (e.actual j)

theorem masks (j k : W) :
    e.chart j = e.chart k ∧ e.price j = (e.chart k).measured ∧
    (∀ v ∈ e.running j, v.paid) := by
  obtain ⟨ho,hh,ha,h,_⟩ := realized_source (e.issued j) (e.issued k) rfl
  have he : e.chart j = e.chart k := by unfold chart; rw [ho,hh,ha]
  refine ⟨he,?_,h⟩
  rw [← he,price,e.mask.identify,Pieces.total]
  rfl

theorem same (j k : W) : e.price j = e.price k :=
  (e.masks j k).2.1.trans (e.masks k k).2.1.symm
end Exposure
end Live
end Source

#print axioms Source.Live.Exposure
#print axioms Source.Live.Exposure.price
#print axioms Source.Live.Exposure.chart
#print axioms Source.Live.Exposure.masks
#print axioms Source.Live.Exposure.same
end SixBirdsBH.Closure.Smoothness.NarrowStation
