import SixBirdsBH.Closure.Smoothness.RetimedNamedPrices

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

/-- A is an actual dated field operation. The common linear
preimage acts on a test, including its constant coordinate.
D can be the full infinite family of these tests. The two
summands are the retained tests and the *entering* held rails.
At a write only, split off the fresh-bank coefficients. -/
structure Cauchy (S D I : Type) where
  pre : S → HeldTests D → D × (I → ℂ)
  kernel : I → I → ℂ

inductive Command (S : Type) where
  | normal (place : S)
  | write (place : S)
  | collect (place : S)

def readAt {T : Type} (b : T → D) (v : Moments D) : Moments T :=
  ⟨v.one ∘ b,fun i j => v.two (b i) (b j)⟩

theorem at_primal {T : Type} (b : T → D) (ρ : Square R) (X : D → Square R) :
    (record ρ (X ∘ b)).read = readAt b (record ρ X).read := rfl

namespace Cauchy
variable (c : Cauchy S D I)
def whole (s : S) (q : HeldTests D) := (c.pre s q).1
def old (s : S) (d : D) := c.whole s (.inl d)
def fresh (s : S) (d : D) := (c.pre s (.inl d)).2

def writer (s : S) : Stage D I :=
  ⟨c.old s,c.fresh s,c.kernel⟩

/-- All occupied tests and *ordered* prices in reverse pickup
order. No input for the next covariance, held bill or separate
list of coordinate matrices. -/
def follow : List (Command S) → Moments D → List ℂ → Moments D × List ℂ
  | [], m, b => (m,b)
  | .normal s :: w,m,b => follow w (readAt (c.old s) m) b
  | .write s :: w,m,b => follow w ((c.writer s).advance m) b
  | .collect s :: w,m,b =>
      let n := readAt (c.whole s) m
      follow w (keepTests n) (heldBill n :: b)

end Cauchy

/-- These are the old modes of this basis, not an arbitrary
array indexed by a date. An equivalence changes only their order. -/
theorem coordinate_return {T : Type} [Fintype T]
    (e : T ≃ I) (L : D → I → ℂ) (X : I → A) :
    (fun q => Source.signal (fun t => L q (e t)) (X ∘ e)) =
      (fun q => Source.signal (L q) X) := by
  funext q
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem coordinate_pair {T : Type} [Fintype T] {U : Type} [Fintype U]
    (e : T ≃ I) (g : U ≃ I) (L H : I → ℂ) (m : I → I → ℂ) :
    (∑ i : T, ∑ j : U, L (e i) * H (g j) * m (e i) (g j)) =
      ∑ i : I, ∑ j : I, L i * H j * m i j := by
  refine Fintype.sum_equiv e _ _ fun i => ?_
  exact Fintype.sum_equiv g _ _ fun _ => rfl
end Live
end Source

#print axioms Source.Live.readAt
#print axioms Source.Live.at_primal
#print axioms Source.Live.Cauchy.whole
#print axioms Source.Live.Cauchy.old
#print axioms Source.Live.Cauchy.writer
#print axioms Source.Live.Cauchy.follow
#print axioms Source.Live.coordinate_return
#print axioms Source.Live.coordinate_pair
end SixBirdsBH.Closure.Smoothness.NarrowStation
