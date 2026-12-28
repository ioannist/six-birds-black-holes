import SixBirdsBH.Closure.Smoothness.RetimedWardSource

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
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ W : Type} {L : Filter Λ}
    {X : Type*}
variable {P : Type} {N : ℕ}

def pickups : List (Command S) → ℕ
  | [] => 0
  | .collect _ :: r => pickups r + 1
  | .normal _ :: r => pickups r
  | .write _ :: r => pickups r

theorem Mounted.count {c : Cauchy S D I} {w : List (Command S)}
    {x y : Sheet D} {b : List ℂ} {l : List Balance} (m : Mounted c w x y b l) :
    b.length = pickups w := by
  induction m <;> first | rfl | assumption | simp_all only [List.length_append,
    List.length_cons,List.length_nil,pickups]

def addCost (z : Pieces E) (t : Form) : Pieces E :=
  {z with material := z.material + t}

def fee (p : ℝ × Form) := p.1 • p.2

namespace Exposure
attribute [local instance] Exposure.ki Exposure.fi Exposure.di
variable (e : Exposure W)

def bare (w : W) : Pieces (e.K → ℝ) :=
  e.mask.regulated (e.out w).read [] []

def fees (w : W) : List (ℝ × Form) :=
  ((e.held w).reverse.zipIdx.map fun q => (q.1.re,e.mask.clock.aperture q.2)) ++
  (e.f.map fun a => (a.2.reserve,e.mask.clock.actuatorAt a.1))

theorem length (w : W) :
    (e.fees w).length = pickups e.w + e.f.length := by
  simp only [fees,List.length_append,List.length_map,List.length_zipIdx,
    List.length_reverse,(e.issued w).forget.count]

theorem account (w : W) :
    e.chart w = addCost (e.bare w) ((e.fees w).map fee).sum := by
  unfold chart
  rw [(e.issued w).profile]
  simp only [bare,Mask.regulated,addCost,Material.cost,fees,List.map_append,
    List.map_map,Function.comp_def,fee,List.sum_append,List.map_nil,
    List.reverse_nil,List.zipIdx_nil,List.sum_nil,add_zero,add_assoc]
end Exposure

/-- Only the operator spaces, shapes and readings depend on the
regulator. Commands and the list of private addresses are chosen
before varying it. Repeated addresses are allowed. -/
structure Bench (W : Type) (calls : List (Command S)) (site : Fin N → P) where
  D : Type
  K : Type
  I : Type
  fi : Fintype I
  ki : Fintype K
  di : DecidableEq I
  c : Cauchy S D I
  menu : Fin N → Menu
  prepared : Sheet D
  mask : Mask D K P
  out : W → Sheet D
  held : W → List ℂ
  running : W → List Balance
  actual : W → List (P × ℝ)
  issued : ∀ j, Deployed c (List.ofFn fun r => (site r, menu r)) calls
    prepared (out j) (held j) (running j) (actual j)

namespace Bench
variable {calls : List (Command S)} {site : Fin N → P}
    (b : Bench W calls site)

def expose : Exposure W :=
  ⟨b.D,b.K,P,S,b.I,b.fi,b.ki,b.di,b.c,List.ofFn fun r => (site r,b.menu r),
    calls,b.prepared,b.mask,b.out,b.held,b.running,b.actual,b.issued⟩

theorem size (w : W) :
    (b.expose.fees w).length = pickups calls + N := by
  rw [Exposure.length]
  exact congrArg (pickups calls + ·) List.length_ofFn

def item (w : W) (r : Fin (pickups calls + N)) :=
  (b.expose.fees w).get (Fin.cast (b.size w).symm r)

theorem book (w : W) :
    b.expose.chart w = addCost (b.expose.bare w) (∑ r, fee (b.item w r)) := by
  have ha : b.expose.fees w = List.ofFn (b.item w) :=
    (List.ofFn_get _).symm.trans (List.ofFn_congr (b.size w) _)
  rw [Exposure.account,ha,List.map_ofFn,List.sum_ofFn]
  rfl
end Bench
end Live
end Source

#print axioms Source.Live.pickups
#print axioms Source.Live.Mounted.count
#print axioms Source.Live.addCost
#print axioms Source.Live.fee
#print axioms Source.Live.Exposure.bare
#print axioms Source.Live.Exposure.fees
#print axioms Source.Live.Exposure.length
#print axioms Source.Live.Exposure.account
#print axioms Source.Live.Bench
#print axioms Source.Live.Bench.expose
#print axioms Source.Live.Bench.size
#print axioms Source.Live.Bench.item
#print axioms Source.Live.Bench.book
end SixBirdsBH.Closure.Smoothness.NarrowStation
