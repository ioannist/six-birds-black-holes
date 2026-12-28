import SixBirdsBH.Closure.Smoothness.RetimedBilateral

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

/-- A fixed linear combination of zeroth, first and ordered
second insertions. The polynomial is evaluated on the *joint*
sheet even if it is later estimated in a smaller region. -/
structure Probe (D K : Type) where
  fixed : Form
  names : K → D
  linear : K → Fin 4 → Fin 4 → ℂ
  pair : PairProbe D K

namespace Probe
variable (a : Probe D K)

def observable (n : Sheet D) : Form := fun i j =>
  a.fixed i j + (eval n.state
    (∑ k, a.linear k i j • n.fields (a.names k))).re +
  a.pair.point n 1 1 i j

def contraction (m : Moments D) : Form := fun i j =>
  a.fixed i j + (∑ k, a.linear k i j * m.one (a.names k)).re +
  a.pair.kernel m 1 1 i j

theorem computed (n : Sheet D) : a.observable n = a.contraction n.read := by
  ext i j
  simp only [observable,contraction,PairProbe.ordered,map_sum,map_smul,smul_eq_mul]
  rfl
end Probe

/-- No branch parameter enters a profile. All terms are indexed
by their actual support or by the ordered list of completed pickups.
The latter is reversed by construction of Mounted. -/
structure Material (P : Type) where
  settled : Form
  aperture : ℕ → Form
  actuatorAt : P → Form

def Material.cost (m : Material P) (b : List ℂ) (l : List (P × ℝ)) : Form :=
  m.settled + (b.reverse.zipIdx.map fun q => q.1.re • m.aperture q.2).sum +
    (l.map fun q => q.2 • m.actuatorAt q.1).sum

structure Mask (D K P : Type) where
  C : PairProbe D K
  F : PairProbe D K
  x : K → ℝ
  y : K → ℝ
  z : K → ℝ
  w : K → ℝ
  X : K → ℝ
  Y : K → ℝ
  Z : K → ℝ
  U : K → ℝ
  f : K → ℝ
  g : K → ℝ
  homogeneous : Probe D K
  counter : Form
  macroTerm : Probe D K
  material : Probe D K
  clock : Material P
  acoustic : Probe D K

namespace Mask
variable (a : Mask D K P)

/-- Physical insertion before the perturbative split. The
subtraction is applied once, with its sign and full trace. -/
def physical (n : Sheet D) (b : List ℂ) (l : List (P × ℝ)) : Form :=
  (a.homogeneous.observable n - a.counter) +
  a.C.point n (a.X+a.f) (a.Y+a.g) + a.F.point n a.Z a.U +
  a.macroTerm.observable n + (a.material.observable n + a.clock.cost b l) +
  a.acoustic.observable n

def regulated (m : Moments D) (b : List ℂ) (l : List (P × ℝ)) : Pieces (K → ℝ) :=
  ⟨a.C.kernel m,a.F.kernel m,a.x,a.y,a.z,a.w,a.X,a.Y,a.Z,a.U,a.f,a.g,
    a.homogeneous.contraction m,a.counter,a.macroTerm.contraction m,
    a.material.contraction m + a.clock.cost b l,a.acoustic.contraction m⟩

theorem identify (n : Sheet D) (b : List ℂ) (l : List (P × ℝ)) :
    a.physical n b l = ∑ i, (a.regulated n.read b l).terms i := by
  rw [Pieces.total]
  simp only [physical, PairProbe.ordered,Probe.computed,regulated,Pieces.measured]
end Mask
end Live
end Source

#print axioms Source.Live.Probe.observable
#print axioms Source.Live.Probe.contraction
#print axioms Source.Live.Probe.computed
#print axioms Source.Live.Material.cost
#print axioms Source.Live.Mask.physical
#print axioms Source.Live.Mask.regulated
#print axioms Source.Live.Mask.identify
end SixBirdsBH.Closure.Smoothness.NarrowStation
