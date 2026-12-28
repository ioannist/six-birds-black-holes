import SixBirdsBH.Closure.Smoothness.RetimedMountedReturn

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
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

attribute [local instance] Stroke.finite Stroke.decidable

/-- Each address denotes one dated profile on a specific body.
The finite choices (including register charts) are fixed at
installation, before any programme selection. -/
structure Menu where
  keys : Type
  finite : Fintype keys
  motors : keys → Stroke
  work : ℝ

attribute [local instance] Menu.finite

def Menu.reserve (m : Menu) := stockMass m.motors m.work

theorem Menu.room (m : Menu) : |m.work| < m.reserve := by
  have he : 0 ≤ ∑ k, ‖(m.motors k).gain‖ * ‖(m.motors k).H‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg (m.motors k).H)
  unfold reserve stockMass
  linarith

/-- Idle is the very same compensated action at zero drive.
It acts by identity on the whole preceding input. -/
theorem idle_mass (m : Menu) (ρ : Density (R × J)) (A : Square J) :
    let b := NormalProgramme.Powered.fuel A (actuator ρ).matrix m.reserve 0
    |m.work| < b ∧ b+0*(eval ρ.matrix ((1 : Square R) ⊗ₖ A)).re = m.reserve ∧
    afterUnit ρ.matrix (1 : Square J) = ρ.matrix := by
  simpa [NormalProgramme.Powered.fuel,afterUnit,Matrix.one_kronecker_one] using m.room

/-- Fill in the missing strokes. The second index is literally
the ordered list of balances of the physical Mounted judgement.
A busy slot must consume one such stroke, from its *own* menu.
Idle consumes none. Neither constructor accepts a proper mass. -/
inductive Installed (S : Type) : List (S × Menu) → List Balance → Type 1 where
  | start : Installed S [] []
  | off {w l} (s : S) (m : Menu) (r : Installed S w l) :
      Installed S ((s,m)::w) l
  | use {w l} {R : Type} [Fintype R] [DecidableEq R]
      (s : S) (m : Menu) (k : m.keys) (q : unitInterval)
      (ρ : Density (R × (m.motors k).cell)) (r : Installed S w l) :
      Installed S ((s,m)::w) (Stroke.charge m.motors m.work k q ρ :: l)

namespace Installed

def amounts {f : List (S × Menu)} {l : List Balance} (p : Installed S f l) :
    List (S × ℝ) := by
  induction p with
  | start => exact []
  | off s m r ih => exact (s,m.reserve) :: ih
  | use s m k q ρ r ih => exact (s,(Stroke.charge m.motors m.work k q ρ).actual) :: ih

variable {f : List (S × Menu)} {l : List Balance}

theorem actual (p : Installed S f l) :
    p.amounts = f.map (fun x => (x.1,x.2.reserve)) := by
  induction p with
  | start => rfl
  | off s m r ih =>
    exact congrArg (List.cons (s,m.reserve)) ih
  | use s m k q ρ r ih =>
    have h := Stroke.on_row m.motors m.work k q ρ (fun _ : Unit => 0)
    have he : (Stroke.charge m.motors m.work k q ρ).actual = m.reserve := h.2.2
    exact congrArg₂ List.cons (congrArg (Prod.mk s) he) ih

end Installed
end Live
end Source

#print axioms Source.Live.Menu.reserve
#print axioms Source.Live.Menu.room
#print axioms Source.Live.idle_mass
#print axioms Source.Live.Installed
#print axioms Source.Live.Installed.amounts
#print axioms Source.Live.Installed.actual
end SixBirdsBH.Closure.Smoothness.NarrowStation
