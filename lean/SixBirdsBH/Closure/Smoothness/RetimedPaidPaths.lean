import SixBirdsBH.Closure.Smoothness.RetimedDatedAction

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

open WholeRadiationChart TaggedRadiationContact OccupiedContact
attribute [local instance] Source.Live.Stroke.finite Source.Live.Stroke.decidable Menu.finite
  Sheet.finite Sheet.dec
variable {S D P : Type} {c : Cauchy S D I} {w v : List (Command S)} {x y z : Sheet D}
    {b d : List ℂ} {l l' : List Balance} {f : List (P × Menu)} {a : List (P × ℝ)}
open SixBirdsBH.Decoding PhysicalProcessor NormalProgramme NormalProgramme.Console
namespace Spine

def append {g : List (P × Menu)} {a' : List (P × ℝ)}
    (r : Deployed c f w x y b l a) (t : Deployed c g v y z d l' a') :
    Deployed c (f++g) (w++v) x z (d++b) (l++l') (a++a') := by
  induction r with
  | finish x => simpa using t
  | pass h r ih =>
    rw [List.append_assoc,← List.append_assoc d]
    exact .pass h (ih t)
  | off s m ρ X A r ih => exact .off s m ρ X A (ih t)
  | use s m k q ρ X r ih => exact .use s m k q ρ X (ih t)

structure Leg (c : Cauchy S D I) (P : Type) (x y : Sheet D) where
  sites : List (P × Menu)
  calls : List (Command S)
  held : List ℂ
  running : List Balance
  actual : List (P × ℝ)
  issued : Deployed c sites calls x y held running actual

inductive Trip (c : Cauchy S D I) (P : Type) : Sheet D → Sheet D → Type 1 where
  | leg {x y} (s : Leg c P x y) : Trip c P x y
  | join {x y z} (u : Trip c P x y) (v : Trip c P y z) : Trip c P x z

namespace Trip

def stay (x : Sheet D) : Trip c P x x :=
  leg ⟨[],[],[],[],[],.finish x⟩

def book (r : Trip c P x y) : Leg c P x y := by
  induction r with
  | leg s => exact s
  | join u v h k => exact ⟨_,_,_,_,_,append h.issued k.issued⟩

def path (r : Trip c P x y) : Link x y := by
  induction r with
  | leg s => exact executed s.issued
  | join u v h k => exact ⟨h.map.through k.map,
      (congrArg k.map.act h.reached).trans k.reached⟩

def run (r : Trip c P x y) (σ : Density (R × x.basis)) : Density (R × y.basis) :=
  r.path.map.joint σ

theorem continue_at (u : Trip c P x y) (v : Trip c P y z) (σ : Density (R × x.basis)) :
    (u.join v).run σ = v.run (u.run σ) :=
  Map.continuation u.path.map v.path.map σ

theorem same_input (r : Trip c P x y) (σ : Density (R × x.basis))
    (h : rest σ.matrix = x.state) :
    ref (r.run σ).matrix = ref σ.matrix ∧ rest (r.run σ).matrix = y.state := by
  refine ⟨r.path.map.spectator _,?_⟩
  exact (r.path.map.forget _).trans ((congrArg r.path.map.act h).trans r.path.reached)
end Trip
end Spine

#print axioms Spine.append
#print axioms Spine.Trip.book
#print axioms Spine.Trip.path
#print axioms Spine.Trip.continue_at
#print axioms Spine.Trip.same_input
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
