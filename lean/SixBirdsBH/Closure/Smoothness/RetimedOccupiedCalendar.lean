import SixBirdsBH.Closure.Smoothness.RetimedDatedWalk
import SixBirdsBH.Closure.Smoothness.RetimedStationLeg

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
variable {B : Type} [Fintype B] [DecidableEq B]

def changed (x : Sheet D) (e : x.basis ≃ (C × Trains B J)) :=
  move (charted x e) (U C B J)

/-- Split the actual time order at the exchange. Its input chart is
only a naming of the *whole* present basis, including the waste.
There is no second initial state in the late part. -/
structure Calendar (c : Cauchy S D I) (P : Type) (x : Sheet D) (C B J : Type)
    [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] where
  early : Walk c P x
  number : ℕ
  layout : (early.node number).basis ≃ (C × Trains B J)
  late : Walk c P (changed (early.node number) layout)

namespace Calendar
variable (t : Calendar c P x C B J)

abbrev Time := Fin (t.number+1) ⊕ ℕ

def input := charted (t.early.node t.number) t.layout
def ready : Trip c P x t.input :=
  (t.early.untilAt t.number).join (enter _ t.layout)

def out := changed (t.early.node t.number) t.layout
def crossAt : Trip c P t.input t.out :=
  station (C:=C) (B:=B) (J:=J) t.input.state t.input.fields

def node : t.Time → Sheet D
  | .inl i => t.early.node i.val
  | .inr i => t.late.node i

def segment : (i : t.Time) → Trip c P x (t.node i)
  | .inl i => t.early.untilAt i.val
  | .inr i => (t.ready.join t.crossAt).join (t.late.untilAt i)

variable (σ : Density (R × x.basis))

def incoming : Density (R × C × Trains B J) := t.ready.run σ
def released : Density (R × C × Trains B J) := t.crossAt.run (t.incoming σ)

def atMark (i : t.Time) := (t.segment i).run σ

theorem before (i : Fin (t.number+1)) :
    t.atMark σ (.inl i) = (t.early.untilAt i.val).run σ := rfl

theorem after (i : ℕ) :
    t.atMark σ (.inr i) = (t.late.untilAt i).run (t.released σ) := rfl

theorem apply_station :
    let V := foldFull (Ref:=R) (inbound C B J)
    (t.released σ).matrix = V * (t.incoming σ).matrix * Vᴴ :=
  station_run t.input.state t.input.fields (t.incoming σ)

theorem at_station : (t.incoming σ).matrix =
    (((t.early.untilAt t.number).run σ).reindex
      (Equiv.prodCongr (Equiv.refl R) t.layout)).matrix :=
  in_chart (c:=c) (P:=P) _ t.layout ((t.early.untilAt t.number).run σ)

end Calendar
end Spine

#print axioms Spine.Calendar.segment
#print axioms Spine.Calendar.before
#print axioms Spine.Calendar.after
#print axioms Spine.Calendar.apply_station
#print axioms Spine.Calendar.at_station
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
