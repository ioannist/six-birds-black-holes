import SixBirdsBH.Closure.Smoothness.RetimedLocalAction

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

structure Link {D D' : Type} (x : Sheet D) (y : Sheet D') where
  map : Map x.basis y.basis
  reached : map.act x.state = y.state

def readCharge {x : Sheet (HeldTests D)} {u : ℂ} (r : Receipt D x y u) :
    Link x y := by
  induction r with
  | pulse ρ X F U hu h => exact ⟨Map.localUnit _ U hu,rfl⟩
  | change ρ V hV hu Y t ih => exact ⟨(Map.iso V hu).through ih.map,ih.reached⟩

def spin (R : Type) [Fintype R] [DecidableEq R] (s : Source.Live.Stroke)
    (q : unitInterval) : Map (R × s.cell) (R × s.cell) :=
  Map.localUnit _ (s.turn q) (SpectralContact.unitary s.hermitian 0 (s.phase q)).1

def mountedPath (r : Mounted c w x y b l) : Link x y := by
  induction r with
  | finish x => exact ⟨Map.stay _,rfl⟩
  | normal s ρ X t ih => exact ⟨ih.map,ih.reached⟩
  | basis ρ V hV hu Y t ih => exact ⟨(Map.iso V hu).through ih.map,ih.reached⟩
  | supply ρ η X t ih => exact ⟨(Map.fresh _ η).through ih.map,ih.reached⟩
  | power a w₀ k q ρ X t ih => exact ⟨(spin _ (a k) q).through ih.map,ih.reached⟩
  | write s n f θ ρ X F hf hk t ih =>
    refine ⟨(Map.iso _ (extend_iso _ (transfer n f θ).iso)).through ih.map,?_⟩
    exact (congrArg ih.map.act (moving_state n f θ ρ).symm).trans ih.reached
  | collect s ρ X m t ih =>
    exact ⟨(readCharge m).map.through ih.map,
      (congrArg ih.map.act (readCharge m).reached).trans ih.reached⟩

def executed (r : Deployed c f w x y b l a) : Link x y := by
  induction r with
  | finish x => exact ⟨Map.stay _,rfl⟩
  | pass h t ih =>
    exact ⟨(mountedPath h).map.through ih.map,
      (congrArg ih.map.act (mountedPath h).reached).trans ih.reached⟩
  | off s m ρ X A t ih => exact ⟨(Map.localUnit _ 1 (by simp)).through ih.map,ih.reached⟩
  | use s m k q ρ X t ih => exact ⟨(spin _ (m.motors k) q).through ih.map,ih.reached⟩

end Spine

#print axioms Spine.readCharge
#print axioms Spine.spin
#print axioms Spine.mountedPath
#print axioms Spine.executed
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
