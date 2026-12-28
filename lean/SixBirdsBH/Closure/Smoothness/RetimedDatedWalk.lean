import SixBirdsBH.Closure.Smoothness.RetimedPaidPaths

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

def sheetAt (x : Sheet D) (marks : ℕ → Sheet D) : ℕ → Sheet D
  | 0 => x
  | k+1 => marks k

/-- After the last physical event extend by identity legs. Every
finite prefix starts at the same sheet, even across a change of basis. -/
structure Walk (c : Cauchy S D I) (P : Type) (x : Sheet D) where
  marks : ℕ → Sheet D
  step : ∀ i, Trip c P (sheetAt x marks i) (marks i)

namespace Walk
variable (w : Walk c P x)

def node (i : ℕ) := sheetAt x w.marks i

def untilAt : (i : ℕ) → Trip c P x (w.node i)
  | 0 => Trip.stay x
  | i+1 => (untilAt i).join (w.step i)

def interval (i : ℕ) : (k : ℕ) → Trip c P (w.node i) (w.node (i+k))
  | 0 => Trip.stay _
  | k+1 => (interval i k).join (w.step (i+k))

theorem later (σ : Density (R × x.basis)) (i k : ℕ) :
    (w.untilAt (i+k)).run σ = (w.interval i k).run ((w.untilAt i).run σ) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,interval]
    apply density_ext
    rfl
  | succ k ih =>
    exact congrArg (w.step (i+k)).run ih

end Walk
end Spine

#print axioms Spine.Walk.untilAt
#print axioms Spine.Walk.interval
#print axioms Spine.Walk.later
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
