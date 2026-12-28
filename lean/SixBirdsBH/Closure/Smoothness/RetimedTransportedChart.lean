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

def move (x : Sheet D) (A : CMatrix J x.basis) : Sheet D :=
  record (A * x.state * Aᴴ) (fun i => A * x.fields i * Aᴴ)

def basisLeg (ρ : Square F) (X : D → Square F) (A : CMatrix J F)
    (h : Aᴴ * A = 1) (k : A * Aᴴ = 1) (Y : D → Square J) (e : backward A Y = X) :
    Trip c P (record ρ X) (record (A * ρ * Aᴴ) Y) := by
  subst X
  exact .leg ⟨[],[],[],[],[],.pass (.basis ρ A k h Y (.finish _)) (.finish _)⟩

theorem basisMap (ρ : Square F) (X : D → Square F) (A : CMatrix J F)
    (h : Aᴴ * A = 1) (k : A * Aᴴ = 1) (Y : D → Square J) (e : backward A Y = X) :
    (basisLeg (c:=c) (P:=P) ρ X A h k Y e).path.map = Map.iso A h := by
  subst X
  rfl

def rotate (x : Sheet D) (A : CMatrix J x.basis) (h : Aᴴ * A = 1) (k : A * Aᴴ = 1) :
    Trip c P x (move x A) := by
  let Y := fun i => A * x.fields i * Aᴴ
  have he : backward A Y = x.fields := by
    funext i
    change Aᴴ * (A * x.fields i * Aᴴ) * A = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]
  exact basisLeg x.state x.fields A h k Y he

theorem rotated (x : Sheet D) (A : CMatrix J x.basis) (h : Aᴴ * A = 1) (k : A * Aᴴ = 1)
    (σ : Density (R × x.basis)) :
    ((rotate (c:=c) (P:=P) x A h k).run σ).matrix = enlarge A σ.matrix := by
  have he (r s : R) (u v : J) :
      enlarge A σ.matrix (r,u) (s,v) =
        (A * block σ.matrix r s * Aᴴ) u v := by
    rw [enlarge,rev_extend]
    simp [block,extend,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,ite_mul,mul_ite]
  unfold Trip.run rotate
  dsimp only
  rw [basisMap]
  ext ⟨r,u⟩ ⟨s,v⟩
  rw [he]
  rfl
end Spine

#print axioms Spine.move
#print axioms Spine.rotate
#print axioms Spine.rotated
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
