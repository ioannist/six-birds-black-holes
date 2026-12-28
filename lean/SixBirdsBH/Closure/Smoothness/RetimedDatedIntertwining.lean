import SixBirdsBH.Closure.Smoothness.RetimedTwoDateEmbedding
import SixBirdsBH.Closure.Smoothness.RetimedMeasuredMatrix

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

namespace Spine
variable {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]

def liftAt (z : Z) (f : F) (σ : Density (R × C × Trains B J)) :=
  represented (image (nameIn z f)) (image_unit _) σ

theorem on_legs (A : CMatrix J I) (V : Square J) (W : Square I)
    (ρ : Square I) (h : V * A = A * W) :
    A * (W * ρ * Wᴴ) * Aᴴ = V * (A * ρ * Aᴴ) * Vᴴ := by
  have hh : Wᴴ * Aᴴ = Aᴴ * Vᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.symm
  simp only [← Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.mul_assoc,hh]

variable {D S P : Type} {q : Cauchy S D I} {x : Sheet D}
attribute [local instance] Sheet.finite Sheet.dec

/-- The state before and the state after the exchange embed on
the master chart without any divisibility restriction on the
possibly much larger, or smaller, later readout. -/
theorem mounted_both (t : Calendar q P x C B J) (σ : Density (R × x.basis))
    (z : Z) (f : F) :
    let V := foldFull (Ref:=R) (inbound Z (Common B C J) F)
    (liftAt z f (t.released σ)).matrix = V * (liftAt z f (t.incoming σ)).matrix * Vᴴ := by
  intro V
  change enlarge (image (nameIn z f)) (t.released σ).matrix =
    V * enlarge (image (nameIn z f)) (t.incoming σ).matrix * Vᴴ
  rw [t.apply_station]
  exact on_legs _ _ _ _ (swap_full z f)
end Spine

#print axioms Spine.liftAt
#print axioms Spine.on_legs
#print axioms Spine.mounted_both
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
