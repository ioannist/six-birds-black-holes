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

namespace Spine
variable {B T : Type} [Fintype B] [DecidableEq B] [Fintype T] [DecidableEq T]

abbrev Common (B C J : Type) := B × C × J

/-- Symmetric index padding in the master comparison. No copying
operation is made on the physical state. This is a linear embedding
of basis columns, including both legs of every coherence. -/
def nameIn (z : Z) (f : F) : (C × Trains B J) ↪ (Z × Trains (Common B C J) F) where
  toFun x := (z,((x.2.1.1,x.1,x.2.2),(x.2.1.2,x.1,x.2.2)),f)
  inj' := by
    rintro ⟨a,⟨b,c⟩,j⟩ ⟨a',⟨b',c'⟩,j'⟩
    simp only [Prod.mk.injEq]
    rintro ⟨_,⟨⟨rfl,rfl,rfl⟩,rfl,_⟩,_⟩
    exact ⟨rfl,⟨rfl,rfl⟩,rfl⟩

def reverseAt (C B J : Type) :=
  Equiv.prodCongr (Equiv.refl C) (both B J)

theorem swap_name : U C B J = basisEncoding (reverseAt C B J) := by
  ext ⟨a,u⟩ ⟨b,v⟩
  simp [U,extend,change,Matrix.kroneckerMap_apply,Matrix.one_apply,
    basisEncoding,reverseAt,ite_mul,ite_and]
  split_ifs <;> rfl

theorem through_perm (h : I → J) (e : J ≃ J) (d : I ≃ I)
    (k : ∀ i, e (h i) = h (d i)) :
    basisEncoding e * basisEncoding h = basisEncoding h * basisEncoding d := by
  ext i j
  rw [mul_basisEncoding,mul_basisEncoding]
  simp [basisEncoding,k]

theorem swap_both (z : Z) (f : F) :
    U Z (Common B C J) F * image (nameIn z f) =
     image (nameIn z f) * U C B J := by
  rw [swap_name,swap_name]
  exact through_perm (nameIn z f) _ _ (fun _ => rfl)

theorem swap_full (z : Z) (f : F) :
    foldFull (Ref:=R) (inbound Z (Common B C J) F) * extend R (image (nameIn z f)) =
      extend R (image (nameIn z f)) * foldFull (Ref:=R) (inbound C B J) := by
  simp only [inbound,foldFull,capture,Matrix.one_mul]
  change ((1 : Square R) ⊗ₖ U Z (Common B C J) F) * ((1 : Square R) ⊗ₖ image (nameIn z f)) =
    ((1 : Square R) ⊗ₖ image (nameIn z f)) * ((1 : Square R) ⊗ₖ U C B J)
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,swap_both]
end Spine

#print axioms Spine.nameIn
#print axioms Spine.swap_name
#print axioms Spine.through_perm
#print axioms Spine.swap_both
#print axioms Spine.swap_full
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
