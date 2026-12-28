import SixBirdsBH.Closure.Smoothness.RetimedSlots

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]

def change (f : J ≃ J) := basisEncoding f

theorem unit (f : J ≃ J) :
    (change f)ᴴ * change f = 1 ∧ change f * (change f)ᴴ = 1 := by
  have he : (change f)ᴴ * change f = 1 := basisEncoding_isometry f f.injective
  exact ⟨he,mul_eq_one_comm.mp he⟩

/-- The order on the two number registers is (field, material),
both before and after the operation. J holds the rest in transported
coordinates, including its genuine bypass and its discarded modes. -/
def both (I J : Type) := Equiv.prodCongr (Equiv.prodComm I I) (Equiv.refl J)

def capture (f : J ≃ J) : FactorizedStep C J where
  uSys := 1
  uComp := change f
  uSys_unitary := by simp
  uSys_unitary_right := by simp
  uComp_unitary := (unit f).1
  uComp_unitary_right := (unit f).2

theorem entries (a b : I) (j : J) (z : (I × I) × J) :
    change (both I J) z ((a,b),j) = if z = ((b,a),j) then 1 else 0 := by
  simp [change,basisEncoding,both,eq_comm]

theorem cut (f : J ≃ J) (X : Square (R × (C × J))) (x y : R × (C × J)) :
    let U := foldFull (Ref:=R) [capture (C:=C) f]
    let k (v : R × (C × J)) := (v.1,v.2.1,f v.2.2)
    (U*X*Uᴴ) (k x) (k y) = X x y := by
  intro U k
  have he (v w : R × (C × J)) : U (k v) w = if v = w then 1 else 0 := by
    simp [U,k,foldFull,capture,change,Matrix.kroneckerMap_apply,Matrix.one_apply,
      basisEncoding,ite_mul,Prod.ext_iff,ite_and,eq_comm]
    split_ifs <;> first | rfl | contradiction
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,he,ite_mul,apply_ite]

theorem outgoing (J : Type) [Fintype J] [DecidableEq J] :
    (1 : Square J)ᴴ * 1 = 1 := by simp
end Source

#print axioms Source.unit
#print axioms Source.capture
#print axioms Source.entries
#print axioms Source.cut
#print axioms Source.outgoing
end SixBirdsBH.Closure.Smoothness.NarrowStation
