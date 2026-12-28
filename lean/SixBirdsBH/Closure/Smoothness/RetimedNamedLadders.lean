import SixBirdsBH.Closure.Smoothness.RetimedNormalPickup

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

/-- Lower a single mode. Cyclic wrap in the permutation carries
weight zero at the vacuum. This definition also applies at the
very last retained level. -/
def lowerMode (N : J → ℕ) (e : J ≃ J) : Square J :=
  Matrix.of fun i j => if i = e j then (Real.sqrt (N j) : ℂ) else 0

theorem numbered (N : J → ℕ) (e : J ≃ J) :
    (lowerMode N e)ᴴ * lowerMode N e = Matrix.diagonal (fun i => (N i : ℂ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, lowerMode, Matrix.of_apply,
    apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, e.injective.eq_iff]
  by_cases h : i = j
  · subst i
    simp [← Complex.ofReal_mul,← pow_two]
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (N j) : (0 : ℝ) ≤ _)
  · simp [Matrix.diagonal,h]

def ladderPrice (A : Qubit → Square J) : Square J :=
  1 + (A 0)ᴴ*A 0 + (A 1)ᴴ*A 1

theorem both_levels (N : Qubit → J → ℕ) (e : Qubit → (J ≃ J)) :
    ladderPrice (fun b => lowerMode (N b) (e b)) =
    price (fun i => N 0 i + N 1 i) := by
  rw [ladderPrice,numbered,numbered]
  ext i j
  by_cases h : i = j
  · subst i
    simp [price]
    ring
  · simp [price,Matrix.diagonal,Matrix.one_apply,h]

def writeDown (n : ℕ) (b : Qubit) : Square (Stock n) :=
  lowerMode (fun x => if b = 0 then x.1.1.val else x.1.2.val)
    (Equiv.prodCongr
      (Equiv.prodCongr (Equiv.subRight (if b = 0 then 1 else 0))
        (Equiv.subRight (if b = 0 then 0 else 1))) (Equiv.refl _))

theorem write_number (n : ℕ) :
    ladderPrice (writeDown n) = price (stockN n) := by
  unfold writeDown
  rw [both_levels (J:=Stock n) (fun b x => if b = 0 then x.1.1.val else x.1.2.val)
    (fun b => Equiv.prodCongr (Equiv.prodCongr (Equiv.subRight (if b = 0 then 1 else 0))
      (Equiv.subRight (if b = 0 then 0 else 1))) (Equiv.refl _))]
  rfl

open OccupiedNativeInlet in
def nativeDown (n : ℕ) (b : Qubit) : Square (Tagged n) :=
  lowerMode (fun x => (x.1 b).val)
    (Equiv.prodCongr (Equiv.piCongrRight
      (fun i => Equiv.subRight (if i = b then 1 else 0))) (Equiv.refl _))

theorem native_number (n : ℕ) :
    ladderPrice (nativeDown n) =
    price (fun x : OccupiedNativeInlet.Tagged n => OccupiedNativeInlet.energy x.1) := by
  unfold nativeDown
  rw [both_levels (J:=OccupiedNativeInlet.Tagged n) (fun b x => (x.1 b).val)
    (fun b => Equiv.prodCongr (Equiv.piCongrRight
      (fun i => Equiv.subRight (if i = b then 1 else 0))) (Equiv.refl _))]
  simp only [OccupiedNativeInlet.energy,Fin.sum_univ_two]
end Live
end Source

#print axioms Source.Live.lowerMode
#print axioms Source.Live.numbered
#print axioms Source.Live.ladderPrice
#print axioms Source.Live.both_levels
#print axioms Source.Live.writeDown
#print axioms Source.Live.write_number
#print axioms Source.Live.nativeDown
#print axioms Source.Live.native_number
end SixBirdsBH.Closure.Smoothness.NarrowStation
