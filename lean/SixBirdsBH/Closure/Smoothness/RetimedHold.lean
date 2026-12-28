import SixBirdsBH.Closure.Smoothness.RetimedParallel
import SixBirdsBH.Closure.Smoothness.OccupiedNativeInlet
import SixBirdsBH.Closure.Smoothness.TaggedRadiationContact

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
set_option synthInstance.maxSize 1300
variable {I : Type} [Fintype I] [DecidableEq I]

def price (N : I → ℕ) : Square I :=
  Matrix.diagonal fun x => ((N x:ℂ)+1)

/-- The proper occupation hold is unchanged throughout the pulse. -/
theorem conserve (N : I → ℕ) (D : Square I)
    (h : ∀ i j, D i j ≠ 0 → N i = N j) (t : ℂ) :
    Commute (price N) (NormedSpace.exp (t • D)) := by
  have hh : Commute (price N) D := by
    unfold Commute SemiconjBy price
    ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hz : D i j = 0
    · simp [hz]
    · rw [h _ _ hz,mul_comm]
  exact (hh.smul_right t).exp_right

variable (n : ℕ) (f : Qubit)
def stockN (v : Stock n) := v.1.1.val + v.1.2.val

theorem away (x : Stock n) (h : stockN n x ≠ 6) (i : Qubit) :
    (source n f).V x i = 0 ∧ (memory n).V x i = 0 := by
  have hs (j : Fin 3) : x.1 ≠ support n j := by
    intro he
    apply h
    change x.1.1.val + x.1.2.val = 6
    rw [he,six]
  have hw (y : Pair n) (hy : x = raw n f y) :
      (WholeRadiationChart.signal n).V y i = 0 := by
    rw [← show x.1 = y from congrArg Prod.fst hy]
    change (basisEncoding (support n) * logical) x.1 i = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp [basisEncoding,hs j]
  constructor
  · change (basisEncoding (raw n f) * (WholeRadiationChart.signal n).V) x i = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : x = raw n f y
    · rw [hw y hy,mul_zero]
    · simp [basisEncoding,hy]
  · have hm : x ≠ fixed n i := by
      intro hx
      apply h
      rw [hx]
      exact six n 2
    simp [memory,basisEncoding,hm]

theorem relay (t : ℂ) :
    Commute (price (stockN n))
      (NormedSpace.exp (t • TaggedRadiationContact.drive (source n f) (memory n))) := by
  apply conserve
  intro i j h
  have hx : stockN n i = 6 := by
    by_contra hn
    apply h
    simp [TaggedRadiationContact.drive,Matrix.mul_apply,fun k => (away n f i hn k).1,
      fun k => (away n f i hn k).2]
  have hy : stockN n j = 6 := by
    by_contra hn
    apply h
    simp [TaggedRadiationContact.drive,Matrix.mul_apply,Matrix.conjTranspose_apply,
      fun k => (away n f j hn k).1,fun k => (away n f j hn k).2]
  rw [hx,hy]

theorem harvest (r : Qubit) (t : ℂ) :
    Commute (price fun x : OccupiedNativeInlet.Tagged n => OccupiedNativeInlet.energy x.1)
      (NormedSpace.exp (t • OccupiedNativeInlet.A₁ n f r)) :=
  conserve _ _ (OccupiedNativeInlet.rest f r) t
end Source

#print axioms Source.conserve
#print axioms Source.away
#print axioms Source.relay
#print axioms Source.harvest
end SixBirdsBH.Closure.Smoothness.NarrowStation
