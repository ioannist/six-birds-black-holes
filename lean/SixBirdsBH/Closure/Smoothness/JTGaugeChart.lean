import SixBirdsBH.Closure.Smoothness.JTStripDecoder

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open SixBirdsBH.Instruments
abbrev Parities (J : Type) := J → Qubit

namespace Gauge
variable (a : F → Parities J) (b : R → Parities J)
  {T : Type} [Fintype T] [DecidableEq T] (c : T → Parities J)

/-- The last physical mode of each cluster is its reference.
a is the vector of data occupation parities. The abstract spectators
p are the TOTAL parities, including the reference occupations. -/
def place : F × Parities J ≃ F × Parities J where
  toFun x := (x.1, x.2 + a x.1)
  invFun x := (x.1, x.2 - a x.1)
  left_inv x := by simp
  right_inv x := by simp

def sign (x : F × Parities J) : ℂ :=
  ∏ j : J, if a x.1 j = 1 ∧ x.2 j = 0 then (-1:ℂ) else 1

theorem modulus (x : F × Parities J) : (starRingEnd ℂ) (sign a x) * sign a x = 1 := by
  unfold sign
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> simp

def columns : Mat (F × Parities J) :=
  fun i j => if i = place a j then sign a j else 0

theorem unit :
    (columns a)ᴴ * columns a = 1 ∧ columns a * (columns a)ᴴ = 1 := by
  have hh : (columns a)ᴴ * columns a = 1 := by
    ext x y
    simp [columns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      apply_ite,ite_mul,mul_ite]
    by_cases h : x = y
    · subst y; simp [modulus]
    · simp [h, Ne.symm h]
  exact ⟨hh,mul_eq_one_comm.mp hh⟩

/-- Each column lies in the correct *physical* total parity sector. -/
theorem total (x y : F × Parities J) (h : columns a y x ≠ 0) :
    y.2 - a y.1 = x.2 := by
  have hx : y = place a x := by by_contra hn; exact h (if_neg hn)
  simp [hx,place]

def encode (X : CMatrix R F) : CMatrix (R × Parities J) (F × Parities J) :=
  columns b * (X ⊗ₖ (1 : Mat (Parities J))) * (columns a)ᴴ

theorem compose (X : CMatrix R F) (Y : CMatrix T R) :
    encode b c Y * encode a b X = encode a c (Y * X) := by
  have hh := Matrix.mul_kronecker_mul Y X (1 : Mat (Parities J)) (1 : Mat (Parities J))
  rw [Matrix.one_mul] at hh
  unfold encode
  rw [hh]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (columns b)ᴴ (columns b),
    (unit b).1,Matrix.one_mul]

theorem reverse (X : CMatrix R F) :
    (encode a b X)ᴴ = encode b a Xᴴ := by
  simp [encode,Matrix.conjTranspose_kronecker,Matrix.mul_assoc]

theorem identity : encode a a 1 = 1 := by
  simp only [encode,Matrix.one_kronecker_one,Matrix.mul_one,(unit a).2]

theorem sums {I : Type} [Fintype I] (X : I → CMatrix R F) :
    ∑ i, encode a b (X i) = encode a b (∑ i, X i) := by
  have hh : ∑ i, X i ⊗ₖ (1 : Mat (Parities J)) =
      (∑ i, X i) ⊗ₖ (1 : Mat (Parities J)) := by
    ext ⟨x,p⟩ ⟨y,q⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  simp only [encode,← Matrix.sum_mul,← Matrix.mul_sum,hh]

theorem conserving (X : CMatrix R F) (x : R × Parities J) (y : F × Parities J)
    (h : encode a b X x y ≠ 0) : x.2 - b x.1 = y.2 - a y.1 := by
  by_contra bad
  apply h
  unfold encode
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hx : columns b x i = 0
  · simp [hx]
  by_cases hy : columns a y j = 0
  · simp [Matrix.conjTranspose_apply,hy]
  have hij : i.2 ≠ j.2 := by rwa [total b i x hx,total a j y hy] at bad
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,hij]

end Gauge

#print axioms Gauge.place
#print axioms Gauge.sign
#print axioms Gauge.modulus
#print axioms Gauge.columns
#print axioms Gauge.unit
#print axioms Gauge.total
#print axioms Gauge.encode
#print axioms Gauge.compose
#print axioms Gauge.reverse
#print axioms Gauge.identity
#print axioms Gauge.sums
#print axioms Gauge.conserving
end SixBirdsBH.Closure.Smoothness.JTCollector
