import SixBirdsBH.Replica.Gravitational.JointRowTag

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {C : Type*} [Fintype C]
variable {E A R : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
  [∀ u, Fintype (A u)] [∀ u, DecidableEq (A u)]
  [∀ u, Fintype (R u)] [∀ u, DecidableEq (R u)]
variable {u v w : C}

variable (j : A v) (Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ)
variable {M D : ℝ}

variable (F : ∀ u w, R u → R w → ℝ)
variable {r b : ℝ}

theorem difference_div {x y d : ℝ} (hy : 0 < y) :
    x / y - 1 / d^2 = (x - y / d^2)/y := by
  rw [sub_div,div_right_comm _ (d^2),div_self hy.ne']

theorem separated_bound (hne : u ≠ w)
    (hf : ∀ i k, |F u w i k| ≤ r) (hr : 0 ≤ r) :
    |tagged j Q F D u w| ≤ r * defect (D := D) j Q u w := by
  have he : tagged j Q F D u w =
      ∑ i, ∑ k, F u w i k * ((meanPair (S j Q) u w -
        fraction R D u * fraction R D w) / (size (R u) * size (R w))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    haveI : Nonempty (R u) := ⟨i⟩
    haveI : Nonempty (R w) := ⟨k⟩
    rw [separate j (Q u) (Q w) i k hne,difference_div (by unfold size;positivity),
      fraction,fraction,div_mul_div_comm,←sq]
  rw [he]
  exact weight_bound _ hf hr _ (by unfold size;positivity) le_rfl _

theorem repeated_bound (hz : ∀ i, F u u i i = 0)
    (hf : ∀ i k, |F u u i k| ≤ r) (hr : 0 ≤ r) :
    |tagged j Q F D u u| ≤ r * (defect (D := D) j Q u u + size (R u)/D^2) := by
  let c := size (R u) * (size (R u) + 1)
  have he : tagged j Q F D u u =
      ∑ i, ∑ k, F u u i k * ((meanPair (S j Q) u u - c / D^2)/c) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : i=k
    · subst k;rw [hz,zero_mul,zero_mul]
    haveI : Nonempty (R u) := ⟨i⟩
    rw [repeated j (Q u) i k h,difference_div (by unfold size;positivity)]
  rw [he]
  refine (weight_bound _ hf hr c (by unfold c size;positivity)
    (by unfold c; nlinarith [show 0 ≤ size (R u) by unfold size;positivity]) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ hr
  have hx : c/D^2 = fraction R D u * fraction R D u + size (R u)/D^2 := by
    unfold c fraction;ring
  rw [hx,← sub_sub]
  have hnn : 0 ≤ size (R u)/D^2 := by unfold size; positivity
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hnn];rfl)

#print axioms difference_div
#print axioms separated_bound
#print axioms repeated_bound
end SixBirdsBH.Replica.Gravitational.Joint
