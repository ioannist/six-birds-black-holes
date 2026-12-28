import SixBirdsBH.Replica.Gravitational.JointRowAggregate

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

def surplus (u w : C) :=
  fraction (Full A R) D u * fraction (Full A R) D w - fraction R D u * fraction R D w

def price (u w : C) :=
  cross (Q u) (Q w) / (size (Full A R v) * (size (Full A R v) + 1)) +
  fraction (Full A R) D u * fraction (Full A R) D w / (size (Full A R v) + 1)

def defect (u w : C) :=
  |meanPair (S j Q) u w - fraction R D u * fraction R D w|


variable {j Q} (h : Calibrated j Q D M)
include h
namespace Calibrated
theorem surplus_nn (u w : C) : 0 ≤ surplus (A := A) (R := R) (D := D) u w :=
  sub_nonneg.mpr (mul_le_mul (h.rest_le u) (h.rest_le w) (h.rest_nn w) (h.full_nn u))

theorem surplus_sum : (∑ u, ∑ w, surplus (A := A) (R := R) (D := D) u w) ≤ 2/D := by
  simp only [surplus,Finset.sum_sub_distrib,←Finset.mul_sum,h.full_sum,h.rest_sum,←Finset.sum_mul]
  nlinarith [sq_nonneg (1/D),show 2/D = 2*(1/D) by ring]

theorem price_nn (u w : C) : 0 ≤ price (D := D) Q u w := by
  have hn := h.npos
  have hp := h.full_nn u
  have hw := h.full_nn w
  have hc := cross_nn (Q u) (Q w)
  unfold price
  positivity

theorem price_sum (u : C) :
    (∑ w, price (D := D) Q u w) ≤ (1+M) * fraction (Full A R) D u / (size (Full A R v)+1) := by
  simp only [price,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,h.full_sum,mul_one]
  have hn := h.npos
  have hl := (cross_budget h.row (Q u)).trans (mul_le_mul_of_nonneg_left (h.mass_high u) h.limit_nn)
  refine (add_le_add_left (div_le_div_of_nonneg_right hl (by positivity)) _).trans_eq ?_
  field_simp
  ring

end Calibrated

#print axioms Calibrated.surplus_nn
#print axioms Calibrated.surplus_sum
#print axioms Calibrated.price_nn
#print axioms Calibrated.price_sum
end SixBirdsBH.Replica.Gravitational.Joint
