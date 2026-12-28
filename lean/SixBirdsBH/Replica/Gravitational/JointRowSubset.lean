import SixBirdsBH.Replica.Gravitational.JointRowDeviation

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

variable {j : A v} {Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ}
variable {M D : ℝ}

variable (h : Calibrated j Q D M)
include h
namespace Calibrated

theorem subset (s : Finset C) :
    (∑ u ∈ s, ∑ w, defect (D := D) j Q u w) ≤
      (1+M) * ((∑ u ∈ s, fraction (Full A R) D u) / (size (Full A R v)+1) + 2/D) := by
  refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum
    (fun w _ => h.comparison u w))).trans ?_
  simp only [Finset.sum_add_distrib]
  have hs := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun u _ _ => Finset.sum_nonneg fun w _ => h.surplus_nn u w)).trans h.surplus_sum
  have hd := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun u _ _ => Finset.sum_nonneg fun w _ => missing_nn j Q u w)).trans h.deletion
  refine (add_le_add (add_le_add (Finset.sum_le_sum (fun u _ => h.price_sum u)) hs) hd).trans_eq ?_
  rw [←Finset.sum_div,←Finset.mul_sum]
  ring

theorem near :
    (∑ w, defect (D := D) j Q v w) ≤ 3*(1+M)/D := by
  classical
  have he := h.subset {v}
  rw [Finset.sum_singleton,Finset.sum_singleton,fraction] at he
  refine he.trans ?_
  have hd := h.positive
  have hn := h.npos
  have hm := h.limit_nn
  field_simp
  nlinarith

theorem everywhere :
    (∑ u, ∑ w, defect (D := D) j Q u w) ≤
      (1+M)*(1/(size (Full A R v)+1)+2/D) := by
  simpa only [h.full_sum] using h.subset Finset.univ

end Calibrated

#print axioms Calibrated.subset
#print axioms Calibrated.near
#print axioms Calibrated.everywhere
end SixBirdsBH.Replica.Gravitational.Joint
