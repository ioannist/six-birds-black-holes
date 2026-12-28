import SixBirdsBH.Replica.Gravitational.JointRowPrice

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

variable [DecidableEq C] {F : ∀ u w, R u → R w → ℝ} {r b : ℝ}

theorem bill (hs : Small v F r b) :
    ∑ u, ∑ w, |err j Q F D u w| ≤
      6 * (1+M) * r / D + 4*(1+M)*b / size (Full A R v) := by
  refine (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum
    (fun w _ => h.err_le hs u w))).trans ?_
  have hs₁ := mul_le_mul_of_nonneg_left h.near hs.nn
  have hs₂ := mul_le_mul_of_nonneg_left h.extra_sum hs.nn2
  have row (u : C) : (∑ w, if u=v then r*defect (D := D) j Q v w else 0) =
      if u=v then ∑ w, r*defect (D := D) j Q v w else 0 := by
    by_cases hu : u=v <;> simp [hu]
  simp only [Finset.sum_add_distrib,row,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [←Finset.mul_sum]
  exact (add_le_add (add_le_add hs₁ hs₁) hs₂).trans_eq (by ring)
end Calibrated

#print axioms Calibrated.bill
end SixBirdsBH.Replica.Gravitational.Joint
