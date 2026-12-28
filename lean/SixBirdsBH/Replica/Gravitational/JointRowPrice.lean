import SixBirdsBH.Replica.Gravitational.JointRowCorrection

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

omit [∀ u, DecidableEq (A u)] [∀ u, DecidableEq (R u)] in
theorem nbound : size (Full A R v) ≤ D := by
  rw [←h.count]
  exact Finset.single_le_sum (f := fun u => size (Full A R u))
    (fun _ _ => by unfold size;positivity) (Finset.mem_univ _)

theorem extra_sum :
    ∑ u, extra j Q D u ≤ 4*(1+M)/size (Full A R v) := by
  have hd := h.positive
  have hn := h.npos
  have hm := h.limit_nn
  have ha : ∑ u, defect (D := D) j Q u u ≤
      ∑ u, ∑ w, defect (D := D) j Q u w :=
    Finset.sum_le_sum fun u _ => Finset.single_le_sum (f := fun w => defect (D := D) j Q u w)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have he : ∑ u, size (R u) / D^2 ≤ 1/D := by
    have hh := h.rest_sum
    simp only [fraction,←Finset.sum_div] at hh
    rw [←Finset.sum_div,sq,←div_div,hh]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hd.le
  rw [show (∑ u, extra j Q D u) =
    (∑ u, defect (D := D) j Q u u) + ∑ u, size (R u)/D^2 by simp [extra,Finset.sum_add_distrib]]
  refine (add_le_add (ha.trans h.everywhere) he).trans ?_
  have h₁ := one_div_le_one_div_of_le hn h.nbound
  have h₂ := one_div_le_one_div_of_le hn (le_add_of_nonneg_right zero_le_one)
  have h₃ : 2/D = 2*(1/D) := by ring
  rw [h₃]
  calc
    _ ≤ (1+M)*(1/size (Full A R v)+2*(1/size (Full A R v)))+(1+M)*(1/size (Full A R v)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ (by linarith)) (by positivity))
        (h₁.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by ring

end Calibrated

#print axioms Calibrated.nbound
#print axioms Calibrated.extra_sum
end SixBirdsBH.Replica.Gravitational.Joint
