import SixBirdsBH.Replica.Gravitational.JointRowCalibration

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

theorem full_nn (u : C) : 0 ≤ fraction (Full A R) D u := by
  have := h.positive
  unfold fraction size;positivity

theorem rest_nn (u : C) : 0 ≤ fraction R D u := by
  have := h.positive
  unfold fraction size;positivity

theorem rest_le (u : C) : fraction R D u ≤ fraction (Full A R) D u := by
  unfold fraction
  rw [h.counts]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by unfold size;positivity)) h.positive.le

theorem mass_low (u : C) : size (Full A R v) * fraction R D u ≤ mass (Q u) := by
  rw [h.match_mass,fraction,←mul_div_assoc,h.counts u]
  apply div_le_div_of_nonneg_right _ h.positive.le
  nlinarith [mul_le_mul_of_nonneg_right h.interior (by unfold size;positivity : 0 ≤ size (A u))]

theorem mass_high (u : C) : mass (Q u) ≤ size (Full A R v) * fraction (Full A R) D u := by
  rw [h.match_mass,fraction,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by unfold size; positivity)) h.positive.le

theorem diagonal :
    (∫ V, loss j (Q v) V ∂joint (Full A R)) =
       (size (Full A R v) - 1) / (D * size (Full A R v)) := by
  haveI := h.own
  rw [own_loss j _ h.middle,h.match_mass,h.at_middle]
  have := h.positive
  have := h.npos
  field_simp
  ring

theorem off (hu : u ≠ v) (V : Frames (Full A R)) : loss j (Q u) V = 0 := by
  haveI := h.away u hu
  simp [loss]

theorem loss_sum (V : Frames (Full A R)) : ∑ u, loss j (Q u) V = loss j (Q v) V :=
  Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun _ _ hn => h.off hn V)

end Calibrated

#print axioms Calibrated.full_nn
#print axioms Calibrated.rest_nn
#print axioms Calibrated.rest_le
#print axioms Calibrated.mass_low
#print axioms Calibrated.mass_high
#print axioms Calibrated.diagonal
#print axioms Calibrated.off
#print axioms Calibrated.loss_sum
end SixBirdsBH.Replica.Gravitational.Joint
