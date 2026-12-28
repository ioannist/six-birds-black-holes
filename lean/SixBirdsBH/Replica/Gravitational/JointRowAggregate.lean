import SixBirdsBH.Replica.Gravitational.JointRowDeletion
import SixBirdsBH.Replica.Gravitational.JointRowIntensity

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

theorem difference (V : Frames (Full A R)) :
    (∑ u, Z j Q u V)^2 - (∑ u, S j Q u V)^2 ≤ 2*M * loss j (Q v) V := by
  have he : ∑ u, Z j Q u V = loss j (Q v) V + ∑ u, S j Q u V := by
    simp only [Z,S,split,Finset.sum_add_distrib,h.loss_sum]
  have hb : ∑ u, Z j Q u V ≤ M := whole_bound j Q h.row V
  have hn := loss_nn j Q V v
  have ha : ∑ u, S j Q u V ≤ M := by linarith
  rw [sq_sub_sq,he,add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right (by linarith) hn

theorem deletion :
    ∑ u, ∑ w, missing j Q u w ≤ 2*M/D := by
  have hz (u : C) : Continuous (Z j Q u) := whole_cont _ _
  have hs (u : C) : Continuous (S j Q u) := total_cont _ _
  simp only [missing,Finset.sum_sub_distrib,pair_sum hz,pair_sum hs]
  have hi {g : Frames (Full A R) → ℝ} (hg : Continuous g) : Integrable g (joint (Full A R)) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←integral_sub (hi ((continuous_finset_sum _ (fun u _ => hz u)).pow 2))
    (hi ((continuous_finset_sum _ (fun u _ => hs u)).pow 2))]
  refine (integral_mono (hi (by fun_prop))
    ((hi (loss_cont j (Q v))).const_mul (2*M)) (fun V => h.difference V)).trans ?_
  rw [integral_const_mul,h.diagonal]
  have hd := h.positive
  have hn := h.npos
  have hm := h.limit_nn
  field_simp
  nlinarith
end Calibrated

#print axioms Calibrated.difference
#print axioms Calibrated.deletion
end SixBirdsBH.Replica.Gravitational.Joint
