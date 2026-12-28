import SixBirdsBH.Replica.Gravitational.JointRowShares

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

theorem total_mean (u : C) :
    (∫ V, total j (Q u) V ∂joint (Full A R)) = fraction R D u := by
  have hw := whole_mean j (Q u)
  have hi {f : Frames (Full A R) → ℝ} (hf : Continuous f) : Integrable f (joint (Full A R)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [split] at hw
  rw [integral_add (hi (loss_cont j _)) (hi (total_cont j _)),h.match_mass] at hw
  have hd := h.positive
  have hn := h.npos
  rw [eq_sub_of_add_eq' hw]
  by_cases hu : u = v
  · subst u
    rw [h.diagonal,h.at_middle,fraction,show size (R v) = size (Full A R v)-1 by
      rw [h.counts,h.at_middle];ring]
    field_simp
    ring
  · simp_rw [h.off hu]
    rw [integral_zero,sub_zero,h.outside hu,sub_zero,h.counts u,h.outside hu,zero_add,fraction]
    field_simp

theorem single_mean (u : C) (i : R u) :
    (∫ V, entry j (Q u) i V ∂joint (Full A R)) = 1 / D := by
  haveI : Nonempty (R u) := ⟨i⟩
  have hs : 0 < size (R u) := by unfold size;positivity
  have hd := h.positive
  rw [single,h.total_mean,fraction]
  field_simp

end Calibrated

#print axioms Calibrated.total_mean
#print axioms Calibrated.single_mean
end SixBirdsBH.Replica.Gravitational.Joint
