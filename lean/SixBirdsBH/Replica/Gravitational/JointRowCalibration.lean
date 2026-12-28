import SixBirdsBH.Replica.Gravitational.JointRowBounds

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

variable (j : A v) {Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ}
variable {M D : ℝ}

def fraction (E : C → Type*) [∀ u, Fintype (E u)] (D : ℝ) (u : C) := size (E u) / D

/-- Exact conditional data at a fixed middle level. The point j lives
in the protected coordinate of block v. Other blocks have no such slot. -/
structure Calibrated (j : A v) (Q : ∀ u, Matrix (Full A R v) (Full A R u) ℂ) (D M : ℝ) : Prop where
  own : Subsingleton (A v)
  away : ∀ u, u ≠ v → IsEmpty (A u)
  count : ∑ u, size (Full A R u) = D
  positive : 0 < D
  limit_nn : 0 ≤ M
  row : budget Q M
  middle : (Q v).trace = 0
  match_mass : ∀ u, mass (Q u) = (size (Full A R v) * size (Full A R u) - size (A u)) / D

variable {j : A v} (h : Calibrated j Q D M)
include h
namespace Calibrated

theorem at_middle : size (A v) = 1 := by
  letI : Unique (A v) := ⟨⟨j⟩,fun x => h.own.allEq x j⟩
  simp [size]

theorem outside (hu : u ≠ v) : size (A u) = 0 := by
  letI := h.away u hu
  simp [size]

theorem counts (u : C) : size (Full A R u) = size (A u) + size (R u) := by
  simp [size,Full]

theorem interior : 1 ≤ size (Full A R v) := by
  rw [h.counts,h.at_middle]
  exact le_add_of_nonneg_right (by unfold size;positivity)

theorem npos : 0 < size (Full A R v) := lt_of_lt_of_le zero_lt_one h.interior

theorem full_sum : ∑ u, fraction (Full A R) D u = 1 := by
  unfold fraction
  rw [←Finset.sum_div,h.count,div_self h.positive.ne']

theorem rest_sum : ∑ u, fraction R D u = 1 - 1/D := by
  have ha : ∑ u, size (A u) = 1 := by
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)
      (fun i _ hi => h.outside hi),h.at_middle]
  have hh := h.count
  simp_rw [h.counts] at hh
  rw [Finset.sum_add_distrib,ha] at hh
  unfold fraction
  rw [←Finset.sum_div,show ∑ u, size (R u) = D-1 by linarith,sub_div,div_self h.positive.ne']

end Calibrated

#print axioms Calibrated.at_middle
#print axioms Calibrated.outside
#print axioms Calibrated.counts
#print axioms Calibrated.interior
#print axioms Calibrated.npos
#print axioms Calibrated.full_sum
#print axioms Calibrated.rest_sum
end SixBirdsBH.Replica.Gravitational.Joint
