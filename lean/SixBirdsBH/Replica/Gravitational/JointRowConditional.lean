import SixBirdsBH.Replica.Gravitational.JointRowRates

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

variable [DecidableEq C] {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ}

variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G : ∀ v, E v → ∀ u w, E u → E w → ℝ}

variable (F : ∀ v, E v → ∀ u w, E u → E w → ℝ)

theorem Core.coefficient (h : Core Q D M) (a : Window e G Ω d B χ ψ) :
    let F := filterWeight e G Ω χ ψ
    |(∫ V, twice F Q V ∂joint E) - uncorrelated F D - gamma F Q D| ≤
      scaleCost M B Ω d (size C) := by
  dsimp only
  rw [integrate_twice,gamma_eq]
  simp only [←Finset.sum_sub_distrib]
  refine le_trans ?_ (h.coefficient_scaleCost a)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  exact Finset.abs_sum_le_sum_abs _ _

/-- At the source's physical Z/D normalization. The bound is on the
coefficient itself, before taking any spectral cell approximation. -/
theorem Core.normalized (h : Core Q D M) (a : Window e G Ω d B χ ψ) :
    let F := filterWeight e G Ω χ ψ
    |(∫ V, twice F Q V / D ∂joint E) - uncorrelated F D / D - gamma F Q D / D| ≤
      scaleCost M B Ω d (size C) / D := by
  dsimp only
  rw [integral_div,←sub_div,←sub_div,abs_div,abs_of_pos h.positive]
  exact div_le_div_of_nonneg_right (h.coefficient a) h.positive.le

#print axioms Core.coefficient
#print axioms Core.normalized
end SixBirdsBH.Replica.Gravitational.Joint
