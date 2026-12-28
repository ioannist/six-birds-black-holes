import SixBirdsBH.Replica.Gravitational.WallGaussianWindow

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint Matrix SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator

local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance {I : Type*} [Fintype I] [DecidableEq I] :
    IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar

variable {C : Type*} [Fintype C]
variable {E : C → Type*} [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)]
variable [DecidableEq C] {D M : ℝ} {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ}
variable {d B Ω : ℝ} {χ ψ : ℝ → ℝ}
variable {e : ∀ u, E u → ℝ} {G F : ∀ v, E v → ∀ u w, E u → E w → ℝ}
variable (hq : Core Q D M)

open scoped NNReal
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {r : ℝ}

variable (T : ∀ v, E v → ∀ u w, E u → E w → W → ℝ)

omit [DecidableEq C] [∀ u, DecidableEq (E u)] [IsProbabilityMeasure μ] in
theorem six_sums (h : ∀ v j u w i k, Integrable (T v j u w i k) μ) :
    Integrable (fun s => ∑ v, ∑ j, ∑ u, ∑ w, ∑ i, ∑ k, T v j u w i k s) μ ∧
    (∫ s, ∑ v, ∑ j, ∑ u, ∑ w, ∑ i, ∑ k, T v j u w i k s ∂μ) =
      ∑ v, ∑ j, ∑ u, ∑ w, ∑ i, ∑ k, ∫ s, T v j u w i k s ∂μ := by
  constructor
  · iterate 6
      refine integrable_finset_sum _ (fun _ _ => ?_)
    apply h
  · iterate 5
      rw [integral_finset_sum _ (by
        intro _ _
        repeat' first | apply h | refine integrable_finset_sum _ (fun _ _ => ?_))]
      refine Finset.sum_congr rfl fun _ _ => ?_
    exact integral_finset_sum _ (fun _ _ => h _ _ _ _ _ _)

#print axioms six_sums
end SixBirdsBH.Replica.Gravitational.WallInverse
