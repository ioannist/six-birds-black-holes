import SixBirdsBH.Replica.Gravitational.WallGaussianProduct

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

variable (A : Panel E μ D r) (ha : Window e G Ω d B χ ψ)

omit [DecidableEq C] in
theorem collapse_twice (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)
    (e : ∀ u, E u → ℝ) (G : ∀ v, E v → ∀ u w, E u → E w → ℝ)
    (Ω : ℝ) (χ ψ : ℝ → ℝ) :
    Integrable (fun s : W × Frames E =>
      twice (filterWeight e (observedPair A G s.1) Ω χ ψ) Q s.2 / D) (μ.prod (joint E)) ∧
    (∫ s, twice (filterWeight e (observedPair A G s.1) Ω χ ψ) Q s.2 / D ∂μ.prod (joint E)) =
      (∫ V, twice (filterWeight e (averagedPair A G) Ω χ ψ) Q V / D ∂joint E) := by
  have t := six_sums _ (cost_integrable Q Ω χ ψ e G A)
  refine ⟨t.1.div_const D,?_⟩
  rw [integral_div,integral_div]
  refine congrArg (· / D) (t.2.trans ?_)
  simp only [cost_average]
  unfold twice
  simp (disch := (intro t; fun_prop)) only [integrate,integral_const_mul]

#print axioms collapse_twice
end SixBirdsBH.Replica.Gravitational.WallInverse
