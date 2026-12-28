import SixBirdsBH.Replica.Gravitational.WallGaussianSixSums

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

variable (Q e G Ω χ ψ)

def pairCost (v : C) (j : E v) (u w : C) (i : E u) (k : E w)
    (s : W × Frames E) :=
  filterWeight e (observedPair A G s.1) Ω χ ψ v j u w i k *
    (intensity Q i j s.2 * intensity Q j k s.2)

omit [DecidableEq C] in
theorem cost_integrable (v : C) (j : E v) (u w : C) (i : E u) (k : E w) :
    Integrable (pairCost Q Ω χ ψ e G A v j u w i k) (μ.prod (joint E)) := by
  have ht : Integrable (fun V => intensity Q i j V * intensity Q j k V) (joint E) :=
    (show Continuous (fun V => intensity Q i j V * intensity Q j k V) by
      fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ((((A u v i j).pair_int (A v w j k)).const_mul (G v j u w i k)).mul_const
    (response Ω χ (e u i - e v j) * response Ω ψ (e v j - e w k))).mul_prod ht

omit [DecidableEq C] in
theorem cost_average (v : C) (j : E v) (u w : C) (i : E u) (k : E w) :
    (∫ s, pairCost Q Ω χ ψ e G A v j u w i k s ∂μ.prod (joint E)) =
      filterWeight e (averagedPair A G) Ω χ ψ v j u w i k *
      (∫ V, intensity Q i j V * intensity Q j k V ∂joint E) := by
  unfold pairCost
  rw [integral_prod_mul
    (fun s => filterWeight e (observedPair A G s) Ω χ ψ v j u w i k)
    (fun V => intensity Q i j V * intensity Q j k V)]
  unfold filterWeight physical observedPair averagedPair multiplyPair
  rw [integral_mul_const,integral_const_mul]
  rfl

#print axioms pairCost
#print axioms cost_integrable
#print axioms cost_average
end SixBirdsBH.Replica.Gravitational.WallInverse
