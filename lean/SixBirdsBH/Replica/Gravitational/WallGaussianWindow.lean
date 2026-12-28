import SixBirdsBH.Replica.Gravitational.WallGaussianEdge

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

include ha

omit [Fintype C] [DecidableEq C] [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] in
theorem averaged_window : Window e (averagedPair A G) Ω d (B*8705) χ ψ where
  positive := ha.positive
  diam := ha.diam
  nn := mul_nonneg ha.nn (by norm_num)
  first := ha.first
  second := ha.second
  mesh := ha.mesh
  weight := by
    intro v j u w i k
    unfold averagedPair multiplyPair
    rw [abs_mul]
    exact mul_le_mul (ha.weight _ _ _ _ _ _) (Edge.bounded _ _) (abs_nonneg _) ha.nn

omit [Fintype C] [DecidableEq C] [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] in
theorem response_pair (x y : ℝ) : |response Ω χ x * response Ω ψ y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (response_le ha.positive (ha.first _))
    (abs_nonneg _) (response_le ha.positive (ha.second _))

include hq

theorem averaged_gamma (hr : 0 ≤ r) :
    |gamma (filterWeight e (averagedPair A G) Ω χ ψ) Q D -
      gamma (filterWeight e G Ω χ ψ) Q D| ≤ size C * (B*(8704*r)*(1+M)) := by
  refine connected_shift hq (mul_nonneg ha.nn (by positivity)) ?_
  intro v j u w i k
  unfold filterWeight physical averagedPair multiplyPair
  rw [←sub_mul,← mul_sub_one,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (response_pair ha _ _)).trans
    (mul_le_mul (ha.weight _ _ _ _ _ _) (Edge.close _ _) (abs_nonneg _) ha.nn)

theorem averaged_linear :
    |uncorrelated (filterWeight e (averagedPair A G) Ω χ ψ) D / D -
      uncorrelated (filterWeight e (linearPair A G) Ω χ ψ) D / D| ≤ B*(8700*r^2) := by
  refine uncorrelated_shift hq ?_
  intro v j u w i k
  unfold filterWeight physical averagedPair linearPair multiplyPair
  rw [←sub_mul,← mul_sub,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (response_pair ha _ _)).trans
    (mul_le_mul (ha.weight _ _ _ _ _ _) (Edge.error _ _) (abs_nonneg _) ha.nn)

#print axioms averaged_window
#print axioms response_pair
#print axioms averaged_gamma
#print axioms averaged_linear
end SixBirdsBH.Replica.Gravitational.WallInverse
