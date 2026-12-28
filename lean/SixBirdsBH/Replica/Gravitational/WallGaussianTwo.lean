import SixBirdsBH.Replica.Gravitational.WallGaussianCollapse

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

def twiceBill (D M B Ω d K r : ℝ) :=
  scaleCost M (B*8705) Ω d K / D + B*(8700*r^2) + K*(B*(8704*r)*(1+M))/D

include hq ha in
/-- Two ordered positive-frequency observations. Keep the physical
cap and weights on each individual triple. Neither new randomness
nor a cross-edge independence law is used. -/
theorem field_twice (hr : 0 ≤ r) :
    |(∫ s, twice (filterWeight e (observedPair A G s.1) Ω χ ψ) Q s.2 / D ∂μ.prod (joint E)) -
      uncorrelated (filterWeight e (linearPair A G) Ω χ ψ) D / D -
      gamma (filterWeight e G Ω χ ψ) Q D / D| ≤ twiceBill D M B Ω d (size C) r := by
  rw [(collapse_twice A Q e G Ω χ ψ).2]
  have h0 := hq.normalized (averaged_window A ha)
  have h1 := averaged_linear hq A ha
  have h2 := div_le_div_of_nonneg_right (averaged_gamma hq A ha hr) hq.positive.le
  have h3 : |gamma (filterWeight e (averagedPair A G) Ω χ ψ) Q D / D -
      gamma (filterWeight e G Ω χ ψ) Q D / D| ≤ size C * (B*(8704*r)*(1+M))/D := by
    rw [←sub_div,abs_div,abs_of_pos hq.positive]
    exact h2
  unfold twiceBill
  dsimp only at h0
  rw [abs_le]
  have t := abs_le.mp h0
  have u := abs_le.mp h1
  have v := abs_le.mp h3
  constructor <;> linarith

#print axioms twiceBill
#print axioms field_twice
end SixBirdsBH.Replica.Gravitational.WallInverse
