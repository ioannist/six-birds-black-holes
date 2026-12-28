import SixBirdsBH.Replica.Gravitational.WallWeightsSecond

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint BohrThermalEmissionContinuumReturn
variable {lam b₀ B R x y z S K A L m : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} (X Y : Fin d → ℝ)
variable (p : Tags) (hΩ : 0 < p.Ω) (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
variable {χ : ℝ → ℝ}

variable {C : Type*} {E : C → Type*} (σ : (Σ u, E u) ≃ Fin d)
variable {δ : ℝ} (hd : 0 < d) (hY : ∀ i, |Y i| ≤ chamber lam)

variable [Fintype C] [∀ u, Fintype (E u)]

variable {P : ℕ → ℝ → ℝ → ℝ} (h : PairBudget hl b₀ P S d)

open Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable [DecidableEq C] [∀ u, DecidableEq (E u)]
variable {M : ℝ} (Q : Matrix (Σ u, E u) (Σ u, E u) ℂ)

def weightedFirst :=
  let Z := nativePanel hl h₀ h X Y hY σ
  ∫ s, oneGrid Z (chartSingle Y p σ lam) Q s / (d:ℝ)
    ∂(iid (Fin d × Fin d)).prod (joint E)

def weightedSecond :=
  let Z := nativePanel hl h₀ h X Y hY σ
  ∫ s, Joint.twice (filterWeight (chartEnergy Y p σ lam)
    (observedPair Z (chartBare Y p σ lam) s.1) p.Ω
    (fun _ => 1) (fun _ => 1)) Q s.2 / (d:ℝ) ∂(iid (Fin d × Fin d)).prod (joint E)

def weightedTrace (lam : ℝ) :=
  Joint.gamma (chartTriple Y p σ lam) Q d

include hΩ in
theorem conditional_tag_bounds (hS : 0 ≤ S) (hq : Core Q d M)
    (hb : BareBound lam p A L m) (hδ : 0 ≤ δ)
    (hm : ∀ u i k, chartEnergy Y p σ lam u i - chartEnergy Y p σ lam u k ≤ δ) :
    |weightedFirst hl h₀ X Y p σ hY h Q -
      affineFirst p lam (sourceImage lam b₀) X Y| ≤ billing A L m * (100*grain d S^2) ∧
    |weightedSecond hl h₀ X Y p σ hY h Q -
      affineSecond p lam (sourceImage lam b₀) X Y - weightedTrace Y p σ Q lam / (d:ℝ)| ≤
        twiceBill d M (billing A L m) p.Ω δ (size C) (grain d S) := by
  have he := native_fields hl h₀ h X Y hY σ hS hq (chartSingle Y p σ lam)
    (single_price Y p hΩ σ h.dim hY hb) (single_diagonal Y p σ lam)
    (price_window Y p hΩ σ h.dim hY hb hδ hm)
  dsimp only at he
  rw [affine_first_chart,affine_second_chart] at he
  exact he.2.2

#print axioms weightedFirst
#print axioms weightedSecond
#print axioms weightedTrace
#print axioms conditional_tag_bounds
end SixBirdsBH.Replica.Gravitational.WallInverse
