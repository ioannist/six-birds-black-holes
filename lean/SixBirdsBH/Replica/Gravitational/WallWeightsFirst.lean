import SixBirdsBH.Replica.Gravitational.WallWeightsLevels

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

theorem capped_first (z w a : ℝ) (hd : 0 < d) :
    z * ((d:ℝ)⁻¹ * w)⁻¹ * a * (1/(d:ℝ)) / d = (d:ℝ)⁻¹ * (z*a) / w := by
  rw [_root_.mul_inv_rev,inv_inv]
  field_simp
  <;> ring

theorem affine_first_chart :
    oneAffine (nativePanel hl h₀ h X Y hY σ) (chartSingle Y p σ lam) / (d:ℝ) =
    affineFirst p lam (sourceImage lam b₀) X Y := by
  let f (i j : Fin d) := incoming p lam (Y j) (Y i) *
    (1+2*wind lam (sourceImage lam b₀) X (Y i) (Y j))
  change _ = (d:ℝ)⁻¹ * (∑ j, ∑ i, f i j) / ∑ i, thermal p lam (Y i)
  rw [Finset.sum_comm (f := fun j i => f i j),←cell_edges σ f]
  simp only [oneAffine,Finset.mul_sum,Finset.sum_div]
  iterate 4
    refine Finset.sum_congr rfl fun _ _ => ?_
  rw [chartSingle,panel_wind,sample]
  exact capped_first _ _ _ h.dim

#print axioms capped_first
#print axioms affine_first_chart
end SixBirdsBH.Replica.Gravitational.WallInverse
