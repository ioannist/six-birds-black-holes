import SixBirdsBH.Replica.Gravitational.WallWeightsFirst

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

theorem capped_second (z w a : ℝ) (hd : 0 < d) :
    z * ((d:ℝ)⁻¹ * w)⁻¹ * a * (1/(d:ℝ)^2) / d = (d:ℝ)⁻¹^2 * (z*a) / w := by
  rw [_root_.mul_inv_rev,inv_inv]
  field_simp
  <;> ring

def windProduct (lam b₀ : ℝ) (j i k : Fin d) :=
  1+2*wind lam (sourceImage lam b₀) X (Y i) (Y j) +
    2*wind lam (sourceImage lam b₀) X (Y j) (Y k)

theorem weighted_triple (v : C) (j : E v) (u w : C) (i : E u) (k : E w) :
    filterWeight (chartEnergy Y p σ lam)
      (linearPair (nativePanel hl h₀ h X Y hY σ) (chartBare Y p σ lam)) p.Ω
      (fun _ => 1) (fun _ => 1) v j u w i k =
      chartTriple Y p σ lam v j u w i k *
        windProduct X Y lam b₀ (σ ⟨v,j⟩) (σ ⟨u,i⟩) (σ ⟨w,k⟩) := by
  unfold chartTriple filterWeight physical linearPair multiplyPair Edge.affine windProduct
  rw [panel_wind,panel_wind]
  ring

theorem affine_second_chart :
    uncorrelated (filterWeight (chartEnergy Y p σ lam)
      (linearPair (nativePanel hl h₀ h X Y hY σ) (chartBare Y p σ lam)) p.Ω
      (fun _ => 1) (fun _ => 1)) d / (d:ℝ) =
    affineSecond p lam (sourceImage lam b₀) X Y := by
  let f (j i k : Fin d) :=
    incoming p lam (Y j) (Y i) * outgoing p lam (Y j) (Y k) * windProduct X Y lam b₀ j i k
  change _ = (d:ℝ)⁻¹^2 * (∑ j, ∑ i, ∑ k, f j i k) / ∑ i, thermal p lam (Y i)
  rw [←cell_paths σ f]
  simp only [uncorrelated,Finset.mul_sum,Finset.sum_div]
  iterate 6
    refine Finset.sum_congr rfl fun _ _ => ?_
  rw [weighted_triple,triple_weight,sample]
  exact capped_second _ _ _ h.dim

#print axioms capped_second
#print axioms windProduct
#print axioms weighted_triple
#print axioms affine_second_chart
end SixBirdsBH.Replica.Gravitational.WallInverse
