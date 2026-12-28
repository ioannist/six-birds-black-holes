import SixBirdsBH.Replica.Gravitational.WallWeightsWindow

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

theorem cell_total (F : Fin d → ℝ) :
    (∑ u, ∑ i, F (σ ⟨u,i⟩)) = ∑ i, F i := by
  rw [←Equiv.sum_comp σ F,Fintype.sum_sigma]

theorem cell_edges (F : Fin d → Fin d → ℝ) :
    (∑ u, ∑ v, ∑ i, ∑ j, F (σ ⟨u,i⟩) (σ ⟨v,j⟩)) =
      ∑ i, ∑ j, F i j := by
  rw [←cell_total σ (fun i => ∑ j, F i j)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => cell_total σ (F (σ ⟨u,i⟩))

theorem cell_paths (F : Fin d → Fin d → Fin d → ℝ) :
    (∑ v, ∑ j, ∑ u, ∑ w, ∑ i, ∑ k, F (σ ⟨v,j⟩) (σ ⟨u,i⟩) (σ ⟨w,k⟩)) =
      ∑ j, ∑ i, ∑ k, F j i k := by
  rw [←cell_total σ (fun j => ∑ i, ∑ k, F j i k)]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ =>
    cell_edges σ (F (σ ⟨v,j⟩))

#print axioms cell_total
#print axioms cell_edges
#print axioms cell_paths
end SixBirdsBH.Replica.Gravitational.WallInverse
