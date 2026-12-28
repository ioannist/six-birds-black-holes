import SixBirdsBH.Replica.Gravitational.WallWeightsUniform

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

def chartEnergy (lam : ℝ) (u : C) (i : E u) :=
  energy p lam (Y (σ ⟨u,i⟩))

def chartSingle (lam : ℝ) (u v : C) (i : E u) (j : E v) :=
  incoming p lam (Y (σ ⟨v,j⟩)) (Y (σ ⟨u,i⟩)) * (sample Y (thermal p lam))⁻¹

def chartBare (lam : ℝ) (v : C) (j : E v) (u w : C) (i : E u) (k : E w) :=
  firstBare p lam (Y (σ ⟨u,i⟩)) (Y (σ ⟨v,j⟩)) *
    secondBare p lam (Y (σ ⟨v,j⟩)) (Y (σ ⟨w,k⟩)) * (sample Y (thermal p lam))⁻¹

def chartTriple (lam : ℝ) :=
  filterWeight (chartEnergy Y p σ lam) (chartBare Y p σ lam) p.Ω (fun _ => 1) (fun _ => 1)

theorem triple_weight (lam : ℝ) (v : C) (j : E v) (u w : C) (i : E u) (k : E w) :
    chartTriple Y p σ lam v j u w i k =
    incoming p lam (Y (σ ⟨v,j⟩)) (Y (σ ⟨u,i⟩)) *
      outgoing p lam (Y (σ ⟨v,j⟩)) (Y (σ ⟨w,k⟩)) * (sample Y (thermal p lam))⁻¹ := by
  rw [incoming_factor,outgoing_factor]
  unfold chartTriple filterWeight physical chartBare chartEnergy
  ring

theorem single_diagonal (lam : ℝ) (v : C) (j : E v) :
    chartSingle Y p σ lam v v j j = 0 := by
  rw [chartSingle,incoming_factor,Joint.none (sub_nonpos.mpr le_rfl),mul_zero,zero_mul]

#print axioms chartEnergy
#print axioms chartSingle
#print axioms chartBare
#print axioms chartTriple
#print axioms triple_weight
#print axioms single_diagonal
end SixBirdsBH.Replica.Gravitational.WallInverse
