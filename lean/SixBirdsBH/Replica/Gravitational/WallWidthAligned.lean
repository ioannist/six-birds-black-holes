import SixBirdsBH.Replica.Gravitational.WallWidthAll

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

variable (hm : 0 < m) (hf : ∀ x, |x| ≤ bohrRawRadius lam → m ≤ bohrRawQProfile lam x)
variable (hx : |x| ≤ bohrRawRadius lam) (hy : |y| ≤ bohrRawRadius lam)

variable {j : ℕ} {u v : Fin d}
variable {C : Type*} {E : C → Type*} {σ : (Σ k, E k) ≃ Fin d}

variable (p : Tags) (hΦ : 0 < p.Φ) (hd : 0 < d)
variable {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)

variable (hY : ∀ i, |Y i| ≤ chamber lam) (hσ : Aligned σ j)

theorem Aligned.mesh (hσ : Aligned σ j) (h : WidthOn lam p Y L) (hj : 0 < j) (hjd : j ≤ d)
    (k : C) (i r : E k) :
    chartEnergy Y p σ lam k i - chartEnergy Y p σ lam k r ≤ Joint.diameter L j d :=
  h j hj hjd _ _ (hσ k i r)

def totalSpan (lam : ℝ) := unitDrop p lam * (2*chamber lam)

include hl hΦ

theorem span_nn : 0 ≤ totalSpan p lam :=
  mul_nonneg (drop_pos hl p hΦ).le (by linarith [chamber_positive hl])

include hY in
theorem chamber_mesh (σ : (Σ k, E k) ≃ Fin d) (k : C) (i r : E k) :
    chartEnergy Y p σ lam k i - chartEnergy Y p σ lam k r ≤ totalSpan p lam := by
  rw [chartEnergy,chartEnergy,drop_eq]
  refine mul_le_mul_of_nonneg_left ?_ (drop_pos hl p hΦ).le
  linarith [(abs_le.mp (hY (σ ⟨k,i⟩))).1,(abs_le.mp (hY (σ ⟨k,r⟩))).2]

#print axioms Aligned.mesh
#print axioms totalSpan
#print axioms span_nn
#print axioms chamber_mesh
end SixBirdsBH.Replica.Gravitational.WallInverse
