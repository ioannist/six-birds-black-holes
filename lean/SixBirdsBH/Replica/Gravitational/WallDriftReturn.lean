import SixBirdsBH.Replica.Gravitational.WallDriftCells

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}


variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
  {h : ℝ → ℝ} (hh : Measurable h) {B : ℝ} (hk : 0 ≤ K)
  (hp : ∀ L, 0 ≤ L → |h L| ≤ B * exp (K*L))

def torusSpectrum (b₀ : ℝ) (h : ℝ → ℝ) :=
  displaced lam b₀ (torusDrift lam (torusCoeff hl b₀ h))

include hb₀ hh hk hp

theorem coeff_growth : safeGrowth (torusCoeff hl b₀ h) := by
  have he := ((bin_growth hl hh hk hp).1.mul (growth_const (4*diskScale lam)⁻¹)).sub
    (old_growth hl hb₀).1
  simpa only [torusCoeff,div_eq_mul_inv] using he

include bey hΦ hΩ h₁ h₂ in
theorem torus_return :
    ratioLimits hl p (torusSpectrum hl b₀ h) ∧
      ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d, StrictMono (torusSpectrum hl b₀ h d X) := by
  have he := coeff_growth hl hb₀ hh hk hp
  exact ⟨physical_displaced hl bey hb₀ (drift_small hl he) p hΦ hΩ h₁ h₂,
    displaced_ordered hl hb₀ he⟩

#print axioms torusSpectrum
#print axioms coeff_growth
#print axioms torus_return
end SixBirdsBH.Replica.Gravitational.WallInverse
