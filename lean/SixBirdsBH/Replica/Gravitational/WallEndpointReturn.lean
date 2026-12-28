import SixBirdsBH.Replica.Gravitational.WallEndpointIdentity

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

variable {b₀ : ℝ} (hb₀ : 0 < b₀)
variable (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
  (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
variable {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)

open ProbabilityTheory
variable {M : Type*} [MeasurableSpace M] (w : Kernel ℝ M) (l : M → ℕ → ℝ)
  (hm : Measurable l) (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
  (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))

include hl hb₀

theorem winding_radius :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ d : ℕ, ∀ X : Fin d → ℝ, ∀ x, |x| ≤ chamber lam →
      ∀ y, |y| ≤ chamber lam → |wind lam (sourceImage lam b₀) X x y| ≤ grain d S := by
  obtain ⟨P,hP⟩ := native_winding_control hl hb₀
  refine ⟨max 1 (windPrice lam P),le_max_left _ _,?_⟩
  intro d X x hx y hy
  rw [←winding_eq_source hl b₀ X hx hy]
  exact (hP.size hl hx hy X).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (by unfold bohrLatentScale;positivity))

include hm bey hvol hg hΦ hΩ h₁ h₂ in
theorem geometric_winding :
    affineLimits hl p (sourceImage lam b₀) (torusSpectrum hl b₀ (wpProfile w l b₀)) ∧
      ∀ᶠ d : ℕ in atTop, ∀ᵐ X ∂law lam d,
        StrictMono (torusSpectrum hl b₀ (wpProfile w l b₀) d X) ∧
        ∀ i, |torusSpectrum hl b₀ (wpProfile w l b₀) d X i| ≤ chamber lam := by
  have he := coeff_growth hl hb₀ (wp_meas hb₀ w l hm hg)
    (add_nonneg (packing_pos hb₀).le (by norm_num : (0:ℝ) ≤ 3)) (wp_price hb₀ w l hvol hg)
  have ht := drift_small hl he
  refine ⟨winding_return hl bey hb₀ p hΦ hΩ h₁ h₂ ht,?_⟩
  exact ((displaced_ordered hl hb₀ he).and
    (displaced_fits hl hb₀ ht (chamber_large hl))).mono fun _ h => h.1.and h.2

#print axioms winding_radius
#print axioms geometric_winding
end SixBirdsBH.Replica.Gravitational.WallInverse
