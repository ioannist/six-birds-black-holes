import SixBirdsBH.Replica.Gravitational.WallEndpointBudget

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

theorem GridLimit.same_ae {a : ℝ} {H H' : ∀ d : ℕ, (Fin d → ℝ) → ℝ}
    (h : GridLimit lam H a) (he : ∀ᶠ d : ℕ in atTop, H d =ᵐ[law lam d] H' d) :
    GridLimit lam H' a := by
  refine ⟨h.1.congr' ?_,(h.2.and he).mono fun d hd => hd.1.congr hd.2⟩
  filter_upwards [he] with d hd
  rw [integral_congr_ae hd]

include hl

theorem winding_eq_source {x y : ℝ} (b₀ : ℝ) (X : Fin D → ℝ)
    (hx : |x| ≤ chamber lam) (hy : |y| ≤ chamber lam) :
    wind lam (windingFactor lam b₀) X x y = wind lam (sourceImage lam b₀) X x y := by
  simp only [wind,windTerm,winding_exact hl _ hx hy]

theorem source_grids (b₀ : ℝ) (X Y : Fin D → ℝ) (hy : ∀ i, |Y i| ≤ chamber lam) :
    affineFirst p lam (windingFactor lam b₀) X Y = affineFirst p lam (sourceImage lam b₀) X Y ∧
    affineSecond p lam (windingFactor lam b₀) X Y = affineSecond p lam (sourceImage lam b₀) X Y := by
  simp only [affineFirst,affineSecond,winding_eq_source hl b₀ X (hy _) (hy _),and_self]

include hΦ hΩ h₁ h₂ hb₀ hv bey in
theorem winding_return :
    affineLimits hl p (sourceImage lam b₀) (displaced lam b₀ vD) := by
  obtain ⟨P,hP⟩ := native_winding_control hl hb₀
  obtain ⟨h,k⟩ := affine_limits hl p hΦ hΩ h₁ h₂ bey hb₀ hv
    (chamber_large hl) (chamber_fits lam) hP
  have he := displaced_fits hl hb₀ hv (chamber_large hl)
  exact ⟨h.same_ae (he.mono fun _ hd => hd.mono fun X hx => (source_grids hl p b₀ X _ hx).1),
    k.same_ae (he.mono fun _ hd => hd.mono fun X hx => (source_grids hl p b₀ X _ hx).2)⟩

#print axioms GridLimit.same_ae
#print axioms winding_eq_source
#print axioms source_grids
#print axioms winding_return
end SixBirdsBH.Replica.Gravitational.WallInverse
