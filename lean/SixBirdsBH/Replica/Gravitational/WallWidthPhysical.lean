import SixBirdsBH.Replica.Gravitational.WallWidthPosterior
import SixBirdsBH.Replica.Gravitational.WallEndpointReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
open BohrBeyRigidity Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

theorem physical_width_return {lam b₀ c M : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    (P : ℕ → ℝ → ℝ → ℝ) (hPm : ∀ n, Measurable (Function.uncurry (P n)))
    (hP : PairGrowth (chamber lam) P)
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M) :
    Tendsto (fun i => (D i : ℝ) *
      (avgFirst hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
          (raw i) (slot i) (q0 i) -
        leadingOne hl p)) atTop (𝓝 0) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
          (raw i) (slot i) (q0 i) -
        leadingTwo hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
        (raw i) (slot i) (q0 i)) atTop (𝓝 0) ∧
    (∃ B : ℝ, ∀ᶠ i in atTop,
      |avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / (D i : ℝ)| ≤ B) ∧
    (∀ᶠ i in atTop, ∀ᵐ X ∂law lam (D i),
      StrictMono (torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X) ∧
      ∀ k, |torusSpectrum hl b₀ (wpProfile w l b₀) (D i) X k| ≤ chamber lam) := by
  have he := coeff_growth hl h₀ (wp_meas h₀ w l hm hg)
    (add_nonneg (packing_pos h₀).le (by norm_num : (0 : ℝ) ≤ 3)) (wp_price h₀ w l hvol hg)
  have ht := drift_small hl he
  obtain ⟨hA, hB, hT⟩ := width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ P hPm hP ht hd hst
    μ raw hraw slot hs q0 hq hQ
  have hgeom := (geometric_winding hl bey h₀ p hΦ hΩ h₁ h₂ w l hm hvol hg).2
  exact ⟨hA, hB, hT, hd.eventually hgeom⟩

theorem physical_width_posterior {lam b₀ c M : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    (P : ℕ → ℝ → ℝ → ℝ) (hPm : ∀ n, Measurable (Function.uncurry (P n)))
    (hP : PairGrowth (chamber lam) P)
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M) :
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
        (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
          (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
          (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p) -
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
          (raw i) (slot i) (q0 i) / leadingOne hl p) atTop (𝓝 0) := by
  obtain ⟨hA, hB, hT, _⟩ := physical_width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ w l hm hvol hg
    P hPm hP hd hst μ raw hraw slot hs q0 hq hQ
  exact moving_quotient_limit hd hA₀ hA hB hT

theorem physical_width_posterior_const {lam b₀ c M Cχ : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
    (hc : 0 < c) (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (hA₀ : 0 < leadingOne hl p)
    {N : Type*} [MeasurableSpace N] (w : Kernel ℝ N) (l : N → ℕ → ℝ)
    (hm : Measurable l)
    (hvol : ∀ L, b₀ ≤ L → w L univ = ENNReal.ofReal (wpVolume L))
    (hg : ∀ L, b₀ ≤ L → ∀ᵐ X ∂w L, (∀ i, b₀ ≤ l X i) → marked b₀ L (l X))
    (P : ℕ → ℝ → ℝ → ℝ) (hPm : ∀ n, Measurable (Function.uncurry (P n)))
    (hP : PairGrowth (chamber lam) P)
    {D J₀ j : ℕ → ℕ} (hd : Tendsto D atTop atTop)
    {F : ℕ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSingletonClass (F i)]
    (hst : Stages c D J₀ j F)
    {W : ℕ → Type*} [∀ i, MeasurableSpace (W i)]
    (μ : ∀ i, Measure (W i)) [∀ i, IsProbabilityMeasure (μ i)]
    (raw : ∀ i, W i → Fin (D i) → ℝ)
    (hraw : ∀ i, MeasurePreserving (raw i) (μ i) (law lam (D i)))
    (slot : ∀ i, W i → Fin (D i) → F i) (hs : ∀ i, Measurable (slot i))
    (q0 : ∀ i, W i → Matrix (Fin (D i)) (Fin (D i)) ℂ) (hq : ∀ i, Measurable (q0 i))
    (hQ : ∀ᶠ i in atTop, ∀ᵐ w ∂μ i, chartCore (slot i w) (q0 i w) (j i) M)
    (hT : Tendsto (fun i =>
      avgTrace p (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i)) lam
        (raw i) (slot i) (q0 i)) atTop (𝓝 Cχ)) :
    (∀ᶠ i in atTop,
      0 < avgFirst hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
        (raw i) (slot i) (q0 i)) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
          (raw i) (slot i) (q0 i) /
        avgFirst hl h₀ p P (μ i) (torusSpectrum hl b₀ (wpProfile w l b₀) (D i))
          (raw i) (slot i) (q0 i) -
        leadingTwo hl p / leadingOne hl p)) atTop (𝓝 (Cχ / leadingOne hl p)) := by
  obtain ⟨hA, hB, _, _⟩ := physical_width_return hl h₀ hc bey p hΦ hΩ h₁ h₂ w l hm hvol hg
    P hPm hP hd hst μ raw hraw slot hs q0 hq hQ
  exact constant_quotient_limit hd hA₀ hA hB hT

#print axioms physical_width_return
#print axioms physical_width_posterior
#print axioms physical_width_posterior_const
end SixBirdsBH.Replica.Gravitational.WallInverse
