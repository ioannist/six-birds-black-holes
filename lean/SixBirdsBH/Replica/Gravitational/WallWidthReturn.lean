import SixBirdsBH.Replica.Gravitational.WallWidthDecay
import SixBirdsBH.Replica.Gravitational.WallEndpointIdentity

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
open BohrBeyRigidity Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩

theorem expect_trace_bound {lam A R m M : ℝ} (hl : 0 < lam)
    {d : ℕ} (hd : 0 < d) {C : Type*} [Fintype C] [DecidableEq C]
    [MeasurableSpace C] [MeasurableSingletonClass C] {j : ℕ}
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω) (hp : BareBound lam p A R m)
    (h₁ : Measurable p.χ₁) (h₂ : Measurable p.χ₂)
    {W : Type*} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → Fin d → ℝ) (hg : Measurable g)
    {raw : W → Fin d → ℝ} (hraw : MeasurePreserving raw μ (law lam d))
    {slot : W → Fin d → C} (hs : Measurable slot)
    {q0 : W → Matrix (Fin d) (Fin d) ℂ} (hq : Measurable q0)
    (hY : ∀ᵐ X ∂law lam d, ∀ i, |g X i| ≤ chamber lam)
    (hQ : ∀ᵐ w ∂μ, chartCore (slot w) (q0 w) j M) :
    |avgTrace p μ g lam raw slot q0| ≤ size C * (billing A R m * (1 + M)) := by
  let z (w : W) := rateC p (g (raw w)) (slot w) (q0 w) lam
  have he := (hraw.quasiMeasurePreserving.ae hY).and hQ
  have hlaw : ∀ᵐ w ∂μ, |z w| ≤ size C * (billing A R m * (1 + M)) :=
    he.mono fun w h => trace_bound hl p hΦ hd h.1 hΩ hp h.2.2 (rankEquiv (slot w))
  have hz : Measurable z :=
    chart_select (F := fun w s => rateC p (g (raw w)) s (q0 w) lam) hs
      (fun s => rateC_meas hl p s (hg.comp hraw.measurable) hq h₁ h₂)
  have hn : Integrable z μ :=
    (integrable_const (size C * (billing A R m * (1 + M)))).mono' hz.aestronglyMeasurable
      (hlaw.mono fun w h => (Real.norm_eq_abs _).le.trans h)
  calc |avgTrace p μ g lam raw slot q0|
      = |∫ w, z w ∂μ| := rfl
    _ ≤ ∫ w, |z w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, size C * (billing A R m * (1 + M)) ∂μ :=
        integral_mono_ae hn.abs (integrable_const _) hlaw
    _ = size C * (billing A R m * (1 + M)) := by
        simp [integral_const]

theorem width_return {lam b₀ c M : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀) (hc : 0 < c)
    (bey : BeyTheorem24)
    (p : Tags) (hΦ : 0 < p.Φ) (hΩ : 0 < p.Ω)
    (h₁ : ContDiff ℝ 2 p.χ₁) (h₂ : ContDiff ℝ 2 p.χ₂)
    (P : ℕ → ℝ → ℝ → ℝ) (hPm : ∀ n, Measurable (Function.uncurry (P n)))
    (hP : PairGrowth (chamber lam) P)
    {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD)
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
      (avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
        leadingOne hl p)) atTop (𝓝 0) ∧
    Tendsto (fun i => (D i : ℝ) *
      (avgSecond hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
        leadingTwo hl p) -
      avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i)) atTop (𝓝 0) ∧
    ∃ B : ℝ, ∀ᶠ i in atTop,
      |avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i) / (D i : ℝ)| ≤
        B := by
  obtain ⟨A, R, m, hbp⟩ := bare_bound hl p h₁ h₂
  obtain ⟨S, hS1, hPB⟩ := pair_budget hl h₀ hP
  have hS : 0 ≤ S := zero_le_one.trans hS1
  obtain ⟨L, hL, hW⟩ := displaced_width hl h₀ p hΦ hv
  obtain ⟨hgl1, hgl2⟩ := winding_return hl bey h₀ p hΦ hΩ h₁ h₂ hv
  have hfits := displaced_fits hl h₀ hv (chamber_large hl)
  have hmeas : ∀ᶠ d : ℕ in atTop, Measurable (displaced lam b₀ vD d) :=
    hv.mono fun d h => displaced_measurable hl b₀ h.1
  have hroom := hst.room hd hc
  have hprices := averaged_prices hl bey hst hd hc hL hS
    (billing A R m) M p.Ω (rareConstant lam p M (billing A R m))
  have hm₁ : Measurable p.χ₁ := h₁.continuous.measurable
  have hm₂ : Measurable p.χ₂ := h₂.continuous.measurable
  have hstep : ∀ᶠ i in atTop,
      |avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
        ∫ X, affineFirst p lam (sourceImage lam b₀) X (displaced lam b₀ vD (D i) X)
          ∂law lam (D i)| ≤
        billing A R m * (100 * grain (D i) S ^ 2) ∧
      |avgSecond hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
        avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i) / (D i : ℝ) -
        ∫ X, affineSecond p lam (sourceImage lam b₀) X (displaced lam b₀ vD (D i) X)
          ∂law lam (D i)| ≤
        twiceBill (D i) M (billing A R m) p.Ω (diameter L (j i) (D i)) (size (F i))
          (grain (D i) S) +
          rareConstant lam p M (billing A R m) * meanFee hl (D i) ∧
      |avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i)| ≤
        size (F i) * (billing A R m * (1 + M)) := by
    filter_upwards [hd.eventually (eventually_ge_atTop 2), hd.eventually hPB,
      hd.eventually hW, hd.eventually hfits, hd.eventually hmeas,
      hd.eventually hgl1.2, hd.eventually hgl2.2, hroom, hQ]
      with i hD2 hPBi hWi hfi hmi hi1 hi2 hri hQi
    have hex := expect_rates hl h₀ p P (hq i) hPm hm₁ hm₂ (hs i) (μ i)
      (displaced lam b₀ vD (D i)) hΦ hΩ hS hbp hPBi
      (hraw i) hQi hmi hfi hWi hri.1 hri.2.1 hri.2.2 hL hD2 hi1 hi2
    have htr := expect_trace_bound hl (by omega : 0 < D i) p hΦ hΩ hbp hm₁ hm₂ (μ i)
      (displaced lam b₀ vD (D i)) hmi (hraw i) (hs i) (hq i) hfi hQi
    exact ⟨hex.1, hex.2, htr⟩
  refine ⟨?_, ?_, billing A R m * (1 + M), ?_⟩
  · have hlim1 : Tendsto (fun i =>
        (D i : ℝ) * (billing A R m * (100 * grain (D i) S ^ 2)) +
        |(D i : ℝ) * ((∫ X, affineFirst p lam (sourceImage lam b₀) X
            (displaced lam b₀ vD (D i) X) ∂law lam (D i)) - leadingOne hl p)|)
        atTop (𝓝 0) := by
      have hadd := hprices.1.add ((hgl1.1.comp hd).abs)
      simpa only [Function.comp_apply, abs_zero, add_zero] using hadd
    refine squeeze_zero_norm' ?_ hlim1
    filter_upwards [hstep] with i hi
    rw [Real.norm_eq_abs]
    have hDnn : (0 : ℝ) ≤ (D i : ℝ) := Nat.cast_nonneg _
    have hsplit : (D i : ℝ) *
        (avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
          leadingOne hl p) =
        (D i : ℝ) * (avgFirst hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
          ∫ X, affineFirst p lam (sourceImage lam b₀) X (displaced lam b₀ vD (D i) X)
            ∂law lam (D i)) +
        (D i : ℝ) * ((∫ X, affineFirst p lam (sourceImage lam b₀) X
            (displaced lam b₀ vD (D i) X) ∂law lam (D i)) - leadingOne hl p) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg hDnn]
    exact mul_le_mul_of_nonneg_left hi.1 hDnn
  · have hlim2 : Tendsto (fun i =>
        (D i : ℝ) * (twiceBill (D i) M (billing A R m) p.Ω (diameter L (j i) (D i)) (size (F i))
            (grain (D i) S) +
          rareConstant lam p M (billing A R m) * meanFee hl (D i)) +
        |(D i : ℝ) * ((∫ X, affineSecond p lam (sourceImage lam b₀) X
            (displaced lam b₀ vD (D i) X) ∂law lam (D i)) - leadingTwo hl p)|)
        atTop (𝓝 0) := by
      have hadd := hprices.2.add ((hgl2.1.comp hd).abs)
      simpa only [Function.comp_apply, abs_zero, add_zero] using hadd
    refine squeeze_zero_norm' ?_ hlim2
    filter_upwards [hstep, hd.eventually (eventually_ge_atTop 2)] with i hi hD2
    rw [Real.norm_eq_abs]
    have hDpos : (0 : ℝ) < (D i : ℝ) := by exact_mod_cast (show 0 < D i by omega)
    have hDne : (D i : ℝ) ≠ 0 := hDpos.ne'
    have hsplit : (D i : ℝ) *
        (avgSecond hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
          leadingTwo hl p) -
        avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i) =
        (D i : ℝ) * (avgSecond hl h₀ p P (μ i) (displaced lam b₀ vD (D i)) (raw i) (slot i) (q0 i) -
          avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i) / (D i : ℝ) -
          ∫ X, affineSecond p lam (sourceImage lam b₀) X (displaced lam b₀ vD (D i) X)
            ∂law lam (D i)) +
        (D i : ℝ) * ((∫ X, affineSecond p lam (sourceImage lam b₀) X
            (displaced lam b₀ vD (D i) X) ∂law lam (D i)) - leadingTwo hl p) := by
      field_simp [hDne]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, abs_of_nonneg hDpos.le]
    exact mul_le_mul_of_nonneg_left hi.2.1 hDpos.le
  · filter_upwards [hstep, hst, hroom, hd.eventually (eventually_ge_atTop 2)]
      with i hi hsti hri hD2
    have hDpos : (0 : ℝ) < (D i : ℝ) := by exact_mod_cast (show 0 < D i by omega)
    have hjpos : (0 : ℝ) < (j i : ℝ) := by exact_mod_cast hri.1
    have hFpos : 0 < size (F i) := by
      rw [hsti.2.2.2]
      exact mul_pos (zero_lt_one.trans_le hsti.1) hjpos
    have hBnn : 0 ≤ billing A R m * (1 + M) :=
      nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hi.2.2) hFpos
    rw [abs_div, abs_of_pos hDpos]
    calc |avgTrace p (μ i) (displaced lam b₀ vD (D i)) lam (raw i) (slot i) (q0 i)| / (D i : ℝ)
        ≤ (size (F i) * (billing A R m * (1 + M))) / (D i : ℝ) :=
          div_le_div_of_nonneg_right hi.2.2 hDpos.le
      _ ≤ ((D i : ℝ) * (billing A R m * (1 + M))) / (D i : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hri.2.2 hBnn) hDpos.le
      _ = billing A R m * (1 + M) := mul_div_cancel_left₀ _ hDpos.ne'

#print axioms expect_trace_bound
#print axioms width_return
end SixBirdsBH.Replica.Gravitational.WallInverse
