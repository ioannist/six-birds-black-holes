import SixBirdsBH.Replica.Gravitational.BohrTaggedDominated
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Average unnormalized tagged records before forming the conditional
row. The clock limit is still taken at one fixed finite dimension. -/
noncomputable section
open Matrix Finset Filter MeasureTheory SixBirdsQGGR SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem bohr_abs_real_trace_bound (X : Matrix I I ℂ) : |X.trace.re| ≤ traceNorm X := by
  have hI : ‖(1 : Matrix I I ℂ)‖ ≤ 1 :=
    matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup I ℂ)
  have h₁ := (trace_pair_le_traceNorm (1 : Matrix I I ℂ) X).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all X) hI)
  have h₂ := (trace_pair_le_traceNorm (-1 : Matrix I I ℂ) X).trans
    (mul_le_of_le_one_left (traceNorm_nonneg_all X) (by rwa [norm_neg]))
  apply abs_le.mpr
  constructor
  · simp only [neg_mul, one_mul, Matrix.trace_neg, Complex.neg_re] at h₂
    linarith
  · simpa only [one_mul] using h₁

/-- Averaging the actual Born intensities at a fixed finite dimension
commutes with the right clock limit under the integrable old rate moments.
The first-tag and two-tag integrals use the same draw and preparation. -/
theorem bohr_tagged_ensemble_rate_limits {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (E : W → I → ℝ) (O : W → Matrix I I ℂ) (g Ω : ℝ)
    (tag₁ tag₂ : ℝ → ℝ) (X : W → Matrix I I ℂ)
    (htag₁ : ∀ t, tag₁ t ∈ Set.Icc (0 : ℝ) 1) (htag₂ : ∀ t, tag₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hmeas₁ : ∀ δ > 0, AEStronglyMeasurable (fun s => (
      bohrTagMap (fun k => finiteEmissionOperations (E s) (O s) g Ω δ (some k))
        (fun k => tag₁ k.val) (X s)).trace.re) μ)
    (hmeas₂ : ∀ δ > 0, AEStronglyMeasurable (fun s => (
      bohrTagMap (fun k => finiteEmissionOperations (E s) (O s) g Ω δ (some k))
        (fun k => tag₂ k.val) (bohrTagMap
          (fun k => finiteEmissionOperations (E s) (O s) g Ω δ (some k))
          (fun k => tag₁ k.val) (X s))).trace.re) μ)
    (hMoment₁ : Integrable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖ * traceNorm (X s)) μ)
    (hMoment₂ : Integrable (fun s => ‖bohrEmissionRate (E s) (O s) g Ω‖ ^ 2 * traceNorm (X s)) μ) :
    let M (δ : ℝ) (s : W) (tag : ℝ → ℝ) := bohrTagMap
      (fun k => finiteEmissionOperations (E s) (O s) g Ω δ (some k)) (fun k => tag k.val)
    let L (s : W) (tag : ℝ → ℝ) := bohrTagMap (bohrEmissionOperator (E s) (O s) g Ω)
      (fun k => tag k.val)
    Tendsto (fun δ => (∫ s, (M δ s tag₁ (X s)).trace.re ∂μ) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, (L s tag₁ (X s)).trace.re ∂μ)) ∧
    Tendsto (fun δ => (∫ s, (M δ s tag₂ (M δ s tag₁ (X s))).trace.re ∂μ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, (L s tag₂ (L s tag₁ (X s))).trace.re ∂μ)) := by
  let M (δ : ℝ) (s : W) (tag : ℝ → ℝ) :=
    bohrTagMap (fun k => finiteEmissionOperations (E s) (O s) g Ω δ (some k)) (fun k => tag k.val)
  let L (s : W) (tag : ℝ → ℝ) :=
    bohrTagMap (bohrEmissionOperator (E s) (O s) g Ω) (fun k => tag k.val)
  let K (δ : ℝ) (s : W) (tag : ℝ → ℝ) :=
    bohrTagMap (bohrScaledTaggedOperation (E s) (O s) g Ω δ) (fun k => tag k.val)
  let R (s : W) := ‖bohrEmissionRate (E s) (O s) g Ω‖
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
  have hscale {δ : ℝ} (hδ : 0 < δ) (s : W) (tag : ℝ → ℝ) (ρ : Matrix I I ℂ) :
      M δ s tag ρ = (δ : ℂ) • K δ s tag ρ :=
    bohr_actual_tag_map_scale (E s) (O s) g Ω hδ _ ρ
  have h₁ {δ : ℝ} (hδ : 0 < δ) (s : W) :
      (M δ s tag₁ (X s)).trace.re / δ = (K δ s tag₁ (X s)).trace.re := by
    rw [hscale hδ, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hδ.ne']
  have h₂ {δ : ℝ} (hδ : 0 < δ) (s : W) :
      (M δ s tag₂ (M δ s tag₁ (X s))).trace.re / δ ^ 2 =
        (K δ s tag₂ (K δ s tag₁ (X s))).trace.re := by
    rw [hscale hδ, hscale hδ]
    change ((δ : ℂ) • bohrTagMap _ _ ((δ : ℂ) • K δ s tag₁ (X s))).trace.re / δ ^ 2 = _
    rw [bohr_tag_map_input_smul, smul_smul, ← Complex.ofReal_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq]
    field_simp [hδ.ne'] <;> rfl
  change Tendsto (fun δ => (∫ s, (M δ s tag₁ (X s)).trace.re ∂μ) / δ) _ _ ∧ Tendsto
    (fun δ => (∫ s, (M δ s tag₂ (M δ s tag₁ (X s))).trace.re ∂μ) / δ ^ 2) _ _
  simp_rw [← integral_div]
  constructor
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hMoment₁ ?_
    · filter_upwards [hpos] with δ hδ
      rw [show (fun s => (M δ s tag₁ (X s)).trace.re / δ) = (fun s =>
        (M δ s tag₁ (X s)).trace.re * δ⁻¹) by simp only [div_eq_mul_inv]]
      exact (hmeas₁ δ hδ).mul aestronglyMeasurable_const
    · filter_upwards [hpos] with δ hδ
      refine ae_of_all _ (fun s => ?_)
      rw [h₁ hδ s, Real.norm_eq_abs]
      exact (bohr_abs_real_trace_bound _).trans
        (bohr_scaled_tag_map_rate_bound (E s) (O s) g Ω hδ _ (fun k => htag₁ k.val) (X s))
    · exact ae_of_all _ fun s => (bohr_finite_tagged_rate_limits (E s) (O s) g Ω
        (fun k => tag₁ k.val) (fun k => tag₂ k.val) (X s)).1
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hMoment₂ ?_
    · filter_upwards [hpos] with δ hδ
      rw [show (fun s => (M δ s tag₂ (M δ s tag₁ (X s))).trace.re / δ ^ 2) = (fun s =>
        (M δ s tag₂ (M δ s tag₁ (X s))).trace.re * (δ ^ 2)⁻¹) by simp only [div_eq_mul_inv]]
      exact (hmeas₂ δ hδ).mul aestronglyMeasurable_const
    · filter_upwards [hpos] with δ hδ
      refine ae_of_all _ (fun s => ?_)
      rw [h₂ hδ s, Real.norm_eq_abs]
      calc
        _ ≤ traceNorm (K δ s tag₂ (K δ s tag₁ (X s))) := bohr_abs_real_trace_bound _
        _ ≤ R s * traceNorm (K δ s tag₁ (X s)) :=
          bohr_scaled_tag_map_rate_bound (E s) (O s) g Ω hδ _ (fun k => htag₂ k.val) _
        _ ≤ R s * (R s * traceNorm (X s)) := mul_le_mul_of_nonneg_left
          (bohr_scaled_tag_map_rate_bound (E s) (O s) g Ω hδ _ (fun k => htag₁ k.val) _) (norm_nonneg _)
        _ = _ := by unfold R; ring
    · exact ae_of_all _ fun s => (bohr_finite_tagged_rate_limits (E s) (O s) g Ω
        (fun k => tag₁ k.val) (fun k => tag₂ k.val) (X s)).2

def bohrBornPosterior {W : Type*} [MeasurableSpace W] (μ : Measure W) (p : W → ℝ) : Measure W :=
  μ.withDensity (fun s => ENNReal.ofReal (p s / ∫ x, p x ∂μ))

/-- The first-tag Born posterior has total mass one when the first tag
has positive total weight. -/
theorem bohr_born_posterior_probability {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (p : W → ℝ) (hp : Integrable p μ) (hnonneg : 0 ≤ᵐ[μ] p)
    (hs : 0 < ∫ s, p s ∂μ) : IsProbabilityMeasure (bohrBornPosterior μ p) := by
  constructor
  rw [bohrBornPosterior, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, div_self hs.ne', ENNReal.ofReal_one]
  · exact hp.div_const _
  · exact hnonneg.mono fun s h => div_nonneg h hs.le

/-- Averaging the within-source conditional row under the first-tag
Born posterior gives the ratio of the two unnormalized ensemble weights.
Any value on the unsupported within-source row has zero posterior cost. -/
theorem bohr_born_posterior_conditional {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (p q : W → ℝ) (hp : AEMeasurable p μ) (hnonneg : 0 ≤ᵐ[μ] p)
    (hnull : ∀ᵐ s ∂μ, p s = 0 → q s = 0) (hs : 0 < ∫ s, p s ∂μ)
    (fallback : ℝ) :
    (∫ s, (if p s = 0 then fallback else q s / p s) ∂bohrBornPosterior μ p) =
      (∫ s, q s ∂μ) / ∫ s, p s ∂μ := by
  have hd : AEMeasurable (fun s => ENNReal.ofReal (p s / ∫ x, p x ∂μ)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hp.div_const _)
  rw [bohrBornPosterior,
    integral_withDensity_eq_integral_toReal_smul₀ hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [hnonneg, hnull] with s hpn hq
  rw [ENNReal.toReal_ofReal (div_nonneg hpn hs.le), smul_eq_mul]
  by_cases h : p s = 0
  · simp [h, hq h]
  · rw [if_neg h]
    field_simp [h, hs.ne']

#print axioms bohr_tagged_ensemble_rate_limits
#print axioms bohr_born_posterior_probability
#print axioms bohr_born_posterior_conditional

end SixBirdsBH.Replica.Gravitational
