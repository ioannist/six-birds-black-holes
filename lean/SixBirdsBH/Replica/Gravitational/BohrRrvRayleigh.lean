import SixBirdsBH.Replica.Gravitational.BohrBrownianPartitions

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

/-- The Dirichlet part of the weighted Sobolev space `L*` in RRV (1.6).
The continuous representative has boundary value zero at the origin. -/
def AiryFormDomain (f g : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ f 0 = 0 ∧ Measurable g ∧
    IntegrableOn (fun x => (g x)^2+(1+x)*(f x)^2) (Ioi 0) ∧
    ∀ η : ℝ → ℝ, ContDiff ℝ ⊤ η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
      (∫ x in Ioi (0 : ℝ), f x*deriv η x+g x*η x) = 0

def secondRayleighValues (β : ℝ) (b ψ : ℝ → ℝ) : Set ℝ :=
  {q | ∃ f g, AiryFormDomain f g ∧ (∫ x in Ioi (0 : ℝ), (f x)^2) = 1 ∧
    (∫ x in Ioi (0 : ℝ), f x*ψ x) = 0 ∧ q = airyAveragedForm β b f g}

/-- The second-slot case of RRV §2, Lemma 2.7. Corollary 2.6 identifies the
ground eigenfunction and Lemma 2.5 makes the Rayleigh infimum bounded below.
The operator and its enumeration are those of `RrvTheorem11`. -/
def RrvSecondVariational : Prop :=
  ∀ (β : ℝ), 0 < β →
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ),
    StandardBrownian (μ : Measure Ω) B →
  ∀ (L : ℕ → Ω → ℝ),
    (∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum β (fun t => B t ω) (fun j => L j ω)) →
    ∀ᵐ ω ∂(μ : Measure Ω), ∃ ψ g₀ : ℝ → ℝ,
      AiryEigenfunction β (fun t => B t ω) (L 0 ω) ψ g₀ ∧
      BddBelow (secondRayleighValues β (fun t => B t ω) ψ) ∧
      L 1 ω = sInf (secondRayleighValues β (fun t => B t ω) ψ)

private theorem compact_trial_in_domain {f g : ℝ → ℝ} (h : BohrAiryCompactTrial f g) :
    AiryFormDomain f g := by
  refine ⟨h.continuous.continuousOn,h.dirichlet,h.measurableGradient,?_,fun η hη _ _ =>
    h.weakGradient η (hη.of_le le_top)⟩
  apply h.gradientSquare.add
  refine (h.square.const_mul 3).mono'
    (((measurable_const.add measurable_id).mul (h.continuous.measurable.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith [mem_Ioi.mp hx]) (sq_nonneg _))]
  by_cases h2 : x ≤ 2
  · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [(h.supported x (fun H => h2 H.2)).1]
    simp

private theorem averaged_form_congr {b c : ℝ → ℝ} (h : EqOn b c (Ici 0))
    (β : ℝ) (f g : ℝ → ℝ) : airyAveragedForm β b f g = airyAveragedForm β c f g := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  have havg : airyAverage b x = airyAverage c x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : x ≤ x+1)]
    exact fun y hy => h (hx0.trans hy.1)
  dsimp only
  rw [h hx0,h (by change 0 ≤ x+1; linarith : x+1 ∈ Ici (0:ℝ)),havg]

/-- The Brownian tube forces the negative tail of the same eigenvalue used
in the finite hard-wall spectral limit. -/
theorem rrv_second_spectrum_mass (rrv : RrvSecondVariational)
    {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (B : ℝ → Ω → ℝ)
    (hB : StandardBrownian (μ : Measure Ω) B) (L : ℕ → Ω → ℝ)
    (hL : Measurable (L 1))
    (hSpec : ∀ᵐ ω ∂(μ : Measure Ω), AirySpectrum 2 (fun t => B t ω) (fun j => L j ω)) :
    ENNReal.ofReal (Real.exp (-430)/9) ≤ (μ.map hL.aemeasurable : Measure ℝ) (Iio (-1)) := by
  let C (t : ℝ) := B (max 0 t)
  have hC (ω : Ω) : Continuous (fun t => C t ω) :=
    (hB.continuous_paths ω).comp_continuous (continuous_const.max continuous_id)
      (fun x => le_max_left 0 x)
  have hCeq (ω : Ω) : EqOn (fun t => C t ω) (fun t => B t ω) (Ici 0) := by
    intro t ht
    exact congrArg (fun x => B x ω) (max_eq_right ht)
  have hTubeEq : {ω | ∀ t ∈ Icc (0:ℝ) 2, |C t ω+20*t| ≤ 3/2} =
      {ω | ∀ t ∈ Icc (0:ℝ) 2, |B t ω+20*t| ≤ 3/2} := by
    ext ω
    constructor <;> intro H t ht <;>
      simpa only [show C t ω = B t ω from hCeq ω ht.1] using H t ht
  have hTrials := bohr_airy_two_trial_probability hC
    (hTubeEq.symm ▸ standard_brownian_tube μ B hB)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hL measurableSet_Iio,
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 9)]
  norm_num only [ENNReal.ofReal_ofNat]
  refine hTrials.trans (measure_mono_ae ?_)
  filter_upwards [rrv 2 two_pos μ B hB L hSpec] with ω hω hTrial
  obtain ⟨ψ,g₀,hground,hBelow,hEq⟩ := hω
  let ψext (x : ℝ) := ψ (max 0 x)
  have hψ : Continuous ψext := hground.1.comp_continuous (continuous_const.max continuous_id)
    (fun x => le_max_left 0 x)
  refine bohr_airy_second_rayleigh_of_span _ _ (hC ω) hψ _ (fun r s hunit horth => ?_)
    hTrial.1 hTrial.2
  have horth' : (∫ x in Ioi (0 : ℝ), bohrAiryTrialValue r s x*ψ x) = 0 := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), bohrAiryTrialValue r s x*ψext x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        simp [ψext,max_eq_right (mem_Ioi.mp hx).le]
      _ = 0 := horth
  rw [← bohr_airy_trial_span_averaged_form _ (hC ω), averaged_form_congr (hCeq ω),hEq]
  exact csInf_le hBelow ⟨_,_,compact_trial_in_domain (bohr_airy_trial_span_compact r s),hunit,horth',rfl⟩

#print axioms rrv_second_spectrum_mass

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
