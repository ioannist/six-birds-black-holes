import SixBirdsBH.Replica.Gravitational.HawkingTrialKernel

/-! Conditional drop moments in the retained history, with the physical
cooling clock conversion. -/
noncomputable section
open Filter MeasureTheory Preorder ProbabilityTheory Set

namespace SixBirdsBH.Replica.Gravitational

def emissionTrialStepDuration (g U : ℝ) : ℝ :=
  g ^ 2 * U ^ 3 / emissionTrialFrequency g U

theorem emission_trial_step_duration_bound {g U : ℝ} (hg : 0 < g) (hU : 0 < U) :
    0 < emissionTrialStepDuration g U ∧ emissionTrialStepDuration g U ≤ 90 / (11 * U) := by
  have hr := emission_trial_frequency_pos g U
  constructor
  · unfold emissionTrialStepDuration
    positivity
  · rw [emissionTrialStepDuration, div_le_div_iff₀ hr (by positivity),
      emissionTrialFrequency, bose_drop_total_moment]
    have h : 0 ≤ g ^ 2 * U ^ 2 := by positivity
    nlinarith

private theorem emission_state_trial_map {g Φ Ω U u : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) :
    emissionStateTrial g Φ Ω U u =
      (emissionTrialKernel g Φ Ω U u).map (fun x => u - x) := by
  letI : IsMarkovKernel (emissionTrialKernel g Φ Ω U) := emission_trial_markov hg hΩ
  have hf : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hsub : Measurable (fun x : ℝ => u - x) := by fun_prop
  ext S hS
  rw [emissionStateTrial, Kernel.map_apply' _ hf _ hS,
    Kernel.id_prod_apply' _ _ (hf hS), Measure.map_apply hsub hS]
  rfl

theorem emission_trial_normalized_state_moment {g Φ Ω U y : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (hy : y ∈ Icc 0 1) {r : ℕ} (hr : 0 < r) :
    (∫ v, ((U * y - v) / U) ^ r ∂emissionStateTrial g Φ Ω U (U * y)) =
      emissionTrialStepDuration g U * rescaledDropMoment g Φ Ω U y r := by
  have hUy : U * y ∈ Icc 0 U :=
    ⟨mul_nonneg hU.le hy.1, mul_le_of_le_one_right hU.le hy.2⟩
  have hf : Measurable (fun x : ℝ => U * y - x) := by fun_prop
  have hm : Measurable (fun x : ℝ => ((U * y - x) / U) ^ r) := by fun_prop
  rw [emission_state_trial_map hg hΩ, integral_map hf.aemeasurable hm.aestronglyMeasurable]
  simp_rw [sub_sub_cancel]
  rw [show (fun x : ℝ => (x / U) ^ r) = (fun x : ℝ => x ^ r / U ^ r) by
    funext x; exact div_pow x U r]
  rw [integral_div, emission_trial_moment hg hΩ hUy hr, emissionTrialStepDuration, rescaledDropMoment,
    pow_add]
  field_simp [hg.ne', hU.ne', (emission_trial_frequency_pos g U).ne']

private theorem history_drop_moment_integrable {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (n r : ℕ) :
    Integrable (fun path => ((path n - path (n + 1)) / U) ^ r)
      (emissionTrialHistory g Φ Ω U hg hΩ) := by
  letI := emission_trial_history_probability g Φ Ω U hg hΩ
  have hmeas : Measurable (fun path : ℕ → ℝ => ((path n - path (n + 1)) / U) ^ r) :=
    by fun_prop
  apply Integrable.of_bound hmeas.aestronglyMeasurable 1
  filter_upwards [emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le] with path hp
  have h0 := sub_nonneg.mpr (hp.2 n.le_succ)
  have h1 : (path n - path (n + 1)) / U ≤ 1 :=
    (div_le_one hU).2 ((sub_le_self _ (hp.1 (n + 1)).1).trans (hp.1 n).2)
  rw [Real.norm_of_nonneg (pow_nonneg (div_nonneg h0 hU.le) _)]
  exact pow_le_one₀ (div_nonneg h0 hU.le) h1

theorem emission_history_conditional_moment {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (n : ℕ) {r : ℕ} (hr : 0 < r) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    μ[fun path => ((path n - path (n + 1)) / U) ^ r |
      MeasurableSpace.comap (frestrictLe (π := fun _ : ℕ => ℝ) n) inferInstance] =ᵐ[μ]
      fun path => emissionTrialStepDuration g U * rescaledDropMoment g Φ Ω U (path n / U) r := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI := emission_trial_history_probability g Φ Ω U hg hΩ
  letI := emission_state_trial_markov (Φ := Φ) (U := U) hg hΩ
  let hn : ↑(Finset.Iic n) := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let X := frestrictLe (π := fun _ : ℕ => ℝ) n
  let Y (path : ℕ → ℝ) := path (n + 1)
  let f (z : (↑(Finset.Iic n) → ℝ) × ℝ) := ((z.1 hn - z.2) / U) ^ r
  have hX : Measurable X := measurable_frestrictLe n
  have hY : Measurable Y := measurable_pi_apply _
  have hf : StronglyMeasurable f := (show Measurable f by unfold f; fun_prop).stronglyMeasurable
  have hjoint := (emission_trial_history_step g Φ Ω U hg hΩ n).symm
  have hcond := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hX hY hjoint
  have he := condExp_prod_ae_eq_integral_condDistrib (μ := μ) hX hY.aemeasurable hf
    (history_drop_moment_integrable (Φ := Φ) hg hΩ hU n r)
  refine he.trans ?_
  filter_upwards [ae_of_ae_map hX.aemeasurable hcond,
    emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le] with path hp hlegal
  rw [hp]
  let y := path n / U
  have hyscale : U * y = path n := by dsimp [y]; field_simp [hU.ne']
  have hy : y ∈ Icc 0 1 :=
    ⟨div_nonneg (hlegal.1 n).1 hU.le, (div_le_one hU).2 (hlegal.1 n).2⟩
  change (∫ v, ((path n - v) / U) ^ r ∂emissionStateTrial g Φ Ω U (path n)) =
    emissionTrialStepDuration g U * rescaledDropMoment g Φ Ω U y r
  simpa only [hyscale] using emission_trial_normalized_state_moment (Φ := Φ) hg hΩ hU hy hr

#print axioms emission_trial_step_duration_bound
#print axioms emission_trial_normalized_state_moment
#print axioms emission_history_conditional_moment

end SixBirdsBH.Replica.Gravitational
