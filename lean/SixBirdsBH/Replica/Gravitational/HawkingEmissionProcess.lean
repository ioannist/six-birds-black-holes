import SixBirdsBH.Replica.Gravitational.HawkingTrialClock
import SixBirdsBH.Replica.Gravitational.HawkingTrialKernel
import Mathlib.Probability.Independence.Basic

/-! The selected jump path with independent candidate arrival times and
the original cooling clock. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set

namespace SixBirdsBH.Replica.Gravitational

def emissionPathLaw (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) :
    Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (emissionTrialHistory g Φ Ω U hg hΩ).prod
    (emissionTrialTimes (emissionTrialFrequency g U) (emission_trial_frequency_pos g U))

def emissionHeightAt (g U : ℝ) (sample : (ℕ → ℝ) × (ℕ → ℝ)) (s : ℝ) : ℝ :=
  sample.1 (emissionCompletedTrials sample.2 (s / (g ^ 2 * U ^ 3))) / U

theorem measurable_emission_height_at (g U s : ℝ) :
    Measurable fun sample => emissionHeightAt g U sample s := by
  let k (sample : (ℕ → ℝ) × (ℕ → ℝ)) := emissionCompletedTrials sample.2 (s / (g ^ 2 * U ^ 3))
  have hm : Measurable k :=
    (measurable_emission_completed_trials (s / (g ^ 2 * U ^ 3))).comp measurable_snd
  change Measurable (fun sample : (ℕ → ℝ) × (ℕ → ℝ) => sample.1 (k sample) / U)
  apply Measurable.div_const _ U
  intro S hS
  have hpre : (fun sample : (ℕ → ℝ) × (ℕ → ℝ) => sample.1 (k sample)) ⁻¹' S =
      ⋃ n : ℕ, (k ⁻¹' {n}) ∩ ((fun sample => sample.1 n) ⁻¹' S) := by
    ext sample
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨k sample, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n =>
    (hm (measurableSet_singleton n)).inter (((measurable_pi_apply n).comp measurable_fst) hS)

theorem emission_path_law_probability (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) :
    IsProbabilityMeasure (emissionPathLaw g Φ Ω U hg hΩ) := by
  letI := emission_trial_history_probability g Φ Ω U hg hΩ
  letI := emission_trial_times_probability (emission_trial_frequency_pos g U)
  unfold emissionPathLaw
  infer_instance

theorem emission_path_law_marginals (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) :
    (emissionPathLaw g Φ Ω U hg hΩ).map Prod.fst = emissionTrialHistory g Φ Ω U hg hΩ ∧
      (emissionPathLaw g Φ Ω U hg hΩ).map Prod.snd =
        emissionTrialTimes (emissionTrialFrequency g U) (emission_trial_frequency_pos g U) := by
  letI := emission_trial_history_probability g Φ Ω U hg hΩ
  letI := emission_trial_times_probability (emission_trial_frequency_pos g U)
  simp [emissionPathLaw]

private theorem completed_trials_anti_height {gaps : ℕ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hmono : StrictMono (emissionTrialArrival gaps))
    (hdiv : Tendsto (emissionTrialArrival gaps) atTop atTop) :
    emissionCompletedTrials gaps a ≤ emissionCompletedTrials gaps b := by
  by_contra! h
  have h₁ := (emission_completed_trials_correct ha hdiv).1
  have h₂ := (emission_completed_trials_correct (ha.trans hab) hdiv).2
  exact (not_lt_of_ge (h₁.trans hab)) (h₂.trans_le (hmono.monotone (by omega)))

/-- On one probability-one event, the path in the original scaled clock
starts at unit height, stays between zero and one and never increases. -/
theorem emission_path_admissible {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (hU : 0 < U) :
    ∀ᵐ sample ∂emissionPathLaw g Φ Ω U hg hΩ,
      emissionHeightAt g U sample 0 = 1 ∧
      (∀ s ∈ Ici 0, emissionHeightAt g U sample s ∈ Icc 0 1) ∧
      AntitoneOn (emissionHeightAt g U sample) (Ici 0) := by
  have hmarks := (emission_path_law_marginals g Φ Ω U hg hΩ)
  have hinit := emission_trial_history_initial g Φ Ω U hg hΩ
  have hanti := emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le
  have hclock := emission_trial_arrival_no_explosion (emission_trial_frequency_pos g U)
  rw [← hmarks.1] at hinit hanti
  rw [← hmarks.2] at hclock
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hinit,
    ae_of_ae_map measurable_fst.aemeasurable hanti,
    ae_of_ae_map measurable_snd.aemeasurable hclock] with sample hstart hpath htime
  have htpos : 0 < g ^ 2 * U ^ 3 := by positivity
  have hzero : emissionCompletedTrials sample.2 0 = 0 := by
    by_contra! h
    have hpos := htime.1 (show 0 < emissionCompletedTrials sample.2 0 from Nat.pos_of_ne_zero h)
    have hle := (emission_completed_trials_correct (t := 0) le_rfl htime.2).1
    have h0 : emissionTrialArrival sample.2 0 = 0 := by simp [emissionTrialArrival]
    rw [h0] at hpos
    exact (not_lt_of_ge hle) hpos
  refine ⟨?_, ?_, ?_⟩
  · rw [emissionHeightAt, zero_div, hzero, hstart, div_self hU.ne']
  · intro s hs
    obtain ⟨hlo, hhi⟩ := hpath.1 (emissionCompletedTrials sample.2 (s / (g ^ 2 * U ^ 3)))
    exact ⟨div_nonneg hlo hU.le, (div_le_one hU).mpr hhi⟩
  · intro a ha b _ hab
    apply div_le_div_of_nonneg_right _ hU.le
    exact hpath.2 (completed_trials_anti_height (div_nonneg ha htpos.le)
      (div_le_div_of_nonneg_right hab htpos.le) htime.1 htime.2)

#print axioms measurable_emission_height_at
#print axioms emission_path_law_probability
#print axioms emission_path_law_marginals
#print axioms emission_path_admissible

end SixBirdsBH.Replica.Gravitational
