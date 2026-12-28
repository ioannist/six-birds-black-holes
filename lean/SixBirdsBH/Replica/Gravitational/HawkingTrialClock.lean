import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! Independent exponential gaps for the constant-rate emission trials. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

def emissionTrialTimes (rate : ℝ) (hrate : 0 < rate) : Measure (ℕ → ℝ) :=
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  Measure.infinitePi (fun _ : ℕ => expMeasure rate)

def emissionTrialArrival (gaps : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, gaps j

theorem emission_trial_arrival_succ (gaps : ℕ → ℝ) (n : ℕ) :
    emissionTrialArrival gaps (n + 1) = emissionTrialArrival gaps n + gaps n :=
  Finset.sum_range_succ _ _

theorem emission_trial_times_probability {rate : ℝ} (hrate : 0 < rate) :
    IsProbabilityMeasure (emissionTrialTimes rate hrate) := by
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  unfold emissionTrialTimes
  infer_instance

theorem emission_trial_exponential_tail {rate : ℝ} (hrate : 0 < rate) {s : ℝ} (hs : 0 ≤ s) :
    expMeasure rate (Ioi s) = ENNReal.ofReal (Real.exp (-(rate * s))) := by
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  have hr : (expMeasure rate).real (Ioi s) = Real.exp (-(rate * s)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      cdf_expMeasure_eq hrate, if_pos hs]
    ring
  rw [← hr, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem emission_trial_times_eval {rate : ℝ} (hrate : 0 < rate) (n : ℕ) :
    (emissionTrialTimes rate hrate).map (fun gaps => gaps n) = expMeasure rate := by
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  exact Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure rate) n

theorem emission_trial_times_independent {rate : ℝ} (hrate : 0 < rate) :
    iIndepFun (fun (n : ℕ) (gaps : ℕ → ℝ) => gaps n) (emissionTrialTimes rate hrate) := by
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  exact iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure rate) (fun _ => measurable_id)

private theorem trial_gap_tail {rate : ℝ} (hrate : 0 < rate) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    emissionTrialTimes rate hrate {gaps | s < gaps n} =
      ENNReal.ofReal (Real.exp (-(rate * s))) := by
  change emissionTrialTimes rate hrate ((fun gaps => gaps n) ⁻¹' Ioi s) = _
  rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi,
    emission_trial_times_eval hrate, emission_trial_exponential_tail hrate hs]

/-- Every finite clock horizon contains only finitely many candidate trials. -/
theorem emission_trial_arrival_no_explosion {rate : ℝ} (hrate : 0 < rate) :
    ∀ᵐ gaps ∂emissionTrialTimes rate hrate,
      StrictMono (emissionTrialArrival gaps) ∧ Tendsto (emissionTrialArrival gaps) atTop atTop := by
  let μ := emissionTrialTimes rate hrate
  letI : IsProbabilityMeasure μ := emission_trial_times_probability hrate
  have hpos : ∀ᵐ gaps ∂μ, ∀ n : ℕ, 0 < gaps n := by
    rw [ae_all_iff]
    intro n
    exact (ae_iff_measure_eq ((measurable_pi_apply n) measurableSet_Ioi).nullMeasurableSet).2
      (by rw [measure_univ]; simpa using trial_gap_tail hrate n (s := 0) le_rfl)
  let A (n : ℕ) : Set (ℕ → ℝ) := {gaps | 1 < gaps n}
  have hA (n : ℕ) : MeasurableSet (A n) := (measurable_pi_apply n) measurableSet_Ioi
  have hindep : iIndepSet A μ := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro J
    exact (emission_trial_times_independent hrate).measure_inter_preimage_eq_mul
      J (sets := fun _ => Ioi (1 : ℝ)) (fun _ _ => measurableSet_Ioi)
  have hmass (n : ℕ) : μ (A n) = ENNReal.ofReal (Real.exp (-rate)) := by
    simpa using trial_gap_tail hrate n (s := 1) zero_le_one
  have hsum : (∑' n, μ (A n)) = ⊤ := by
    simp only [hmass]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))
  have hfreq : ∀ᵐ gaps ∂μ, gaps ∈ limsup A atTop :=
    (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hA).nullMeasurableSet).2
      (by rw [measure_univ]; exact measure_limsup_eq_one hA hindep hsum)
  filter_upwards [hpos, hfreq] with gaps hgap hfrequent
  have hmono : StrictMono (emissionTrialArrival gaps) :=
    strictMono_nat_of_lt_succ fun n => by rw [emission_trial_arrival_succ]; linarith [hgap n]
  refine ⟨hmono, (tendsto_atTop_atTop_iff_of_monotone hmono.monotone).2 ?_⟩
  have hi : ∃ᶠ n in atTop, 1 < gaps n :=
    mem_limsup_iff_frequently_mem.mp hfrequent
  have hreach (m : ℕ) : ∃ n : ℕ, (m : ℝ) ≤ emissionTrialArrival gaps n := by
    induction m with
    | zero => exact ⟨0, by simp [emissionTrialArrival]⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk, hlarge⟩ := frequently_atTop.mp hi n
      refine ⟨k + 1, ?_⟩
      rw [emission_trial_arrival_succ, Nat.cast_succ]
      have h := hmono.monotone hk
      linarith
  intro b
  obtain ⟨m, hm⟩ := exists_nat_ge b
  obtain ⟨n, hn⟩ := hreach m
  exact ⟨n, hm.trans hn⟩

theorem measurable_emission_trial_arrival (n : ℕ) :
    Measurable (fun gaps : ℕ → ℝ => emissionTrialArrival gaps n) := by
  unfold emissionTrialArrival
  exact Finset.measurable_sum _ fun j _ => measurable_pi_apply j

private def nextArrivalAfter (gaps : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop :=
  t < emissionTrialArrival gaps (n + 1) ∨
    (¬ ∃ j, t < emissionTrialArrival gaps (j + 1)) ∧ n = 0

private theorem next_arrival_exists (gaps : ℕ → ℝ) (t : ℝ) :
    ∃ n, nextArrivalAfter gaps t n := by
  by_cases h : ∃ n, t < emissionTrialArrival gaps (n + 1)
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

/-- Number of completed candidate trials. Almost surely the minimum is
the first arrival strictly after the specified time. -/
noncomputable def emissionCompletedTrials (gaps : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact Nat.find (next_arrival_exists gaps t)

theorem measurable_emission_completed_trials (t : ℝ) :
    Measurable (fun gaps => emissionCompletedTrials gaps t) := by
  classical
  apply measurable_find (fun gaps => next_arrival_exists gaps t)
  intro n
  have hp (j : ℕ) : MeasurableSet {gaps | t < emissionTrialArrival gaps (j + 1)} :=
    measurableSet_lt measurable_const (measurable_emission_trial_arrival (j + 1))
  have hlimit : {gaps | ∃ j, t < emissionTrialArrival gaps (j + 1)} =
      ⋃ j, {gaps | t < emissionTrialArrival gaps (j + 1)} := by ext; simp
  change MeasurableSet ({gaps | t < emissionTrialArrival gaps (n + 1)} ∪
    ({gaps | ∃ j, t < emissionTrialArrival gaps (j + 1)}ᶜ ∩ {gaps | n = 0}))
  rw [hlimit]
  exact (hp n).union ((MeasurableSet.iUnion hp).compl.inter (MeasurableSet.const _))

theorem emission_completed_trials_correct {gaps : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hdiv : Tendsto (emissionTrialArrival gaps) atTop atTop) :
    emissionTrialArrival gaps (emissionCompletedTrials gaps t) ≤ t ∧
      t < emissionTrialArrival gaps (emissionCompletedTrials gaps t + 1) := by
  classical
  have htend := (tendsto_atTop.1 hdiv (t + 1))
  obtain ⟨j, hj⟩ := eventually_atTop.1 htend
  have hex : ∃ n : ℕ, t < emissionTrialArrival gaps (n + 1) :=
    ⟨j, by linarith [hj (j + 1) (by omega)]⟩
  unfold emissionCompletedTrials
  refine ⟨?_, ?_⟩
  · cases hn : Nat.find (next_arrival_exists gaps t) with
    | zero => simpa [emissionTrialArrival] using ht
    | succ n =>
      have hlt : n < Nat.find (next_arrival_exists gaps t) :=
        hn ▸ n.lt_succ_self
      exact le_of_not_gt fun h => Nat.find_min (next_arrival_exists gaps t) hlt (Or.inl h)
  · exact (Nat.find_spec (next_arrival_exists gaps t)).resolve_right fun h => h.1 hex

#print axioms emission_trial_arrival_succ
#print axioms emission_trial_times_probability
#print axioms emission_trial_exponential_tail
#print axioms emission_trial_times_eval
#print axioms emission_trial_times_independent
#print axioms emission_trial_arrival_no_explosion
#print axioms measurable_emission_completed_trials
#print axioms emission_completed_trials_correct

end SixBirdsBH.Replica.Gravitational
