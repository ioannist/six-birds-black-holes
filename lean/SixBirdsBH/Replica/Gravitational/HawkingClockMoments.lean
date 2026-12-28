import SixBirdsBH.Replica.Gravitational.HawkingTrialClock
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Variance

/-! The exact waiting-time moments of the independent emission clock. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set

namespace SixBirdsBH.Replica.Gravitational

theorem emission_exponential_moment {rate : ℝ} (hrate : 0 < rate) {n : ℕ} (hn : 0 < n) :
    (∫ x, x ^ n ∂expMeasure rate) = (n.factorial : ℝ) / rate ^ n := by
  have hd : Measurable (exponentialPDF rate) := (measurable_exponentialPDFReal rate).ennreal_ofReal
  have htop : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF rate x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change ∫ x, x ^ n ∂(volume.withDensity (exponentialPDF rate)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd htop]
  have hpoint (x : ℝ) : (exponentialPDF rate x).toReal • x ^ n =
      (Ioi (0 : ℝ)).indicator (fun z => rate * (z ^ n * Real.exp (-(rate * z)))) x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnot : x ∉ Ioi (0 : ℝ) := not_lt.mpr hx.le
      simp [exponentialPDF_of_neg hx, indicator_of_notMem hnot]
    · simp [zero_pow hn.ne']
    · have hmem : x ∈ Ioi (0 : ℝ) := hx
      rw [indicator_of_mem hmem, exponentialPDF_of_nonneg hx.le,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
  simp_rw [hpoint]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  have hγ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hrate
  rw [add_sub_cancel_right] at hγ
  simp only [Real.rpow_natCast] at hγ
  have hp : (1 / rate) ^ ((n : ℝ) + 1) = (1 / rate) ^ (n + 1) := by
    rw [← Nat.cast_succ, Real.rpow_natCast]
  rw [hp, Real.Gamma_nat_eq_factorial] at hγ
  rw [hγ, one_div, pow_succ, inv_pow]
  field_simp [hrate.ne']

theorem emission_exponential_integrable_square {rate : ℝ} (hrate : 0 < rate) :
    Integrable (fun x : ℝ => x ^ 2) (expMeasure rate) := by
  by_contra h
  have hmoment := emission_exponential_moment hrate (n := 2) (by decide)
  rw [integral_undef h] at hmoment
  exact (ne_of_gt (show 0 < ((2 : ℕ).factorial : ℝ) / rate ^ 2 by positivity)) hmoment.symm

theorem emission_trial_arrival_expected {rate : ℝ} (hrate : 0 < rate) (n : ℕ) :
    (∫ gaps, emissionTrialArrival gaps n ∂emissionTrialTimes rate hrate) = (n : ℝ) / rate := by
  have he (j : ℕ) : ∫ gaps, gaps j ∂emissionTrialTimes rate hrate = 1 / rate := by
    have h : (∫ x, x ∂expMeasure rate) = 1 / rate := by
      simpa using emission_exponential_moment hrate (n := 1) (by decide)
    have heval : Measurable (fun gaps : ℕ → ℝ => gaps j) := measurable_pi_apply j
    rw [← emission_trial_times_eval hrate j, integral_map heval.aemeasurable
      (show StronglyMeasurable (fun x : ℝ => x) from stronglyMeasurable_id).aestronglyMeasurable] at h
    exact h
  have hg (j : ℕ) : Integrable (fun gaps : ℕ → ℝ => gaps j) (emissionTrialTimes rate hrate) := by
    by_contra h
    have hmoment := he j
    rw [integral_undef h] at hmoment
    exact (one_div_ne_zero (ne_of_gt hrate)) hmoment.symm
  unfold emissionTrialArrival
  rw [integral_finset_sum _ (fun j _ => hg j)]
  simp [he, div_eq_mul_inv]

private theorem emission_exponential_memLp {rate : ℝ} (hrate : 0 < rate) :
    MemLp (fun x : ℝ => x) 2 (expMeasure rate) :=
  (memLp_two_iff_integrable_sq stronglyMeasurable_id.aestronglyMeasurable).2
    (emission_exponential_integrable_square hrate)

theorem emission_trial_arrival_variance {rate : ℝ} (hrate : 0 < rate) (n : ℕ) :
    variance (fun gaps => emissionTrialArrival gaps n) (emissionTrialTimes rate hrate) =
      (n : ℝ) / rate ^ 2 := by
  let μ := emissionTrialTimes rate hrate
  letI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  let X (j : ℕ) (gaps : ℕ → ℝ) := gaps j
  have hlp (j : ℕ) : MemLp (X j) 2 μ := by
    have hm : Measurable (X j) := measurable_pi_apply j
    apply (memLp_map_measure_iff (g := fun x : ℝ => x)
      stronglyMeasurable_id.aestronglyMeasurable hm.aemeasurable).1
    rw [show μ.map (X j) = expMeasure rate from emission_trial_times_eval hrate j]
    exact emission_exponential_memLp hrate
  have hexp : variance (fun x : ℝ => x) (expMeasure rate) = 1 / rate ^ 2 := by
    rw [variance_eq_sub (emission_exponential_memLp hrate)]
    have h₁ : (∫ x, x ∂expMeasure rate) = 1 / rate := by
      simpa using emission_exponential_moment hrate (n := 1) (by decide)
    rw [show (fun x : ℝ => x) ^ 2 = (fun x : ℝ => x ^ 2) by rfl, h₁,
      emission_exponential_moment hrate (n := 2) (by decide)]
    norm_num [Nat.factorial]
    field_simp [hrate.ne']; norm_num
  have hv (j : ℕ) : variance (X j) μ = 1 / rate ^ 2 := by
    have hm : Measurable (X j) := measurable_pi_apply j
    simpa only [Function.comp_apply, emission_trial_times_eval hrate j] using
      ((variance_map (X := fun x : ℝ => x) measurable_id.aemeasurable hm.aemeasurable).symm.trans
        (show variance (fun x : ℝ => x) (μ.map (X j)) = 1 / rate ^ 2 by
          rw [show μ.map (X j) = expMeasure rate from emission_trial_times_eval hrate j, hexp]))
  rw [show (fun gaps => emissionTrialArrival gaps n) = ∑ j ∈ Finset.range n, X j by
    funext gaps
    simp [emissionTrialArrival, X, Finset.sum_apply]]
  rw [IndepFun.variance_sum (fun j _ => hlp j) (by
    intro i _ j _ hij
    exact (emission_trial_times_independent hrate).indepFun hij)]
  simp [hv, div_eq_mul_inv]

/-- The clock concentration bound applies at any deterministic index and
any positive error, including when both vary with the initial energy. -/
theorem emission_trial_arrival_concentration {rate c ε : ℝ} (hrate : 0 < rate)
    (hε : 0 < ε) (n : ℕ) :
    emissionTrialTimes rate hrate
        {gaps | ε ≤ |c * emissionTrialArrival gaps n - (n : ℝ) * (c / rate)|} ≤
      ENNReal.ofReal ((n : ℝ) * (c / rate) ^ 2 / ε ^ 2) := by
  let μ := emissionTrialTimes rate hrate
  letI : IsProbabilityMeasure μ := emission_trial_times_probability hrate
  have hlp (j : ℕ) : MemLp (fun gaps : ℕ → ℝ => gaps j) 2 μ := by
    have hm : Measurable (fun gaps : ℕ → ℝ => gaps j) := measurable_pi_apply j
    apply (memLp_map_measure_iff (g := fun x : ℝ => x)
      stronglyMeasurable_id.aestronglyMeasurable hm.aemeasurable).1
    rw [show μ.map (fun gaps : ℕ → ℝ => gaps j) = expMeasure rate from
      emission_trial_times_eval hrate j]
    exact emission_exponential_memLp hrate
  have hsum : MemLp (fun gaps => emissionTrialArrival gaps n) 2 μ := by
    rw [show (fun gaps => emissionTrialArrival gaps n) =
        ∑ j ∈ Finset.range n, fun gaps : ℕ → ℝ => gaps j by
      funext gaps
      simp [emissionTrialArrival, Finset.sum_apply]]
    exact memLp_finset_sum' (Finset.range n) (fun j _ => hlp j)
  have h := meas_ge_le_variance_div_sq (hsum.const_mul c) hε
  change μ {gaps | ε ≤ |c * emissionTrialArrival gaps n -
    ∫ w, c * emissionTrialArrival w n ∂μ|} ≤ _ at h
  rw [integral_const_mul, emission_trial_arrival_expected hrate n,
    variance_const_mul, emission_trial_arrival_variance hrate n] at h
  rw [show c * ((n : ℝ) / rate) = (n : ℝ) * (c / rate) by ring,
    show c ^ 2 * ((n : ℝ) / rate ^ 2) = (n : ℝ) * (c / rate) ^ 2 by ring] at h
  exact h

theorem emission_completed_trials_concentration {rate c ε s : ℝ} (hrate : 0 < rate)
    (hc : 0 < c) (hε : 0 < ε) (hs : 0 ≤ s) (hstep : c / rate ≤ ε) :
    emissionTrialTimes rate hrate
        {gaps | 3 * ε < |(emissionCompletedTrials gaps (s / c) : ℝ) * (c / rate) - s|} ≤
      ENNReal.ofReal ((2 * s + 3 * ε) * (c / rate) / ε ^ 2) := by
  let μ := emissionTrialTimes rate hrate
  let δ := c / rate
  have hδ : 0 < δ := div_pos hc hrate
  have hδle : δ ≤ ε := hstep
  let hi := ⌈(s + 2 * ε) / δ⌉₊
  let lo := ⌈max 0 (s - 3 * ε) / δ⌉₊
  let bad (n : ℕ) := {gaps | ε ≤ |c * emissionTrialArrival gaps n - (n : ℝ) * δ|}
  have hhi : s + 2 * ε ≤ (hi : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hhi' : (hi : ℝ) * δ ≤ s + 3 * ε := by
    have h := (Nat.ceil_lt_add_one (div_nonneg (by positivity) hδ.le :
      0 ≤ (s + 2 * ε) / δ))
    have hmul := mul_lt_mul_of_pos_right h hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hmul
    linarith
  have hlo : max 0 (s - 3 * ε) ≤ (lo : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hlo' : (lo : ℝ) * δ ≤ s := by
    by_cases h : s - 3 * ε ≤ 0
    · simp [lo, max_eq_left h, hs]
    · have hlt : 0 < s - 3 * ε := lt_of_not_ge h
      have hb := (Nat.ceil_lt_add_one (div_nonneg (by positivity) hδ.le :
        0 ≤ max 0 (s - 3 * ε) / δ))
      have hmul := mul_lt_mul_of_pos_right hb hδ
      rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul, max_eq_right hlt.le] at hmul
      have hmul' : (lo : ℝ) * δ < s - 3 * ε + δ := by simpa [lo, max_eq_right hlt.le] using hmul
      linarith
  have hcover : ∀ᵐ gaps ∂μ,
      (3 * ε < |(emissionCompletedTrials gaps (s / c) : ℝ) * δ - s|) →
        gaps ∈ bad lo ∪ bad hi := by
    filter_upwards [emission_trial_arrival_no_explosion hrate] with gaps ⟨hmono, hdiv⟩
    intro hlarge
    by_contra hgood
    have hL : |c * emissionTrialArrival gaps lo - (lo : ℝ) * δ| < ε :=
      lt_of_not_ge (fun h => hgood (Or.inl h))
    have hH : |c * emissionTrialArrival gaps hi - (hi : ℝ) * δ| < ε :=
      lt_of_not_ge (fun h => hgood (Or.inr h))
    let k := emissionCompletedTrials gaps (s / c)
    have hcancel : c * (s / c) = s := by field_simp [hc.ne']
    obtain ⟨hk, hk'⟩ := emission_completed_trials_correct (div_nonneg hs hc.le) hdiv
    have hkun : k < hi := by
      by_contra! h
      have hb := (hmono.monotone h).trans hk
      have hm := mul_le_mul_of_nonneg_left hb hc.le
      rw [hcancel] at hm
      linarith [(abs_lt.mp hH).1]
    have hlower : s - 3 * ε ≤ (k : ℝ) * δ := by
      by_cases hlow : s - 3 * ε ≤ 0
      · exact hlow.trans (by positivity)
      · have hb := Nat.ceil_lt_add_one
          (div_nonneg (le_max_left 0 (s - 3 * ε)) hδ.le)
        have hmul := mul_lt_mul_of_pos_right hb hδ
        rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul, max_eq_right (le_of_not_ge hlow)] at hmul
        have hmul' : (lo : ℝ) * δ < s - 3 * ε + δ := by
          simpa [lo, max_eq_right (le_of_not_ge hlow)] using hmul
        have hlt : c * emissionTrialArrival gaps lo < s := by
          linarith [(abs_lt.mp hL).2]
        have hlk : lo ≤ k := by
          by_contra! h
          have htrans := hk'.trans_le (hmono.monotone (by omega : k + 1 ≤ lo))
          have hs' := mul_lt_mul_of_pos_left htrans hc
          rw [hcancel] at hs'
          exact (lt_asymm hs') hlt
        exact (le_max_right 0 _).trans (hlo.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hlk) hδ.le))
    have hcast : (k : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hkun.le
    have hupper := (mul_le_mul_of_nonneg_right hcast hδ.le).trans hhi'
    apply (not_lt_of_ge ((abs_le).2 ⟨?_, ?_⟩)) hlarge
    · linarith
    · linarith
  have hbound (n : ℕ) :
      μ (bad n) ≤ ENNReal.ofReal ((n : ℝ) * δ ^ 2 / ε ^ 2) :=
    emission_trial_arrival_concentration hrate hε n
  calc
    _ ≤ μ (bad lo ∪ bad hi) := measure_mono_ae hcover
    _ ≤ μ (bad lo) + μ (bad hi) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((lo : ℝ) * δ ^ 2 / ε ^ 2) +
        ENNReal.ofReal ((hi : ℝ) * δ ^ 2 / ε ^ 2) := add_le_add (hbound lo) (hbound hi)
    _ = ENNReal.ofReal (((lo : ℝ) * δ + (hi : ℝ) * δ) * δ / ε ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le)

#print axioms emission_exponential_moment
#print axioms emission_exponential_integrable_square
#print axioms emission_trial_arrival_expected
#print axioms emission_trial_arrival_variance
#print axioms emission_trial_arrival_concentration
#print axioms emission_completed_trials_concentration

end SixBirdsBH.Replica.Gravitational
