import SixBirdsBH.Replica.Gravitational.HawkingClockMoments
import SixBirdsBH.Replica.Gravitational.HawkingEmissionProcess
import SixBirdsBH.Replica.Gravitational.HawkingTrialComparison

/-! Return from the trial comparison and the independent counting clock to
the actual time-scaled emission path. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

theorem emission_height_error_bound {g Φ Ω U q T ε η s : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (hq : 0 < q) (hmin : 1 ≤ U * q) (hε : 0 < ε) (hη : 0 ≤ η)
    (hs : s ∈ Icc 0 T) (hεsmall : 3 * ε ≤ 1 / 2)
    (hεstep : emissionTrialStepDuration g U ≤ ε)
    (hdrift : ∀ y ∈ Icc q 1, |rescaledDropMoment g Φ Ω U y 1 -
      limitingEmissionMoment 1 * y ^ 4| ≤ η)
    (hseparate : let a := limitingEmissionMoment 1
      let E := ε + (T + 1) * (4 * a * ε + η + 4 * a ^ 2 * emissionTrialStepDuration g U) *
        Real.exp (4 * a * (T + 1))
      ∀ t ∈ Icc 0 (T + 1), q + E ≤ coolingHeight a t) :
    let a := limitingEmissionMoment 1
    let E := ε + (T + 1) * (4 * a * ε + η + 4 * a ^ 2 * emissionTrialStepDuration g U) *
      Real.exp (4 * a * (T + 1))
    emissionPathLaw g Φ Ω U hg hΩ
        {sample | E + a * (3 * ε) < |emissionHeightAt g U sample s - coolingHeight a s|} ≤
      ENNReal.ofReal ((T + 1) * (5 * (31 / 1890) / (4 * U)) / ε ^ 2) +
        ENNReal.ofReal ((2 * s + 3 * ε) * emissionTrialStepDuration g U / ε ^ 2) := by
  let a := limitingEmissionMoment 1
  let δ := emissionTrialStepDuration g U
  let E := ε + (T + 1) * (4 * a * ε + η + 4 * a ^ 2 * δ) * Real.exp (4 * a * (T + 1))
  let c := g ^ 2 * U ^ 3
  let rate := emissionTrialFrequency g U
  let hrate := emission_trial_frequency_pos g U
  let ν := emissionTrialTimes rate hrate
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  let ρ := emissionPathLaw g Φ Ω U hg hΩ
  have hT : 0 ≤ T := hs.1.trans hs.2
  have hδ : 0 < δ := (emission_trial_step_duration_bound hg hU).1
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < a := limiting_emission_moment_pos 1
  have hδmax : δ ≤ 1 / 2 := by linarith
  let N := ⌈(T + 1 / 2) / δ⌉₊
  have hNmin : T + 1 / 2 ≤ (N : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hNmax : (N : ℝ) * δ ≤ T + 1 := by
    have h := Nat.ceil_lt_add_one
      (div_nonneg (by positivity) hδ.le : 0 ≤ (T + 1 / 2) / δ)
    have hb := mul_lt_mul_of_pos_right h hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hb
    have hb' : (N : ℝ) * δ < T + 1 / 2 + δ := hb
    linarith
  let M := emissionCenteredSum g Φ Ω U q hg hΩ
  let SM := {path | ∃ j ≤ N, ε ≤ |M j path|}
  let SC := {gaps | 3 * ε < |(emissionCompletedTrials gaps (s / c) : ℝ) * δ - s|}
  have hm (j : ℕ) : Measurable (M j) := by
    have h := (emission_centered_martingale (Φ := Φ) (q := q) hg hΩ hU).1.stronglyMeasurable j
    exact (h.mono (emissionPrefix.le j)).measurable
  have hSM : MeasurableSet SM := by
    have hset : SM = ⋃ j : {i : ℕ // i ≤ N}, {path | ε ≤ |M j path|} := by
      ext path
      simp [SM]
    rw [hset]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hm j))
  have hSC : MeasurableSet SC := by
    have hk := measurable_emission_completed_trials (s / c)
    have hm' : Measurable (fun gaps => (emissionCompletedTrials gaps (s / c) : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hk
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hm'.mul_const δ).sub_const s))
  have hpair := emission_path_law_marginals g Φ Ω U hg hΩ
  have hpair₁ : ρ.map Prod.fst = μ := hpair.1
  have hpair₂ : ρ.map Prod.snd = ν := hpair.2
  have hcompare := emission_trial_comparison_on_good_event (Φ := Φ) hg hΩ hU hq hε hη N
    hNmax hdrift hseparate
  change ∀ᵐ path ∂μ, (∀ j ≤ N, |M j path| ≤ ε) →
    ∀ n ≤ N, |path n / U - coolingHeight a ((n : ℝ) * δ)| ≤ E at hcompare
  rw [← hpair₁] at hcompare
  have hcover : ∀ᵐ sample ∂ρ,
      (E + a * (3 * ε) < |emissionHeightAt g U sample s - coolingHeight a s|) →
        sample ∈ Prod.fst ⁻¹' SM ∪ Prod.snd ⁻¹' SC := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hcompare] with sample hcmp
    intro hlarge
    by_contra hb
    have hn (j : ℕ) (hj : j ≤ N) : |M j sample.1| ≤ ε :=
      (lt_of_not_ge (fun hj' => hb (Or.inl ⟨j, hj, hj'⟩))).le
    let k := emissionCompletedTrials sample.2 (s / c)
    have hclock : |(k : ℝ) * δ - s| ≤ 3 * ε := not_lt.mp (fun h => hb (Or.inr h))
    have htime := (abs_le.mp hclock).2
    have hCast : (k : ℝ) * δ ≤ (N : ℝ) * δ := by linarith [hs.2]
    have hk : k ≤ N := by
      exact_mod_cast le_of_mul_le_mul_right hCast hδ
    have herr := hcmp hn k hk
    have hcurve := cooling_height_lipschitz ha (by positivity : 0 ≤ (k : ℝ) * δ) hs.1
    have htot := (abs_sub_le (sample.1 k / U) (coolingHeight a ((k : ℝ) * δ))
      (coolingHeight a s)).trans
      (add_le_add herr (hcurve.trans (mul_le_mul_of_nonneg_left hclock ha.le)))
    exact (not_lt_of_ge htot) hlarge
  have hmarks : ρ (Prod.fst ⁻¹' SM) ≤
      ENNReal.ofReal ((T + 1) * (5 * (31 / 1890) / (4 * U)) / ε ^ 2) := by
    rw [← Measure.map_apply measurable_fst hSM, hpair₁, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))))
      (Or.inl ENNReal.ofReal_ne_top)).2
    rw [mul_comm]
    apply (emission_stopped_fluctuation (Φ := Φ) hg hΩ hU hq hmin hε N).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNmax (by positivity)
  have hclock : ρ (Prod.snd ⁻¹' SC) ≤ ENNReal.ofReal ((2 * s + 3 * ε) * δ / ε ^ 2) := by
    rw [← Measure.map_apply measurable_snd hSC, hpair₂]
    exact emission_completed_trials_concentration hrate hc hε hs.1 hεstep
  calc
    _ ≤ ρ (Prod.fst ⁻¹' SM ∪ Prod.snd ⁻¹' SC) := measure_mono_ae hcover
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add hmarks hclock)

/-- A single probability bound works at each time in a fixed horizon.
The exceptional event here is allowed to depend on the time. -/
theorem eventual_emission_height_marginal_bound {g Φ Ω T τ : ℝ} (hg : 0 < g)
    (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hT : 0 ≤ T) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, 0 < U ∧ ∀ s ∈ Icc 0 T,
      emissionPathLaw g Φ Ω U hg hΩ
        {sample | τ < |emissionHeightAt g U sample s - coolingHeight (limitingEmissionMoment 1) s|} ≤
        ENNReal.ofReal (C / U) := by
  let a := limitingEmissionMoment 1
  have ha : 0 < a := limiting_emission_moment_pos 1
  let m := coolingHeight a (T + 1)
  have hm : 0 < m := (cooling_height_bounds ha (by positivity)).1
  let q := m / 2
  have hq : 0 < q := by dsimp [q]; positivity
  let B := 1 + (T + 1) * (4 * a + 1 + 4 * a ^ 2) * Real.exp (4 * a * (T + 1)) + 3 * a
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := min (1 / 6) (min τ (m / 2) / B)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (lt_min hτ (by positivity)) hB)
  have hεsmall : 3 * ε ≤ 1 / 2 := by
    have h := min_le_left (1 / 6 : ℝ) (min τ (m / 2) / B)
    linarith
  have hεB : ε * B ≤ min τ (m / 2) := (le_div_iff₀ hB).mp (min_le_right _ _)
  let C := ((T + 1) * (5 * (31 / 1890) / 4) + (2 * T + 3 * ε) * (90 / 11)) / ε ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hd := (Metric.tendstoUniformlyOn_iff.mp
    (emission_scaled_first_moment_uniform hg hΦ hΩ hq)) ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / q),
    eventually_ge_atTop (90 / (11 * ε)), hd] with U hU hmin hstep hdrift
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  refine ⟨hU0, ?_⟩
  have hmin' := (div_le_iff₀ hq).mp hmin
  let δ := emissionTrialStepDuration g U
  have hδ : 0 < δ := (emission_trial_step_duration_bound hg hU0).1
  have hδU := (emission_trial_step_duration_bound hg hU0).2
  have hδle : δ ≤ ε := by
    apply hδU.trans
    apply (div_le_iff₀ (by positivity : 0 < 11 * U)).2
    have h := (div_le_iff₀ (by positivity : 0 < 11 * ε)).1 hstep
    nlinarith
  have hsource (y : ℝ) (hy : y ∈ Icc q 1) :
      |rescaledDropMoment g Φ Ω U y 1 - a * y ^ 4| ≤ ε := by
    have h := hdrift y hy
    rw [dist_comm, Real.dist_eq, mul_comm (y ^ 4)] at h
    exact h.le
  let E := ε + (T + 1) * (4 * a * ε + ε + 4 * a ^ 2 * δ) * Real.exp (4 * a * (T + 1))
  have hEB : E + a * (3 * ε) ≤ ε * B := by
    dsimp [E, B]
    have h : (T + 1) * (4 * a * ε + ε + 4 * a ^ 2 * δ) * Real.exp (4 * a * (T + 1)) ≤
        (T + 1) * (4 * a * ε + ε + 4 * a ^ 2 * ε) * Real.exp (4 * a * (T + 1)) := by
      gcongr
    linarith [show ε * (1 + (T + 1) * (4 * a + 1 + 4 * a ^ 2) * Real.exp (4 * a * (T + 1)) + 3 * a) =
      ε + (T + 1) * (4 * a * ε + ε + 4 * a ^ 2 * ε) * Real.exp (4 * a * (T + 1)) + a * (3 * ε) by ring]
  have hsep (t : ℝ) (ht : t ∈ Icc 0 (T + 1)) : q + E ≤ coolingHeight a t := by
    have hcurve : m ≤ coolingHeight a t := by
      unfold m coolingHeight
      exact Real.rpow_le_rpow_of_nonpos (by have := ht.1; positivity)
        (by gcongr; exact ht.2) (by norm_num)
    have h := hEB.trans (hεB.trans (min_le_right _ _))
    have hpos : 0 ≤ a * (3 * ε) := by positivity
    have hq' : q = m / 2 := rfl
    linarith
  intro s hs
  have hmeas := emission_height_error_bound hg hΩ hU0 hq hmin' hε hε.le hs hεsmall hδle hsource hsep
  have hsmall := hEB.trans (hεB.trans (min_le_left _ _))
  calc
    _ ≤ _ := measure_mono (fun sample hs' => lt_of_le_of_lt hsmall hs')
    _ ≤ _ := hmeas
    _ = ENNReal.ofReal ((T + 1) * (5 * (31 / 1890) / (4 * U)) / ε ^ 2 +
          (2 * s + 3 * ε) * δ / ε ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by have := hs.1; positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hupper : (2 * s + 3 * ε) * δ ≤ (2 * T + 3 * ε) * (90 / (11 * U)) := by
        apply mul_le_mul _ hδU hδ.le (by positivity)
        linarith [hs.2]
      calc
        _ ≤ (T + 1) * (5 * (31 / 1890) / (4 * U)) / ε ^ 2 +
            (2 * T + 3 * ε) * (90 / (11 * U)) / ε ^ 2 :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hupper (sq_nonneg _))
        _ = _ := by dsimp [C]; ring

/-- One exceptional event suffices for the whole horizon. Monotonicity of the
physical path makes a finite set of deterministic comparisons sufficient. -/
theorem eventual_emission_height_uniform_bound {g Φ Ω T τ : ℝ} (hg : 0 < g)
    (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hT : 0 ≤ T) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, 0 < U ∧
      emissionPathLaw g Φ Ω U hg hΩ
        {sample | ∃ s ∈ Icc 0 T,
          τ < |emissionHeightAt g U sample s - coolingHeight (limitingEmissionMoment 1) s|} ≤
        ENNReal.ofReal (C / U) := by
  let a := limitingEmissionMoment 1
  have ha : 0 < a := limiting_emission_moment_pos 1
  let b := τ / (2 * a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a * b = τ / 2 := by dsimp [b]; field_simp [ha.ne']
  let K := ⌊T / b⌋₊ + 2
  let mesh (j : Fin K) := min T ((j : ℕ) * b)
  have hmesh (j : Fin K) : mesh j ∈ Icc 0 T :=
    ⟨le_min hT (by positivity), min_le_left _ _⟩
  obtain ⟨C, hC, hprob⟩ := eventual_emission_height_marginal_bound hg hΦ hΩ hT
    (show 0 < τ / 2 by positivity)
  have hK : 0 < K := by dsimp [K]; omega
  refine ⟨(K : ℝ) * C, mul_pos (Nat.cast_pos.mpr hK) hC, ?_⟩
  filter_upwards [hprob] with U ⟨hU, hbound⟩
  refine ⟨hU, ?_⟩
  let μ := emissionPathLaw g Φ Ω U hg hΩ
  let bad (j : Fin K) := {sample |
    τ / 2 < |emissionHeightAt g U sample (mesh j) - coolingHeight a (mesh j)|}
  have hcover : ∀ᵐ sample ∂μ,
      (∃ s ∈ Icc 0 T, τ < |emissionHeightAt g U sample s - coolingHeight a s|) →
        sample ∈ ⋃ j, bad j := by
    filter_upwards [emission_path_admissible (Φ := Φ) hg hΩ hU] with sample hpath
    rintro ⟨s, hs, hsbad⟩
    by_contra hbads
    let j := ⌊s / b⌋₊
    have hj : j ≤ ⌊T / b⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hb.le)
    let j₀ : Fin K := ⟨j, by dsimp [K]; omega⟩
    let j₁ : Fin K := ⟨j + 1, by dsimp [K]; omega⟩
    have hj0 : (j : ℝ) * b ≤ s := (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg hs.1 hb.le))
    have hj1 : s < ((j : ℝ) + 1) * b := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
    have h₀ : mesh j₀ = (j : ℝ) * b := min_eq_right (hj0.trans hs.2)
    have h₁ : mesh j₁ = min T (((j : ℝ) + 1) * b) := by
      simp [mesh, j₁, Nat.cast_add]
    have hm₀ : mesh j₀ ≤ s := h₀.le.trans hj0
    have hm₁ : s ≤ mesh j₁ := by rw [h₁]; exact le_min hs.2 hj1.le
    have hm0err : s - mesh j₀ ≤ b := by rw [h₀]; linarith [show ((j : ℝ) + 1) * b = j * b + b by ring]
    have hm1err : mesh j₁ - s ≤ b := by
      have h := min_le_right T (((j : ℝ) + 1) * b)
      rw [h₁]
      linarith [show ((j : ℝ) + 1) * b = j * b + b by ring]
    have he (k : Fin K) : |emissionHeightAt g U sample (mesh k) - coolingHeight a (mesh k)| ≤ τ / 2 :=
      not_lt.mp (fun h => hbads (mem_iUnion.mpr ⟨k, h⟩))
    have hY₀ := hpath.2.2 (hmesh j₀).1 hs.1 hm₀
    have hY₁ := hpath.2.2 hs.1 (hmesh j₁).1 hm₁
    have hy₀ := cooling_height_lipschitz ha (hmesh j₀).1 hs.1
    have hy₁ := cooling_height_lipschitz ha (hmesh j₁).1 hs.1
    rw [abs_of_nonpos (sub_nonpos.mpr hm₀)] at hy₀
    rw [abs_of_nonneg (sub_nonneg.mpr hm₁)] at hy₁
    have he₀ := (abs_le.mp (he j₀)).2
    have he₁ := (abs_le.mp (he j₁)).1
    have hm0err' : -(mesh j₀ - s) ≤ b := by linarith
    have hcurve₀ := (abs_le.mp (hy₀.trans (mul_le_mul_of_nonneg_left hm0err' ha.le))).2
    have hcurve₁ := (abs_le.mp (hy₁.trans (mul_le_mul_of_nonneg_left hm1err ha.le))).1
    apply (not_lt_of_ge ((abs_le).2 ⟨?_, ?_⟩)) hsbad <;>
      linarith
  calc
    _ ≤ μ (⋃ j, bad j) := measure_mono_ae hcover
    _ ≤ ∑' j, μ (bad j) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin K, ENNReal.ofReal (C / U) :=
      ENNReal.tsum_le_tsum fun j => hbound (mesh j) (hmesh j)
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      congr 1
      ring

def emissionEnergyFraction (g U : ℝ) (sample : (ℕ → ℝ) × (ℕ → ℝ)) (s : ℝ) : ℝ :=
  emissionHeightAt g U sample s ^ 2

/-- The emitted energy follows the stated cooling law uniformly in probability
on each finite horizon in the original scaled clock. -/
theorem eventual_emission_energy_uniform_bound {g Φ Ω T τ : ℝ} (hg : 0 < g)
    (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hT : 0 ≤ T) (hτ : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, 0 < U ∧
      emissionPathLaw g Φ Ω U hg hΩ
        {sample | ∃ s ∈ Icc 0 T, τ < |emissionEnergyFraction g U sample s -
          coolingEnergy (limitingEmissionMoment 1) s|} ≤ ENNReal.ofReal (C / U) := by
  let a := limitingEmissionMoment 1
  have ha : 0 < a := limiting_emission_moment_pos 1
  obtain ⟨C, hC, hprob⟩ := eventual_emission_height_uniform_bound hg hΦ hΩ hT
    (show 0 < τ / 2 by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hprob] with U ⟨hU, hbound⟩
  refine ⟨hU, (measure_mono_ae ?_).trans hbound⟩
  filter_upwards [emission_path_admissible (Φ := Φ) hg hΩ hU] with sample hpath
  rintro ⟨s, hs, he⟩
  refine ⟨s, hs, ?_⟩
  let X := emissionHeightAt g U sample s
  let y := coolingHeight a s
  have hx : X ∈ Icc 0 1 := hpath.2.1 s hs.1
  have hy := cooling_height_bounds ha hs.1
  have hfactor : |X ^ 2 - y ^ 2| ≤ 2 * |X - y| := by
    have hpos : 0 ≤ X + y := add_nonneg hx.1 hy.1.le
    rw [show X ^ 2 - y ^ 2 = (X + y) * (X - y) by ring, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  rw [emissionEnergyFraction, cooling_energy_eq_height_sq ha hs.1] at he
  change τ < |X ^ 2 - y ^ 2| at he
  linarith

#print axioms emission_height_error_bound
#print axioms eventual_emission_height_marginal_bound
#print axioms eventual_emission_height_uniform_bound
#print axioms eventual_emission_energy_uniform_bound

end SixBirdsBH.Replica.Gravitational
