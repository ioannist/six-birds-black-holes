import SixBirdsBH.Replica.Gravitational.HawkingCoolingLimit

/-! First passage of the cooled energy through a fixed fraction. An empty
set of hits has hitting time infinity. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SixBirdsBH.Replica.Gravitational

def emissionEnergyHitTime (g U θ : ℝ) (sample : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ⨅ t : ℝ, if 0 ≤ t ∧ emissionEnergyFraction g U sample t ≤ θ then ENNReal.ofReal t else ⊤

private def rationalEmissionEnergyHitTime (g U θ : ℝ) (sample : (ℕ → ℝ) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ⨅ t : ℚ, if 0 ≤ (t : ℝ) ∧ emissionEnergyFraction g U sample t ≤ θ then ENNReal.ofReal t else ⊤

private theorem rational_emission_hit_measurable (g U θ : ℝ) :
    Measurable (rationalEmissionEnergyHitTime g U θ) := by
  unfold rationalEmissionEnergyHitTime
  apply Measurable.iInf
  intro t
  apply Measurable.ite _ measurable_const measurable_const
  exact (MeasurableSet.const _).inter
    (measurableSet_le ((measurable_emission_height_at g U t).pow_const 2) measurable_const)

theorem emission_energy_admissible {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (hU : 0 < U) :
    ∀ᵐ sample ∂emissionPathLaw g Φ Ω U hg hΩ,
      (∀ s ∈ Ici 0, emissionEnergyFraction g U sample s ∈ Icc 0 1) ∧
      AntitoneOn (emissionEnergyFraction g U sample) (Ici 0) := by
  filter_upwards [emission_path_admissible (Φ := Φ) hg hΩ hU] with sample h
  constructor
  · intro s hs
    exact ⟨sq_nonneg _, pow_le_one₀ (h.2.1 s hs).1 (h.2.1 s hs).2⟩
  · intro s hs t ht hst
    exact pow_le_pow_left₀ (h.2.1 t ht).1 (h.2.2 hs ht hst) 2

private theorem rational_hit_eq_hit {g U θ : ℝ} {sample : (ℕ → ℝ) × (ℕ → ℝ)}
    (hmono : AntitoneOn (emissionEnergyFraction g U sample) (Ici 0)) :
    emissionEnergyHitTime g U θ sample = rationalEmissionEnergyHitTime g U θ sample := by
  let R := rationalEmissionEnergyHitTime g U θ sample
  refine le_antisymm ?_ ?_
  · apply le_iInf
    intro t
    exact iInf_le _ (t : ℝ)
  · apply le_iInf
    intro t
    by_cases h : 0 ≤ t ∧ emissionEnergyFraction g U sample t ≤ θ
    · rw [if_pos h]
      have hR (r : ℚ) (hr : t < (r : ℝ)) : R ≤ ENNReal.ofReal (r : ℝ) := by
        have hr0 := h.1.trans hr.le
        have hle := (hmono h.1 hr0 hr.le).trans h.2
        exact (iInf_le _ r).trans (by rw [if_pos ⟨hr0, hle⟩])
      obtain ⟨r, hr, _⟩ := exists_rat_btwn (show t < t + 1 by linarith)
      have hfin : R ≠ ⊤ := ne_of_lt ((hR r hr).trans_lt ENNReal.ofReal_lt_top)
      have hreal : R.toReal ≤ t := by
        by_contra! hlt
        obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hlt
        have htmp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR p hp)
        rw [ENNReal.toReal_ofReal (h.1.trans hp.le)] at htmp
        exact (not_lt_of_ge htmp) hp'
      change R ≤ ENNReal.ofReal t
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [if_neg h]
      exact le_top

theorem emission_hit_time_aemeasurable {g Φ Ω U θ : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (hU : 0 < U) :
    AEMeasurable (emissionEnergyHitTime g U θ) (emissionPathLaw g Φ Ω U hg hΩ) := by
  refine ⟨rationalEmissionEnergyHitTime g U θ, rational_emission_hit_measurable g U θ, ?_⟩
  filter_upwards [emission_energy_admissible (Φ := Φ) hg hΩ hU] with sample h
  exact rational_hit_eq_hit h.2

/-- Every fixed positive energy fraction below the initial energy has the
stated first-passage limit in the original cooling clock. -/
theorem eventual_emission_first_passage_bound {g Φ Ω θ ε : ℝ} (hg : 0 < g) (hΦ : 0 < Φ)
    (hΩ : 0 < Ω) (hθ : 0 < θ) (hθ₁ : θ < 1) (hε : 0 < ε) :
    let c := coolingThresholdClock (limitingEmissionMoment 1) θ
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop, 0 < U ∧
      emissionPathLaw g Φ Ω U hg hΩ
        {sample | emissionEnergyHitTime g U θ sample ∉
          Icc (ENNReal.ofReal (c - ε)) (ENNReal.ofReal (c + ε))} ≤ ENNReal.ofReal (C / U) := by
  let a := limitingEmissionMoment 1
  let c := coolingThresholdClock a θ
  have ha : 0 < a := limiting_emission_moment_pos 1
  obtain ⟨hc, hEc⟩ := cooling_threshold ha hθ hθ₁
  let lo := max 0 (c - ε)
  let hi := c + ε
  have hlo : 0 ≤ lo := le_max_left _ _
  have hhi : 0 ≤ hi := by dsimp [hi]; positivity
  have hbefore : lo < c := max_lt hc (by linarith)
  have hafter : c < hi := by dsimp [hi]; linarith
  have hant := cooling_energy_strictAnti ha
  have hm₀ : 0 < coolingEnergy a lo - θ := by
    rw [← hEc]
    exact sub_pos.mpr (hant hlo hc.le hbefore)
  have hm₁ : 0 < θ - coolingEnergy a hi := by
    rw [← hEc]
    exact sub_pos.mpr (hant hc.le hhi hafter)
  let τ := min (coolingEnergy a lo - θ) (θ - coolingEnergy a hi) / 2
  have hτ : 0 < τ := div_pos (lt_min hm₀ hm₁) (by norm_num)
  obtain ⟨C, hC, hbound⟩ := eventual_emission_energy_uniform_bound hg hΦ hΩ hhi hτ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with U ⟨hU, hbound'⟩
  refine ⟨hU, (measure_mono_ae ?_).trans hbound'⟩
  filter_upwards [emission_energy_admissible (Φ := Φ) hg hΩ hU] with sample hp
  intro hbad
  by_contra hgood
  let Y := emissionEnergyFraction g U sample
  have hErr (s : ℝ) (hs : s ∈ Icc 0 hi) : |Y s - coolingEnergy a s| ≤ τ :=
    not_lt.mp (fun h => hgood ⟨s, hs, h⟩)
  have hτ₀ : τ < coolingEnergy a lo - θ := by
    have h := min_le_left (coolingEnergy a lo - θ) (θ - coolingEnergy a hi)
    dsimp [τ]
    linarith
  have hτ₁ : τ < θ - coolingEnergy a hi := by
    have h := min_le_right (coolingEnergy a lo - θ) (θ - coolingEnergy a hi)
    dsimp [τ]
    linarith
  have hYlo : θ < Y lo := by
    have h := (abs_le.mp (hErr lo ⟨hlo, hbefore.le.trans hafter.le⟩)).1
    linarith
  have hYhi : Y hi ≤ θ := by
    have h := (abs_le.mp (hErr hi ⟨hhi, le_rfl⟩)).2
    linarith
  apply hbad
  constructor
  · apply le_iInf
    intro t
    by_cases ht : 0 ≤ t ∧ Y t ≤ θ
    · rw [if_pos ht]
      apply ENNReal.ofReal_le_ofReal
      have htl : lo ≤ t := by
        by_contra! h
        exact (hYlo.trans_le (hp.2 ht.1 hlo h.le)).not_ge ht.2
      exact (le_max_right 0 _).trans htl
    · rw [if_neg ht]
      exact le_top
  · apply (iInf_le _ hi).trans
    rw [if_pos ⟨hhi, hYhi⟩]

theorem emission_energy_fraction_eq_ratio {g Φ U s : ℝ} (hΦ : 0 < Φ) (hU : 0 < U)
    (sample : (ℕ → ℝ) × (ℕ → ℝ)) :
    emissionEnergyFraction g U sample s =
      spectralEnergy Φ (sample.1 (emissionCompletedTrials sample.2 (s / (g ^ 2 * U ^ 3)))) /
        spectralEnergy Φ U := by
  unfold emissionEnergyFraction emissionHeightAt spectralEnergy
  field_simp [hΦ.ne', hU.ne']

private theorem tendsto_probability_of_eventual_inv_bound {f : ℝ → ℝ≥0∞}
    (h : ∃ C : ℝ, ∀ᶠ U : ℝ in atTop, f U ≤ ENNReal.ofReal (C / U)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h
  have hr : Tendsto (fun U : ℝ => C / U) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop C
  have htop : Tendsto (fun U : ℝ => ENNReal.ofReal (C / U)) atTop (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall fun _ => zero_le _) hC

/-- Continuum cooling and all fixed positive-fraction first passages, with
the coefficient computed from the exact selected emission kernel. -/
theorem emission_cooling_and_first_passage {g Φ Ω : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω) :
    let c₁ := 2 * (riemannZeta 3).re / (3 * Real.pi ^ 3) + 2 * (riemannZeta 5).re / Real.pi ^ 5
    (∀ T ≥ 0, ∀ ε > 0, Tendsto (fun U =>
      emissionPathLaw g Φ Ω U hg hΩ {sample | ∃ s ∈ Icc 0 T,
        ε < |emissionEnergyFraction g U sample s - (1 + 3 * c₁ * s) ^ (-(2 / 3) : ℝ)|})
        atTop (𝓝 0)) ∧
    (∀ θ, 0 < θ → θ < 1 → ∀ ε > 0, Tendsto (fun U =>
      let t := (θ ^ (-(3 / 2) : ℝ) - 1) / (3 * c₁)
      emissionPathLaw g Φ Ω U hg hΩ {sample | emissionEnergyHitTime g U θ sample ∉
        Icc (ENNReal.ofReal (t - ε)) (ENNReal.ofReal (t + ε))}) atTop (𝓝 0)) := by
  have hc : limitingEmissionMoment 1 =
      2 * (riemannZeta 3).re / (3 * Real.pi ^ 3) + 2 * (riemannZeta 5).re / Real.pi ^ 5 := by
    simpa only [limitingEmissionMoment, pow_one] using bose_drop_first_moment
  constructor
  · intro T hT ε hε
    obtain ⟨C, _, hC⟩ := eventual_emission_energy_uniform_bound hg hΦ hΩ hT hε
    apply tendsto_probability_of_eventual_inv_bound
    refine ⟨C, hC.mono fun U hU => ?_⟩
    simpa only [coolingEnergy, hc] using hU.2
  · intro θ hθ hθ₁ ε hε
    obtain ⟨C, _, hC⟩ := eventual_emission_first_passage_bound hg hΦ hΩ hθ hθ₁ hε
    apply tendsto_probability_of_eventual_inv_bound
    refine ⟨C, hC.mono fun U hU => ?_⟩
    simpa only [coolingThresholdClock, hc] using hU.2

#print axioms emission_energy_admissible
#print axioms emission_hit_time_aemeasurable
#print axioms eventual_emission_first_passage_bound
#print axioms emission_energy_fraction_eq_ratio
#print axioms emission_cooling_and_first_passage

end SixBirdsBH.Replica.Gravitational
