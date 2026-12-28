import SixBirdsBH.Replica.Gravitational.HawkingDropKernel
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! Uniformization of the selected compact-state emission generator.
A trial yields a positive spectral drop at the exact rate density divided
by the trial frequency. Unused probability is assigned to the zero drop. -/
noncomputable section
open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

def emissionTrialFrequency (g U : ℝ) : ℝ :=
  1 + g ^ 2 * (U ^ 4 + U ^ 2 / 4) * limitingEmissionMoment 0

private theorem limiting_bose_drop_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ limitingBoseDrop x := by
  have hb : 0 < emissionBose (2 * Real.pi * x) :=
    one_div_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  unfold limitingBoseDrop
  positivity

private theorem bose_total_integrable : IntegrableOn limitingBoseDrop (Ioi 0) := by
  simpa only [pow_zero, one_mul] using limiting_bose_moments_integrable 0

private theorem bose_drop_nonneg_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] limitingBoseDrop := by
  change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ limitingBoseDrop x
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun _ hx => limiting_bose_drop_nonneg hx

theorem emission_trial_frequency_pos (g U : ℝ) : 0 < emissionTrialFrequency g U := by
  have h : 0 ≤ limitingEmissionMoment 0 := by
    simpa only [limitingEmissionMoment, pow_zero, one_mul] using
      integral_nonneg_of_ae bose_drop_nonneg_ae
  unfold emissionTrialFrequency
  positivity

private def trialDropDensity (g Φ Ω U u x : ℝ) : ℝ≥0∞ :=
  if u ∈ Icc 0 U then
    ENNReal.ofReal (sourceDropRate g Φ Ω u x / emissionTrialFrequency g U)
  else 0

private theorem trial_drop_density_measurable (g Φ Ω U : ℝ) :
    Measurable (Function.uncurry (trialDropDensity g Φ Ω U)) := by
  change Measurable (fun p : ℝ × ℝ =>
    if p.1 ∈ Icc 0 U then ENNReal.ofReal
      (sourceDropRate g Φ Ω p.1 p.2 / emissionTrialFrequency g U) else 0)
  exact Measurable.ite (measurable_fst measurableSet_Icc)
    ((source_drop_joint_measurable g Φ Ω).div_const _).ennreal_ofReal measurable_const

private def acceptedDropTrial (g Φ Ω U : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ (volume.restrict (Ioi (0 : ℝ)))).withDensity (trialDropDensity g Φ Ω U)

private theorem accepted_drop_trial_apply (g Φ Ω U u : ℝ) (s : Set ℝ) :
    acceptedDropTrial g Φ Ω U u s =
      ∫⁻ x in s, trialDropDensity g Φ Ω U u x ∂(volume.restrict (Ioi (0 : ℝ))) := by
  rw [acceptedDropTrial, Kernel.withDensity_apply' _ (trial_drop_density_measurable _ _ _ _),
    Kernel.const_apply]

private theorem accepted_drop_mass_le_one {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (u : ℝ) :
    acceptedDropTrial g Φ Ω U u univ ≤ 1 := by
  rw [accepted_drop_trial_apply, Measure.restrict_univ]
  by_cases hu : u ∈ Icc 0 U
  · let trialRate := emissionTrialFrequency g U
    let c := g ^ 2 * (U ^ 4 + U ^ 2 / 4) / trialRate
    have hRate := emission_trial_frequency_pos g U
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hcomp (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
        trialDropDensity g Φ Ω U u x ≤ ENNReal.ofReal (c * limitingBoseDrop x) := by
      rw [trialDropDensity, if_pos hu]
      apply ENNReal.ofReal_le_ofReal
      have h := (source_drop_compact_majorant (Φ := Φ) hg hΩ hu.1 hu.2 hx).2
      calc
        _ ≤ (g ^ 2 * (U ^ 4 + U ^ 2 / 4) * limitingBoseDrop x) / trialRate :=
          div_le_div_of_nonneg_right h hRate.le
        _ = _ := by dsimp [c]; ring
    calc
      _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c * limitingBoseDrop x) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall hcomp))
      _ = ENNReal.ofReal (c * limitingEmissionMoment 0) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (bose_total_integrable.const_mul c)
          (bose_drop_nonneg_ae.mono fun _ hx => mul_nonneg hc hx),
          integral_const_mul]
        simp only [limitingEmissionMoment, pow_zero, one_mul]
      _ ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [c]
        rw [div_mul_eq_mul_div, div_le_one hRate]
        unfold emissionTrialFrequency
        linarith
  · simp [trialDropDensity, hu]

private def rejectedDropTrial (g Φ Ω U : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ (Measure.dirac 0)).withDensity
    (fun u _ => 1 - acceptedDropTrial g Φ Ω U u univ)

private theorem rejected_drop_trial_measure (g Φ Ω U u : ℝ) :
    rejectedDropTrial g Φ Ω U u = (1 - acceptedDropTrial g Φ Ω U u univ) • Measure.dirac 0 := by
  have hm : Measurable (Function.uncurry
      (fun u (_ : ℝ) => 1 - acceptedDropTrial g Φ Ω U u univ)) :=
    measurable_const.sub ((acceptedDropTrial g Φ Ω U).measurable_coe MeasurableSet.univ |>.comp
      measurable_fst)
  rw [rejectedDropTrial, Kernel.withDensity_apply _ hm, Kernel.const_apply, withDensity_const]

def emissionTrialKernel (g Φ Ω U : ℝ) : Kernel ℝ ℝ :=
  acceptedDropTrial g Φ Ω U + rejectedDropTrial g Φ Ω U

theorem emission_trial_markov {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) :
    IsMarkovKernel (emissionTrialKernel g Φ Ω U) := by
  constructor
  intro u
  constructor
  rw [emissionTrialKernel, Kernel.add_apply, rejected_drop_trial_measure,
    Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le (accepted_drop_mass_le_one hg hΩ u)

/-- Every measurable positive-drop event sees precisely the original
intensity divided by the trial frequency. -/
theorem emission_trial_positive_row (g Φ Ω U u : ℝ) (hu : u ∈ Icc 0 U)
    (s : Set ℝ) (hs : MeasurableSet s) (hpos : s ⊆ Ioi 0) :
    emissionTrialKernel g Φ Ω U u s =
      ∫⁻ x in s, ENNReal.ofReal (sourceDropRate g Φ Ω u x / emissionTrialFrequency g U) := by
  rw [emissionTrialKernel, Kernel.add_apply, rejected_drop_trial_measure, Measure.add_apply,
    Measure.smul_apply, Measure.dirac_apply' _ hs,
    Set.indicator_of_notMem (show (0 : ℝ) ∉ s from fun h =>
      (lt_irrefl (0 : ℝ)) (hpos h)),
    smul_eq_mul, mul_zero, add_zero, accepted_drop_trial_apply,
    Measure.restrict_restrict hs, inter_eq_left.mpr hpos]
  simp [trialDropDensity, hu]

/-- Rejected trials contribute zero to any observable vanishing at zero.
This identifies the true positive-jump part of the one-trial expectation. -/
theorem emission_trial_lintegral (g Φ Ω U u : ℝ) (hu : u ∈ Icc 0 U)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hzero : f 0 = 0) :
    ∫⁻ x, f x ∂emissionTrialKernel g Φ Ω U u =
      ∫⁻ x in Ioi 0, ENNReal.ofReal
        (sourceDropRate g Φ Ω u x / emissionTrialFrequency g U) * f x := by
  have hd : Measurable (trialDropDensity g Φ Ω U u) :=
    (trial_drop_density_measurable g Φ Ω U).comp
      (measurable_const.prodMk measurable_id)
  rw [emissionTrialKernel, Kernel.add_apply, lintegral_add_measure,
    rejected_drop_trial_measure, lintegral_smul_measure, lintegral_dirac, hzero,
    smul_eq_mul, mul_zero, add_zero, acceptedDropTrial,
    Kernel.withDensity_apply _ (trial_drop_density_measurable g Φ Ω U), Kernel.const_apply,
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  simp [trialDropDensity, hu, Pi.mul_apply]

theorem emission_trial_drop_support (g Φ Ω U u : ℝ) (hu : u ∈ Icc 0 U) :
    emissionTrialKernel g Φ Ω U u (Icc 0 u)ᶜ = 0 := by
  have hs : MeasurableSet (Icc 0 u)ᶜ := measurableSet_Icc.compl
  have hn : (0 : ℝ) ∉ (Icc 0 u)ᶜ := not_not.mpr ⟨le_rfl, hu.1⟩
  rw [emissionTrialKernel, Kernel.add_apply, rejected_drop_trial_measure, Measure.add_apply,
    Measure.smul_apply, Measure.dirac_apply' _ hs, Set.indicator_of_notMem hn, smul_eq_mul,
    mul_zero, add_zero, accepted_drop_trial_apply]
  apply lintegral_eq_zero_of_ae_eq_zero
  change ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))).restrict (Icc 0 u)ᶜ,
    trialDropDensity g Φ Ω U u x = 0
  rw [ae_restrict_iff' hs]
  apply Eventually.of_forall
  intro x hx
  have h : ¬ (0 < x ∧ x < u) := fun h => hx ⟨h.1.le, h.2.le⟩
  simp [trialDropDensity, sourceDropRate, hu, h]

/-- The first and higher positive moments include rejected trials with their
zero contribution and recover exactly the rate-weighted physical moments. -/
theorem emission_trial_moment {g Φ Ω U u : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (hu : u ∈ Icc 0 U)
    {r : ℕ} (hr : 0 < r) :
    (∫ x, x ^ r ∂emissionTrialKernel g Φ Ω U u) =
      (∫ x in Ioi 0, x ^ r * sourceDropRate g Φ Ω u x) / emissionTrialFrequency g U := by
  have hν : ∀ᵐ x ∂emissionTrialKernel g Φ Ω U u, x ∈ Icc 0 u := by
    change Icc 0 u ∈ ae (emissionTrialKernel g Φ Ω U u)
    exact mem_ae_iff.mpr (emission_trial_drop_support g Φ Ω U u hu)
  let c := g ^ 2 * (U ^ 4 + U ^ 2 / 4)
  have hdom (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      0 ≤ x ^ r * sourceDropRate g Φ Ω u x ∧
        x ^ r * sourceDropRate g Φ Ω u x ≤ c * (x ^ r * limitingBoseDrop x) := by
    have h := source_drop_compact_majorant (Φ := Φ) hg hΩ hu.1 hu.2 hx
    have hx0 : 0 < x := hx
    have hxpow := pow_nonneg hx0.le r
    refine ⟨mul_nonneg hxpow h.1, ?_⟩
    calc
      _ ≤ x ^ r * (c * limitingBoseDrop x) := mul_le_mul_of_nonneg_left h.2 hxpow
      _ = _ := by ring
  have hmeas : Measurable (sourceDropRate g Φ Ω u) :=
    (source_drop_joint_measurable g Φ Ω).comp (measurable_const.prodMk measurable_id)
  have hint : IntegrableOn (fun x => x ^ r * sourceDropRate g Φ Ω u x) (Ioi 0) := by
    apply ((limiting_bose_moments_integrable r).const_mul c).mono'
      ((measurable_id.pow_const r).mul hmeas).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change ‖x ^ r * sourceDropRate g Φ Ω u x‖ ≤ _
    rw [Real.norm_of_nonneg (hdom x hx).1]
    exact (hdom x hx).2
  have hrate := emission_trial_frequency_pos g U
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x => x ^ r * sourceDropRate g Φ Ω u x / emissionTrialFrequency g U :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => div_nonneg (hdom x hx).1 hrate.le
  have he (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (sourceDropRate g Φ Ω u x / emissionTrialFrequency g U) *
        ENNReal.ofReal (x ^ r) =
        ENNReal.ofReal (x ^ r * sourceDropRate g Φ Ω u x / emissionTrialFrequency g U) := by
    rw [← ENNReal.ofReal_mul (div_nonneg
      (source_drop_compact_majorant (Φ := Φ) hg hΩ hu.1 hu.2 hx).1 hrate.le)]
    congr 1
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (hν.mono fun _ hx => pow_nonneg hx.1 r)
    ((measurable_id.pow_const r).aestronglyMeasurable),
    emission_trial_lintegral g Φ Ω U u hu (f := fun x => ENNReal.ofReal (x ^ r))
      ((measurable_id.pow_const r).ennreal_ofReal)
      (by simp [zero_pow hr.ne'])]
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono he),
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_div]

def emissionStateTrial (g Φ Ω U : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ emissionTrialKernel g Φ Ω U).map (fun p : ℝ × ℝ => p.1 - p.2)

theorem emission_state_trial_markov {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) :
    IsMarkovKernel (emissionStateTrial g Φ Ω U) := by
  letI : IsMarkovKernel (emissionTrialKernel g Φ Ω U) := emission_trial_markov hg hΩ
  unfold emissionStateTrial
  exact Kernel.IsMarkovKernel.map _ (measurable_fst.sub measurable_snd)

theorem emission_state_decreases {g Φ Ω U u : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hu : u ∈ Icc 0 U) :
    emissionStateTrial g Φ Ω U u (Icc 0 u)ᶜ = 0 := by
  letI : IsMarkovKernel (emissionTrialKernel g Φ Ω U) := emission_trial_markov hg hΩ
  have hf : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hs : MeasurableSet (Icc 0 u)ᶜ := measurableSet_Icc.compl
  rw [emissionStateTrial, Kernel.map_apply' _ hf _ hs,
    Kernel.id_prod_apply' _ _ (hf hs)]
  have he : Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' (Icc 0 u)ᶜ) =
      (Icc 0 u)ᶜ := by
    ext x
    change (¬ (0 ≤ u - x ∧ u - x ≤ u)) ↔ ¬ (0 ≤ x ∧ x ≤ u)
    constructor <;> intro hn h <;> exact hn ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  rw [he, emission_trial_drop_support g Φ Ω U u hu]

def emissionHistoryStep (g Φ Ω U : ℝ) (n : ℕ) :
    Kernel (↑(Finset.Iic n) → ℝ) ℝ :=
  (emissionStateTrial g Φ Ω U).comap
    (fun h => h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

instance (g Φ Ω U : ℝ) (n : ℕ) [IsMarkovKernel (emissionStateTrial g Φ Ω U)] :
    IsMarkovKernel (emissionHistoryStep g Φ Ω U n) := by
  unfold emissionHistoryStep
  infer_instance

def emissionTrialHistory (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) : Measure (ℕ → ℝ) :=
  letI : IsMarkovKernel (emissionStateTrial g Φ Ω U) := emission_state_trial_markov hg hΩ
  Kernel.trajMeasure (Measure.dirac U) (emissionHistoryStep g Φ Ω U)

theorem emission_trial_history_probability (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) :
    IsProbabilityMeasure (emissionTrialHistory g Φ Ω U hg hΩ) := by
  letI : IsMarkovKernel (emissionStateTrial g Φ Ω U) := emission_state_trial_markov hg hΩ
  unfold emissionTrialHistory
  infer_instance

/-- The joint law of the retained prefix and the next state is the prefix
law composed with the same thinning kernel. -/
theorem emission_trial_history_step (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) (n : ℕ) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    μ.map (frestrictLe n) ⊗ₘ emissionHistoryStep g Φ Ω U n =
      μ.map (fun x => (frestrictLe n x, x (n + 1))) := by
  letI : IsMarkovKernel (emissionStateTrial g Φ Ω U) := emission_state_trial_markov hg hΩ
  let κ := emissionHistoryStep g Φ Ω U
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => ℝ) (μ₀ := Measure.dirac U) (κ := κ) (a := n)
  simpa only [κ, emissionTrialHistory] using h

theorem emission_trial_history_initial (g Φ Ω U : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) :
    ∀ᵐ path ∂emissionTrialHistory g Φ Ω U hg hΩ, path 0 = U := by
  letI : IsMarkovKernel (emissionStateTrial g Φ Ω U) := emission_state_trial_markov hg hΩ
  let κ := emissionHistoryStep g Φ Ω U
  let h0 : ↑(Finset.Iic 0) := ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  have hmap :
      (emissionTrialHistory g Φ Ω U hg hΩ).map (frestrictLe 0) =
        (Measure.dirac U).map (MeasurableEquiv.piUnique (fun _ : ↑(Finset.Iic 0) => ℝ)).symm := by
    change (Kernel.trajMeasure (X := fun _ : ℕ => ℝ) (Measure.dirac U) κ).map (frestrictLe 0) = _
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe _ _, Kernel.partialTraj_self, Measure.id_comp]
  have happly : MeasurableSet {h : ↑(Finset.Iic 0) → ℝ | h h0 = U} := by
    change MeasurableSet ((fun h : ↑(Finset.Iic 0) → ℝ => h h0) ⁻¹' ({U} : Set ℝ))
    exact (measurable_pi_apply h0) (measurableSet_singleton U)
  apply (ae_map_iff (measurable_frestrictLe (X := fun _ : ℕ => ℝ) 0).aemeasurable happly).mp
  rw [hmap]
  apply (ae_map_iff (MeasurableEquiv.measurable _).aemeasurable happly).mpr
  have hdirac : ∀ᵐ u ∂Measure.dirac U, u = U :=
    (ae_dirac_iff (measurableSet_singleton U)).2 rfl
  filter_upwards [hdirac] with u hu
  simpa using hu

/-- Every trial history stays in the admitted interval and decreases,
all at once on one probability-one event. -/
theorem emission_trial_history_decreases {g Φ Ω U : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 ≤ U) :
    ∀ᵐ path ∂emissionTrialHistory g Φ Ω U hg hΩ,
      (∀ n, path n ∈ Icc 0 U) ∧ Antitone path := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI : IsProbabilityMeasure μ := emission_trial_history_probability g Φ Ω U hg hΩ
  letI : IsMarkovKernel (emissionStateTrial g Φ Ω U) := emission_state_trial_markov hg hΩ
  have hs : ∀ n : ℕ, ∀ᵐ path ∂μ, path n ∈ Icc 0 U ∧ path (n + 1) ∈ Icc 0 (path n) := by
    have hstep (n : ℕ) (hin : ∀ᵐ path ∂μ, path n ∈ Icc 0 U) :
        ∀ᵐ path ∂μ, path n ∈ Icc 0 U ∧ path (n + 1) ∈ Icc 0 (path n) := by
      let hn : ↑(Finset.Iic n) := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
      let j (p : ℕ → ℝ) := (frestrictLe n p, p (n + 1))
      have hj : Measurable j := (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
      let S : Set ((↑(Finset.Iic n) → ℝ) × ℝ) := {p | p.1 hn ∈ Icc 0 U ∧ p.2 ∈ Icc 0 (p.1 hn)}
      have hm : Measurable fun p : (↑(Finset.Iic n) → ℝ) × ℝ => p.1 hn :=
        (measurable_pi_apply hn).comp measurable_fst
      have hS : MeasurableSet S := (hm measurableSet_Icc).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd hm))
      have hin' : ∀ᵐ h ∂μ.map (frestrictLe n), h hn ∈ Icc 0 U :=
        (ae_map_iff (measurable_frestrictLe n).aemeasurable
          ((measurable_pi_apply hn) measurableSet_Icc)).2 hin
      suffices h : μ.map j Sᶜ = 0 by
        rw [Measure.map_apply hj hS.compl] at h
        change j ⁻¹' S ∈ ae μ
        rwa [mem_ae_iff, ← preimage_compl]
      rw [← emission_trial_history_step g Φ Ω U hg hΩ n, Measure.compProd_apply hS.compl]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hin'] with h hh
      have he : Prod.mk h ⁻¹' Sᶜ = (Icc 0 (h hn))ᶜ := by
        ext z
        change ¬ (h hn ∈ Icc 0 U ∧ z ∈ Icc 0 (h hn)) ↔ ¬ (z ∈ Icc 0 (h hn))
        simp [hh]
      rw [he]
      exact emission_state_decreases hg hΩ hh
    intro n
    induction n with
    | zero =>
      apply hstep 0
      filter_upwards [emission_trial_history_initial g Φ Ω U hg hΩ] with path hp
      rw [hp]
      exact ⟨hU, le_rfl⟩
    | succ n ih =>
      apply hstep (n + 1)
      filter_upwards [ih] with path hp
      exact ⟨hp.2.1, hp.2.2.trans hp.1.2⟩
  filter_upwards [ae_all_iff.2 hs] with path hp
  exact ⟨fun n => (hp n).1, antitone_nat_of_succ_le fun n => (hp n).2.2⟩

#print axioms emission_trial_frequency_pos
#print axioms emission_trial_markov
#print axioms emission_trial_positive_row
#print axioms emission_trial_lintegral
#print axioms emission_trial_drop_support
#print axioms emission_trial_moment
#print axioms emission_state_trial_markov
#print axioms emission_state_decreases
#print axioms emission_trial_history_probability
#print axioms emission_trial_history_step
#print axioms emission_trial_history_initial
#print axioms emission_trial_history_decreases

end SixBirdsBH.Replica.Gravitational
