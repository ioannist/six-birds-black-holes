import SixBirdsBH.Replica.Gravitational.HawkingTrialMoments
import Mathlib.Probability.CondVar
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.OptionalStopping

/-! Stopped fluctuations on the emitted spectral history. The drop which
crosses the lower height is included, since the decision uses its pre-jump
height. -/
noncomputable section
open Filter MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SixBirdsBH.Replica.Gravitational

def emissionPrefix : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.piLE

def emissionStoppedDrop (U q : ℝ) (n : ℕ) (path : ℕ → ℝ) : ℝ :=
  if q ≤ path n / U then (path n - path (n + 1)) / U else 0

private theorem measurable_emission_stopped_drop (U q : ℝ) (n : ℕ) :
    Measurable (emissionStoppedDrop U q n) := by
  unfold emissionStoppedDrop
  have hg : MeasurableSet {path : ℕ → ℝ | q ≤ path n / U} := by
    exact measurableSet_le measurable_const (by fun_prop)
  exact Measurable.ite hg (by fun_prop) measurable_const

private theorem emission_stopped_drop_memLp {g Φ Ω U q : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (n : ℕ) :
    MemLp (emissionStoppedDrop U q n) 2 (emissionTrialHistory g Φ Ω U hg hΩ) := by
  letI := emission_trial_history_probability g Φ Ω U hg hΩ
  apply MemLp.mono_exponent
    (memLp_top_of_bound (measurable_emission_stopped_drop U q n).aestronglyMeasurable 1 ?_) le_top
  filter_upwards [emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le] with path hp
  have h0 := sub_nonneg.mpr (hp.2 n.le_succ)
  have h1 : (path n - path (n + 1)) / U ≤ 1 :=
    (div_le_one hU).2 ((sub_le_self _ (hp.1 (n + 1)).1).trans (hp.1 n).2)
  by_cases h : q ≤ path n / U
  · rw [emissionStoppedDrop, if_pos h, Real.norm_of_nonneg (div_nonneg h0 hU.le)]
    exact h1
  · simp [emissionStoppedDrop, h]

theorem emission_stopped_conditional_moment {g Φ Ω U q : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (n : ℕ) {r : ℕ} (hr : 0 < r) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    μ[(emissionStoppedDrop U q n) ^ r | emissionPrefix n] =ᵐ[μ]
      fun path => if q ≤ path n / U then
        emissionTrialStepDuration g U * rescaledDropMoment g Φ Ω U (path n / U) r else 0 := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI := emission_trial_history_probability g Φ Ω U hg hΩ
  let gate (path : ℕ → ℝ) := if q ≤ path n / U then (1 : ℝ) else 0
  let D (path : ℕ → ℝ) := ((path n - path (n + 1)) / U) ^ r
  have hgM : StronglyMeasurable[emissionPrefix n] gate := by
    rw [emissionPrefix, Filtration.piLE_eq_comap_frestrictLe]
    let hn : ↑(Finset.Iic n) := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    have hf : Measurable (fun h : ↑(Finset.Iic n) → ℝ => if q ≤ h hn / U then (1 : ℝ) else 0) := by
      have hg : MeasurableSet {h : ↑(Finset.Iic n) → ℝ | q ≤ h hn / U} :=
        measurableSet_le measurable_const (by fun_prop)
      exact Measurable.ite hg measurable_const measurable_const
    exact (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hi : Integrable D μ := by
    have hm : Measurable D := by unfold D; fun_prop
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le] with path hp
    have h0 := sub_nonneg.mpr (hp.2 n.le_succ)
    have h1 : (path n - path (n + 1)) / U ≤ 1 :=
      (div_le_one hU).2 ((sub_le_self _ (hp.1 (n + 1)).1).trans (hp.1 n).2)
    rw [show D path = ((path n - path (n + 1)) / U) ^ r by rfl,
      Real.norm_of_nonneg (pow_nonneg (div_nonneg h0 hU.le) _)]
    exact pow_le_one₀ (div_nonneg h0 hU.le) h1
  have hEq : emissionStoppedDrop U q n ^ r = gate * D := by
    funext path
    by_cases h : q ≤ path n / U <;> simp [emissionStoppedDrop, gate, D, h, zero_pow hr.ne']
  have hgi : Integrable (gate * D) μ := by
    apply hi.bdd_mul ((hgM.mono (emissionPrefix.le n)).aestronglyMeasurable) (c := 1)
    exact Eventually.of_forall fun path => by
      by_cases h : q ≤ path n / U <;> simp [gate, h]
  have hcond := emission_history_conditional_moment (Φ := Φ) hg hΩ hU n hr
  change μ[D | MeasurableSpace.comap (frestrictLe (π := fun _ : ℕ => ℝ) n) inferInstance]
    =ᵐ[μ] _ at hcond
  have hspace : emissionPrefix n =
      MeasurableSpace.comap (frestrictLe (π := fun _ : ℕ => ℝ) n) inferInstance :=
    Filtration.piLE_eq_comap_frestrictLe n
  rw [← hspace] at hcond
  change μ[emissionStoppedDrop U q n ^ r | emissionPrefix n] =ᵐ[μ] _
  rw [hEq]
  refine (condExp_mul_of_stronglyMeasurable_left hgM hgi hi).trans ?_
  filter_upwards [hcond] with path hp
  change gate path * μ[D | emissionPrefix n] path = _
  rw [hp]
  by_cases h : q ≤ path n / U <;> simp [gate, h]

theorem emission_stopped_second_moment_bound {g Φ Ω U q : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (hq : 0 < q) (hmin : 1 ≤ U * q) (n : ℕ) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    μ[(emissionStoppedDrop U q n) ^ 2 | emissionPrefix n] ≤ᵐ[μ]
      fun _ => emissionTrialStepDuration g U * (5 * (31 / 1890) / (4 * U)) := by
  have hc := emission_stopped_conditional_moment (q := q) (Φ := Φ) hg hΩ hU n (r := 2) (by decide)
  have hδ := (emission_trial_step_duration_bound hg hU).1
  filter_upwards [hc, emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le] with path hp hlegal
  rw [hp]
  by_cases h : q ≤ path n / U
  · rw [if_pos h]
    have hmul : 1 ≤ U * (path n / U) := hmin.trans (mul_le_mul_of_nonneg_left h hU.le)
    exact mul_le_mul_of_nonneg_left ((emission_scaled_variation_bound hg hΩ hU
      ⟨hq.trans_le h, (div_le_one hU).2 (hlegal.1 n).2⟩ hmul).2) hδ.le
  · rw [if_neg h]
    positivity

/-- The signed centered sum enters the path identity with a positive sign
when the mean drop is subtracted. -/
def emissionCenteredSum (g Φ Ω U q : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) (n : ℕ) : (ℕ → ℝ) → ℝ :=
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  ∑ j ∈ Finset.range n, (μ[emissionStoppedDrop U q j | emissionPrefix j] - emissionStoppedDrop U q j)

private theorem emission_stopped_drop_adapted {U q : ℝ} (n : ℕ) :
    StronglyMeasurable[emissionPrefix (n + 1)] (emissionStoppedDrop U q n) := by
  rw [emissionPrefix, Filtration.piLE_eq_comap_frestrictLe]
  let hn : ↑(Finset.Iic (n + 1)) := ⟨n, Finset.mem_Iic.mpr n.le_succ⟩
  let hs : ↑(Finset.Iic (n + 1)) := ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
  let f (h : ↑(Finset.Iic (n + 1)) → ℝ) := if q ≤ h hn / U then (h hn - h hs) / U else 0
  have hg : MeasurableSet {h : ↑(Finset.Iic (n + 1)) → ℝ | q ≤ h hn / U} :=
    measurableSet_le measurable_const (by fun_prop)
  have hf : Measurable f := Measurable.ite hg (by fun_prop) measurable_const
  exact (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

theorem emission_centered_martingale {g Φ Ω U q : ℝ} (hg : 0 < g) (hΩ : 0 < Ω) (hU : 0 < U) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    Martingale (emissionCenteredSum g Φ Ω U q hg hΩ) emissionPrefix μ ∧
      ∀ n, MemLp (emissionCenteredSum g Φ Ω U q hg hΩ n) 2 μ := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI : IsProbabilityMeasure μ := emission_trial_history_probability g Φ Ω U hg hΩ
  let D := emissionStoppedDrop U q
  let M := emissionCenteredSum g Φ Ω U q hg hΩ
  have hD (j : ℕ) : MemLp (D j) 2 μ :=
    emission_stopped_drop_memLp (Φ := Φ) hg hΩ hU j
  have hlp (n : ℕ) : MemLp (M n) 2 μ := by
    unfold M emissionCenteredSum
    exact memLp_finset_sum' _ (fun j _ => (hD j).condExp.sub (hD j))
  refine ⟨martingale_of_condExp_sub_eq_zero_nat ?_ (fun n => (hlp n).integrable one_le_two) ?_, hlp⟩
  · intro n
    unfold emissionCenteredSum
    apply Finset.stronglyMeasurable_sum
    intro j hj
    have hle : j + 1 ≤ n := Finset.mem_range.mp hj
    exact (stronglyMeasurable_condExp.mono (emissionPrefix.mono (j.le_succ.trans hle))).sub
      ((emission_stopped_drop_adapted j).mono (emissionPrefix.mono hle))
  · intro j
    have hs : M (j + 1) - M j = μ[D j | emissionPrefix j] - D j := by
      unfold M emissionCenteredSum
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    rw [hs]
    refine (condExp_sub integrable_condExp ((hD j).integrable one_le_two) _).trans ?_
    rw [condExp_of_stronglyMeasurable (emissionPrefix.le j)
      stronglyMeasurable_condExp integrable_condExp, sub_self]

private theorem integral_centered_step_sq {g Φ Ω U q : ℝ} (hg : 0 < g)
    (hΩ : 0 < Ω) (hU : 0 < U) (hq : 0 < q) (hmin : 1 ≤ U * q) (n : ℕ) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    let M := emissionCenteredSum g Φ Ω U q hg hΩ
    (∫ path, (M (n + 1) path - M n path) ^ 2 ∂μ) ≤
      emissionTrialStepDuration g U * (5 * (31 / 1890) / (4 * U)) := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI : IsProbabilityMeasure μ := emission_trial_history_probability g Φ Ω U hg hΩ
  let M := emissionCenteredSum g Φ Ω U q hg hΩ
  let D := emissionStoppedDrop U q n
  let m := emissionPrefix n
  let B := emissionTrialStepDuration g U * (5 * (31 / 1890) / (4 * U))
  have hD : MemLp D 2 μ := emission_stopped_drop_memLp (Φ := Φ) hg hΩ hU n
  have hm : m ≤ MeasurableSpace.pi (X := fun _ : ℕ => ℝ) := emissionPrefix.le n
  have hstep : M (n + 1) - M n = μ[D | m] - D := by
    unfold M emissionCenteredSum
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hfactor : (fun path => (M (n + 1) path - M n path) ^ 2) =
      (D - μ[D | m]) ^ 2 := by
    funext path
    change (M (n + 1) - M n) path ^ 2 = _
    rw [hstep]
    simp only [Pi.pow_apply, Pi.sub_apply]
    ring
  change (∫ path, (M (n + 1) path - M n path) ^ 2 ∂μ) ≤ B
  rw [hfactor, ← integral_condExp (f := (D - μ[D | m]) ^ 2) hm, ← condVar]
  have hv : Var[D; μ | m] ≤ᵐ[μ] fun _ => B :=
    (condVar_ae_le_condExp_sq hm hD).trans
      (emission_stopped_second_moment_bound (Φ := Φ) hg hΩ hU hq hmin n)
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
    integral_mono_ae integrable_condVar (integrable_const B) hv

private theorem integral_emission_centered_sq {g Φ Ω U q : ℝ} (hg : 0 < g)
    (hΩ : 0 < Ω) (hU : 0 < U) (hq : 0 < q) (hmin : 1 ≤ U * q) (n : ℕ) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    let M := emissionCenteredSum g Φ Ω U q hg hΩ
    (∫ path, M n path ^ 2 ∂μ) ≤
      (n : ℝ) * (emissionTrialStepDuration g U * (5 * (31 / 1890) / (4 * U))) := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI : IsProbabilityMeasure μ := emission_trial_history_probability g Φ Ω U hg hΩ
  let M := emissionCenteredSum g Φ Ω U q hg hΩ
  let B := emissionTrialStepDuration g U * (5 * (31 / 1890) / (4 * U))
  obtain ⟨hmart, hlp⟩ := emission_centered_martingale (Φ := Φ) (q := q) hg hΩ hU
  change (∫ path, M n path ^ 2 ∂μ) ≤ (n : ℝ) * B
  induction n with
  | zero => simp [M, emissionCenteredSum]
  | succ n ih =>
    let Δ := M (n + 1) - M n
    have hΔ : MemLp Δ 2 μ := (hlp (n + 1)).sub (hlp n)
    have hcross : Integrable (M n * Δ) μ := memLp_one_iff_integrable.1 (hΔ.mul (hlp n))
    have hmean : μ[Δ | emissionPrefix n] =ᵐ[μ] 0 := by
      refine (condExp_sub (hmart.integrable _) (hmart.integrable _) _).trans ?_
      filter_upwards [hmart.2 n (n + 1) n.le_succ, hmart.2 n n le_rfl] with path hp hn
      simp [hp, hn]
    have hcancel : (∫ path, (M n * Δ) path ∂μ) = 0 := by
      rw [← integral_condExp (emissionPrefix.le n)]
      calc
        _ = ∫ path, (M n * μ[Δ | emissionPrefix n]) path ∂μ :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
            (hmart.stronglyMeasurable n) hcross (hΔ.integrable one_le_two))
        _ = 0 := by
          rw [integral_congr_ae (EventuallyEq.rfl.mul hmean), mul_zero]
          simp
    have hsq : (fun path => M (n + 1) path ^ 2) =
        M n ^ 2 + (2 : ℝ) • (M n * Δ) + Δ ^ 2 := by
      funext path
      simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Δ, smul_eq_mul]
      ring
    have hd := integral_centered_step_sq (Φ := Φ) hg hΩ hU hq hmin n
    change (∫ path, Δ path ^ 2 ∂μ) ≤ B at hd
    have hMn : Integrable (M n ^ 2) μ := (hlp n).integrable_sq
    have hDn : Integrable (Δ ^ 2) μ := hΔ.integrable_sq
    have hcross0 : (∫ path, ((2 : ℝ) • (M n * Δ)) path ∂μ) = 0 := by
      calc
        _ = (2 : ℝ) • ∫ path, (M n * Δ) path ∂μ := integral_smul _ _
        _ = 0 := by rw [hcancel, smul_zero]
    rw [hsq, integral_add' (hMn.add (hcross.smul (2 : ℝ))) hDn,
      integral_add' hMn (hcross.smul (2 : ℝ)),
      hcross0, add_zero, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih hd

/-- Quadratic maximal bound for the stopped, centered jump sum on the actual
spectral history over any finite number of trials. -/
theorem emission_stopped_fluctuation {g Φ Ω U q ε : ℝ} (hg : 0 < g) (hΩ : 0 < Ω)
    (hU : 0 < U) (hq : 0 < q) (hmin : 1 ≤ U * q) (hε : 0 < ε) (n : ℕ) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    let M := emissionCenteredSum g Φ Ω U q hg hΩ
    ENNReal.ofReal (ε ^ 2) * μ {path | ∃ j ≤ n, ε ≤ |M j path|} ≤
      ENNReal.ofReal ((n : ℝ) * (emissionTrialStepDuration g U * (5 * (31 / 1890) / (4 * U)))) := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  letI : IsProbabilityMeasure μ := emission_trial_history_probability g Φ Ω U hg hΩ
  let M := emissionCenteredSum g Φ Ω U q hg hΩ
  let T (j : ℕ) (path : ℕ → ℝ) := M j path ^ 2
  obtain ⟨hmart, hlp⟩ := emission_centered_martingale (Φ := Φ) (q := q) hg hΩ hU
  have hsub : Submartingale T emissionPrefix μ := by
    refine ⟨fun j => (hmart.stronglyMeasurable j).pow 2, ?_, fun j => (hlp j).integrable_sq⟩
    intro i j hij
    have hvar := condVar_ae_eq_condExp_sq_sub_sq_condExp (emissionPrefix.le i) (hlp j)
    have hnon := condExp_nonneg (μ := μ) (m := emissionPrefix i)
      (f := (M j - μ[M j | emissionPrefix i]) ^ 2) (Eventually.of_forall fun x => sq_nonneg _)
    filter_upwards [hvar, hnon, hmart.2 i j hij] with path hv hp hm
    change 0 ≤ (Var[M j; μ | emissionPrefix i]) path at hp
    change (Var[M j; μ | emissionPrefix i]) path = _ at hv
    simp only [Pi.sub_apply, Pi.pow_apply, hm] at hv
    change M i path ^ 2 ≤ μ[M j ^ 2 | emissionPrefix i] path
    linarith
  let c : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  let S := {path | (c : ℝ) ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun j => T j path)}
  have hset : {path | ∃ j ≤ n, ε ≤ |M j path|} ⊆ S := by
    rintro path ⟨j, hj, hlarge⟩
    have hsq : ε ^ 2 ≤ T j path := by
      change ε ^ 2 ≤ M j path ^ 2
      rw [← sq_abs (M j path)]
      exact pow_le_pow_left₀ hε.le hlarge _
    exact hsq.trans (Finset.le_sup' (fun k => T k path) (Finset.mem_range.mpr (by omega : j < n + 1)))
  have hnon : 0 ≤ T := fun _ _ => sq_nonneg _
  have hmax := maximal_ineq hsub hnon (ε := c) n
  calc
    _ ≤ ENNReal.ofReal (ε ^ 2) * μ S :=
      mul_le_mul_right (measure_mono hset) _
    _ ≤ ENNReal.ofReal (∫ path in S, T n path ∂μ) := by
      change ENNReal.ofReal (c : ℝ) * μ S ≤ _
      simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.smul_def, smul_eq_mul] using hmax
    _ ≤ ENNReal.ofReal (∫ path, T n path ∂μ) :=
      ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hlp n).integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _))
    _ ≤ _ := ENNReal.ofReal_le_ofReal (integral_emission_centered_sq (Φ := Φ) hg hΩ hU hq hmin n)

#print axioms emission_stopped_conditional_moment
#print axioms emission_stopped_second_moment_bound
#print axioms emission_centered_martingale
#print axioms emission_stopped_fluctuation

end SixBirdsBH.Replica.Gravitational
