import SixBirdsBH.Replica.Gravitational.HawkingCooling
import SixBirdsBH.Replica.Gravitational.HawkingTrialFluctuations

/-! Comparison on deterministic trial indices, on a single good event for
the whole path. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace SixBirdsBH.Replica.Gravitational

theorem emission_trial_comparison_on_good_event {g Φ Ω U q T ε η : ℝ} (hg : 0 < g)
    (hΩ : 0 < Ω) (hU : 0 < U) (hq : 0 < q) (hε : 0 < ε) (hη : 0 ≤ η) (N : ℕ)
    (hT : (N : ℝ) * emissionTrialStepDuration g U ≤ T)
    (hdrift : ∀ y ∈ Icc q 1, |rescaledDropMoment g Φ Ω U y 1 -
      limitingEmissionMoment 1 * y ^ 4| ≤ η)
    (hseparate : let a := limitingEmissionMoment 1
      let E := ε + T * (4 * a * ε + η + 4 * a ^ 2 * emissionTrialStepDuration g U) *
        Real.exp (4 * a * T)
      ∀ s ∈ Icc 0 T, q + E ≤ coolingHeight a s) :
    let μ := emissionTrialHistory g Φ Ω U hg hΩ
    let M := emissionCenteredSum g Φ Ω U q hg hΩ
    let a := limitingEmissionMoment 1
    let δ := emissionTrialStepDuration g U
    let E := ε + T * (4 * a * ε + η + 4 * a ^ 2 * δ) * Real.exp (4 * a * T)
    ∀ᵐ path ∂μ, (∀ j ≤ N, |M j path| ≤ ε) →
      ∀ n ≤ N, |path n / U - coolingHeight a ((n : ℝ) * δ)| ≤ E := by
  let μ := emissionTrialHistory g Φ Ω U hg hΩ
  let M := emissionCenteredSum g Φ Ω U q hg hΩ
  let a := limitingEmissionMoment 1
  let δ := emissionTrialStepDuration g U
  let E := ε + T * (4 * a * ε + η + 4 * a ^ 2 * δ) * Real.exp (4 * a * T)
  let D := emissionStoppedDrop U q
  have ha : 0 < a := limiting_emission_moment_pos 1
  have hδ : 0 < δ := (emission_trial_step_duration_bound hg hU).1
  have hC : 0 ≤ 4 * a * ε + η + 4 * a ^ 2 * δ := by positivity
  have hcond : ∀ᵐ path ∂μ, ∀ j : ℕ,
      (μ[D j | emissionPrefix j]) path = if q ≤ path j / U then
        δ * rescaledDropMoment g Φ Ω U (path j / U) 1 else 0 := by
    rw [ae_all_iff]
    intro j
    have h := emission_stopped_conditional_moment (q := q) (Φ := Φ) hg hΩ hU j (r := 1) (by decide)
    simpa only [pow_one] using h
  filter_upwards [emission_trial_history_initial g Φ Ω U hg hΩ,
    emission_trial_history_decreases (Φ := Φ) hg hΩ hU.le, hcond] with path hstart hp hc
  intro hM n hn
  have hall (j : ℕ) (hj : j ≤ N) :
      |path j / U - coolingHeight a ((j : ℝ) * δ)| ≤ E ∧ q ≤ path j / U := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      let Y (i : ℕ) := path i / U
      let m (i : ℕ) := M i path
      let d (i : ℕ) := rescaledDropMoment g Φ Ω U (Y i) 1
      have hY (i : ℕ) : Y i ∈ Icc 0 1 :=
        ⟨div_nonneg (hp.1 i).1 hU.le, (div_le_one hU).mpr (hp.1 i).2⟩
      have hpre (i : ℕ) (hi : i < j) : q ≤ Y i :=
        (ih i hi (hi.le.trans hj)).2
      have hstep (i : ℕ) (hi : i < j) : Y (i + 1) = Y i - δ * d i + (m (i + 1) - m i) := by
        have hMs : M (i + 1) - M i = μ[D i | emissionPrefix i] - D i := by
          unfold M emissionCenteredSum
          rw [Finset.sum_range_succ, add_sub_cancel_left]
        have hm : m (i + 1) - m i = (μ[D i | emissionPrefix i]) path - D i path :=
          congrArg (fun f : (ℕ → ℝ) → ℝ => f path) hMs
        have hiq : q ≤ path i / U := hpre i hi
        rw [hm, hc i, if_pos hiq]
        simp only [D, emissionStoppedDrop, if_pos hiq, Y, d, δ]
        ring
      have hcompare := cooling_trial_comparison ha hδ.le hε.le hη
        (N := j) (Y := Y) (M := m) (d := d)
        (by simp [Y, hstart, hU.ne']) (by simp [m, M, emissionCenteredSum])
        (fun i _ => hY i) (fun i hi => hM i (hi.trans hj))
        (fun i hi => hdrift (Y i) ⟨hpre i hi, (hY i).2⟩) hstep j le_rfl
      have htj : (j : ℝ) * δ ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le).trans hT
      have ht0 : 0 ≤ (j : ℝ) * δ := by positivity
      have hT0 : 0 ≤ T := ht0.trans htj
      have herr : |Y j - coolingHeight a ((j : ℝ) * δ)| ≤ E :=
        hcompare.trans (by
          dsimp only [E]
          gcongr)
      refine ⟨herr, ?_⟩
      have hlow := hseparate ((j : ℝ) * δ) ⟨ht0, htj⟩
      have hdist := (abs_le.mp herr).1
      change q ≤ Y j
      linarith
  exact (hall n hn).1

#print axioms emission_trial_comparison_on_good_event

end SixBirdsBH.Replica.Gravitational
