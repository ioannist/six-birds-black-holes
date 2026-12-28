import SixBirdsBH.Replica.Gravitational.MarkedSurvival
import SixBirdsBH.Replica.Gravitational.MarkedKernels

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable {t b : ℝ}

theorem tick_int (hr : 0 ≤ r) (t δ : ℝ) :
    (∫ s in t..t+δ, Real.exp (-(t+δ-s)*r)) = emissionTickFactor δ r := by
  rcases hr.eq_or_lt with he|hp
  · subst r
    simp [emissionTickFactor]
  have hc : Continuous (fun s => Real.exp (-(t+δ-s)*r)) := by fun_prop
  have hd (s : ℝ) : HasDerivAt (fun y => Real.exp (-(t+δ-y)*r) / r)
      (Real.exp (-(t+δ-s)*r)) s := by
    have hu := ((((hasDerivAt_id' s).const_sub (t+δ)).neg.mul_const r).exp.div_const r)
    simpa [mul_div_cancel_right₀ _ hp.ne'] using hu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _),
    emissionTickFactor,if_pos hp,← sub_div]
  simp

theorem split_interval (f : ℝ → ℝ) (hf : Continuous f) (t δ r : ℝ) :
    (∫ s in 0..t+δ, Real.exp (-(t+δ-s)*r) * f s) =
      Real.exp (-δ*r) * (∫ s in 0..t, Real.exp (-(t-s)*r) * f s) +
        ∫ s in t..t+δ, Real.exp (-(t+δ-s)*r) * f s := by
  have hc : Continuous (fun s => Real.exp (-(t+δ-s)*r) * f s) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t (t+δ)),← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc,← Real.exp_add]
  ring_nf

theorem hold (hδ : 0 ≤ δ) (hr : 0 ≤ r) (f : ℝ → ℝ) (hf : Continuous f)
    (he : ∀ s ∈ Icc t (t+δ), |f t - f s| ≤ ε) :
    |(Real.exp (-δ*r) * (∫ s in 0..t, Real.exp (-(t-s)*r) * f s) +
      emissionTickFactor δ r * f t) -
      (∫ s in 0..t+δ, Real.exp (-(t+δ-s)*r) * f s)| ≤ δ * ε := by
  rw [split_interval f hf,add_sub_add_left_eq_sub,← tick_int hr t δ,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_sub
      ((show Continuous (fun s => Real.exp (-(t+δ-s)*r) * f t) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun s => Real.exp (-(t+δ-s)*r) * f s) by fun_prop).intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · intro s hs
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hδ)] at hs
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (survival_le (sub_nonneg.mpr hs.2) hr)).trans
      (he s ⟨hs.1.le,hs.2⟩)
  · rw [add_sub_cancel_left,abs_of_nonneg hδ,mul_comm]

/-- At fixed D the continuity estimate is uniform over the clock, the
stored observations and all D levels. No uniformity in D is required. -/
theorem time_control (J : Score H (Fin D)) (T : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t δ : ℝ, 0 ≤ t → 0 ≤ δ → t+δ ≤ T → δ < η →
      ∀ z i, ∀ s ∈ Icc t (t+δ), |J ((t,z),i)-J ((s,z),i)| ≤ ε := by
  let G : C(ℝ × H,C(Fin D,ℝ)) := J.curry
  have hu := (isCompact_Icc.prod (isCompact_univ (X := H))).uniformContinuousOn_of_continuous
    (s := Icc 0 T ×ˢ univ) G.continuous.continuousOn
  obtain ⟨η,hη,hg⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η,hη,fun t δ ht hδ hT hd z i s hs => ?_⟩
  have he : dist (t,z) (s,z) < η := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have hx := hg (t,z) ⟨⟨ht,by linarith⟩,mem_univ _⟩ (s,z)
    ⟨⟨ht.trans hs.1,hs.2.trans hT⟩,mem_univ _⟩ he
  rw [dist_eq_norm] at hx
  exact ((G (t,z)-G (s,z)).norm_coe_le_norm i).trans hx.le

#print axioms tick_int
#print axioms split_interval
#print axioms hold
#print axioms time_control
end SixBirdsBH.Replica.Gravitational.MarkedLimit
