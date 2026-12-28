import SixBirdsBH.Replica.Gravitational.HawkingFirstMomentError

/-! Quantitative drift on the same positive strip as the second moment. -/
noncomputable section
open Filter MeasureTheory Set Topology
namespace SixBirdsBH.Replica.Gravitational.HawkingRate
set_option maxHeartbeats 1500000


theorem first_integrable {g Ω u : ℝ} (Φ : ℝ) (hg : 0 < g) (hΩ : 0 < Ω) (hu : 1 ≤ u) :
    IntegrableOn (fun x => x * normalizedDropRate g Φ Ω u x) (Ioi 0) := by
  have hm : Measurable (sourceDropRate g Φ Ω u) :=
    (source_drop_joint_measurable g Φ Ω).comp (measurable_const.prodMk measurable_id)
  have he : Measurable (fun x => x * normalizedDropRate g Φ Ω u x) :=
    measurable_id.mul (hm.div_const _)
  apply ((limiting_bose_moments_integrable 1).const_mul (5/4:ℝ)).mono' he.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hp : 0 < x := hx
  have h := normalized_drop_majorant (Φ := Φ) hg hΩ hu hp
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le h.1),pow_one]
  exact (mul_le_mul_of_nonneg_left h.2 hp.le).trans_eq (by ring)

theorem first {g Φ Ω u : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hu : 1 ≤ u) :
    |normalizedEmissionMoment g Φ Ω u 1 - limitingEmissionMoment 1| ≤ C₁ Φ Ω / u := by
  have hp := zero_lt_one.trans_le hu
  have hi := first_integrable Φ hg hΩ hu
  have h₀ : IntegrableOn (fun x => 4*Φ*Ω * (x^0 * limitingBoseDrop x)) (Ioi 0) :=
    (limiting_bose_moments_integrable 0).const_mul _
  have h₁ := limiting_bose_moments_integrable 1
  simp only [pow_one] at h₁
  have h₂ : IntegrableOn (fun x => 5 * (x^2 * limitingBoseDrop x)) (Ioi 0) :=
    (limiting_bose_moments_integrable 2).const_mul _
  rw [le_div_iff₀ hp,mul_comm _ u,normalizedEmissionMoment,C₁,limitingEmissionMoment,
    limitingEmissionMoment,limitingEmissionMoment]
  simp only [pow_one,← integral_const_mul]
  have hh : IntegrableOn (fun x => 5 * (x^2 * limitingBoseDrop x) +
      x*limitingBoseDrop x) (Ioi 0) := h₂.add h₁
  rw [← integral_sub hi h₁,← integral_add h₂ h₁,← integral_add hh h₀]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hp.le).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (((hi.sub h₁).abs).const_mul _) (hh.add h₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (pointwise hg hΦ hΩ hu hx).trans_eq (by simp only [Pi.add_apply,pow_zero]; ring)

theorem rates {g Φ Ω U y : ℝ} (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
    (hU : 0 < U) (hy : y ∈ Ioc 0 1) (hu : 1 ≤ U*y) :
    |-rescaledDropMoment g Φ Ω U y 1 + limitingEmissionMoment 1*y^4| ≤ C₁ Φ Ω * y^3 / U ∧
    C₁ Φ Ω * y^3 / U ≤ C₁ Φ Ω / U ∧
    0 ≤ rescaledDropMoment g Φ Ω U y 2 ∧
    rescaledDropMoment g Φ Ω U y 2 ≤ 5 * (31/1890) / (4*U) := by
  have hc := positive hΦ hΩ
  have hy' := hy.1
  refine ⟨?_,div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le
    (pow_le_one₀ hy'.le hy.2)) hU.le,emission_scaled_variation_bound hg hΩ hU hy hu⟩
  rw [(emission_rescaled_moments hg hU hy').1,neg_add_eq_sub,mul_comm _ (y^4),
    ← mul_sub,abs_mul,abs_of_pos (pow_pos hy' 4),abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (first hg hΦ hΩ hu) (by positivity : 0 ≤ y^4)).trans_eq
    (by field_simp)

#print axioms first_integrable
#print axioms first
#print axioms rates
end SixBirdsBH.Replica.Gravitational.HawkingRate
