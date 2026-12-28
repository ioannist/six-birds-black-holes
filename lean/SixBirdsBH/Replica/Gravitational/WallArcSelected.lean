import SixBirdsBH.Replica.Gravitational.WallArcWard
import SixBirdsBH.Replica.Gravitational.BohrBeyEquilibrium

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

def H (a : ℝ) (h : ℝ → ℝ) (x : ℝ) := W a x * h x

theorem q_band (hl : 0 < lam) :
    ∀ᵐ x ∂(qLaw hl : Measure ℝ), x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam) := by
  change ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x)), _
  rw [ae_withDensity_iff ((density_cont hl).measurable.ennreal_ofReal)]
  exact .of_forall fun x hn => abs_le.mp (le_of_not_gt fun hx =>
    hn (by rw [(bohr_raw_q_density_support hl).2 hx.le,ENNReal.ofReal_zero]))

theorem on_q (hl : 0 < lam) : confined (qLaw hl : Measure ℝ) :=
  ⟨_,isCompact_Icc,q_band hl⟩

theorem density_expectation (hl : 0 < lam) (f : ℝ → ℝ) :
    (∫ x, f x ∂(qLaw hl : Measure ℝ)) = ∫ x, f x * bohrRawQDensity lam x := by
  change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity lam x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (density_cont hl).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hn : 0 ≤ bohrRawQDensity lam x := by
    rcases lt_or_ge |x| (bohrRawRadius lam) with hx|hx
    · exact ((bohr_raw_q_density_support hl).1.mpr hx).le
    · rw [(bohr_raw_q_density_support hl).2 hx]
  dsimp only
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul,mul_comm]

theorem arc_expectation (hl : 0 < lam) (hf : Continuous f) :
    (∫ x, f x ∂(qLaw hl : Measure ℝ)) =
    ∫ x, f x * H (bohrRawRadius lam) (bohrRawQProfile lam) x / 2
      ∂arc (bohrRawRadius lam) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := (bohr_raw_radius_lt_wall hl).1
  let v (θ : ℝ) := a * cos θ
  have hv (θ : ℝ) : HasDerivAt v (a * -sin θ) θ := (hasDerivAt_cos θ).const_mul a
  have hm : StrictAntiOn v (Icc 0 π) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (strictAntiOn_cos hx hy hxy) ha
  have hi := (show Continuous v by unfold v;fun_prop).continuousOn.image_Icc_of_antitoneOn
    pi_pos.le hm.antitoneOn
  rw [show v π = -a by simp [v],show v 0 = a by simp [v] ] at hi
  have he : (∫ x in Icc (-a) a, f x * bohrRawQDensity lam x) =
      ∫ x, f x * bohrRawQDensity lam x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge (fun h => hx (abs_le.mp h))),mul_zero]
  have hc := (bohr_raw_q_profile_smooth hl).continuous
  rw [density_expectation hl,←he,←hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun θ _ => (hv θ).hasDerivWithinAt) hm.injOn,
    arc_eval _ (by unfold H W;fun_prop),intervalIntegral.integral_of_le pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun θ ht => ?_
  have hn := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hw : a^2 - v θ^2 = (a*sin θ)^2 := by
    unfold v
    linear_combination -(a^2) * sin_sq_add_cos_sq θ
  change |a * -sin θ| • (f (v θ) * (bohrRawQProfile lam (v θ) *
    √(a^2 - v θ^2) / (2*π))) =
      π⁻¹ * (f (v θ) * ((a^2-v θ^2)*bohrRawQProfile lam (v θ))/2)
  rw [mul_neg,abs_neg,abs_of_nonneg (by positivity),smul_eq_mul,hw,
    sqrt_sq (by positivity)]
  ring

#print axioms H
#print axioms q_band
#print axioms on_q
#print axioms density_expectation
#print axioms arc_expectation
end SixBirdsBH.Replica.Gravitational.WallInverse
