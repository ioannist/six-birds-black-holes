import SixBirdsBH.Replica.Gravitational.ThermalUVEnvelope
import SixBirdsBH.Replica.Gravitational.MarkedWeights

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

theorem angle_cont (l : ℝ) : Continuous (bohrRawQAngleMap l) :=
  Continuous.subtype_mk
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _

theorem en_angle (hl : 0 < l) (Φ u : ℝ) :
    energyAt l Φ (bohrRawQAngleMap l u) = canonicalQEdgeEnergy l Φ u :=
  (bohr_fixed_q_to_scaled_edge_kernel_bridge 1 Φ 1 l u u hl).1

theorem energy_cont (l Φ : ℝ) : Continuous (canonicalQEdgeEnergy l Φ) := by
  unfold canonicalQEdgeEnergy
  fun_prop

theorem density_meas (l : ℝ) : Measurable (canonicalQEdgeDensity l) := by
  have hm := (measurable_canonical_q_gamma_mod_sq l 1).comp
    (show Measurable (fun u : ℝ => 2*u) by fun_prop)
  unfold canonicalQEdgeDensity
  exact (by fun_prop : Measurable fun u => (2*Real.sin (l*u)/(1-canonicalHeatQ l))^2).div
    (measurable_const.mul hm)

theorem angle_integral (hl : 0 < l) {f : Cell l → ℝ} (hf : Measurable f) :
    (∫ x, f x ∂bohrRawQProbabilityMeasure l) =
      canonicalHeatEdgeFactor l *
        ∫ u in Ioo 0 (Real.pi / l), canonicalQEdgeDensity l u * f (bohrRawQAngleMap l u) := by
  unfold bohrRawQProbabilityMeasure
  rw [integral_map (angle_cont l).measurable.aemeasurable hf.aestronglyMeasurable]
  have hm : Measurable fun u => ENNReal.ofReal (canonicalQEdgeProbabilityDensity l u) := by
    simp_rw [canonical_q_edge_density_calibration l _ hl]
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (density_meas _))
  have hP := (canonical_heat_pochhammer_range l hl).1
  have hq : 0 < 1-canonicalHeatQ l :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have hB : 0 < canonicalHeatEdgeFactor l := by unfold canonicalHeatEdgeFactor; positivity
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ (fun u => ?_))
  simp only [canonical_q_edge_density_calibration l u hl,
    ENNReal.toReal_ofReal (mul_nonneg hB.le (density_nn l u)),smul_eq_mul,mul_assoc]

#print axioms angle_cont
#print axioms en_angle
#print axioms energy_cont
#print axioms density_meas
#print axioms angle_integral
end SixBirdsBH.Replica.Gravitational.ThermalUV
