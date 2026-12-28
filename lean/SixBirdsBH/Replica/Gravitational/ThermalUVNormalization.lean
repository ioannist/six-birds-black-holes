import SixBirdsBH.Replica.Gravitational.ThermalUVRegulated

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

theorem calibrated (hl : 0 < l) (Φ β : ℝ) (J : Band) (f : SingleTest l) :
    num Φ β J f = canonicalHeatEdgeFactor l *
      ∫ u in Ioi (0:ℝ), thermal l Φ β J u * f (bohrRawQAngleMap l u) := by
  rw [num,angle_integral hl ((weight l Φ β*f).continuous.measurable.indicator
    (region_closed l Φ J).measurableSet)]
  congr 1
  have he (u : ℝ) : thermal l Φ β J u * f (bohrRawQAngleMap l u) =
      (Iio (Real.pi/l)).indicator (fun v =>
        canonicalQEdgeDensity l v * (region l Φ J).indicator (⇑(weight l Φ β * f))
          (bohrRawQAngleMap l v)) u := by
    by_cases h : u ∈ Iio (Real.pi/l)
    · rw [indicator_of_mem h]
      by_cases hw : canonicalQEdgeEnergy l Φ u ∈ window J
      · have hb : bohrRawQAngleMap l u ∈ region l Φ J := by
          change energyAt l Φ (bohrRawQAngleMap l u) ∈ window J
          rwa [en_angle hl]
        rw [thermal,indicator_of_mem (show u ∈ inside l Φ J from ⟨h,hw⟩),
          indicator_of_mem hb]
        simp only [ContinuousMap.mul_apply,weight,ContinuousMap.coe_mk,en_angle hl,mul_assoc]
      have hb : bohrRawQAngleMap l u ∉ region l Φ J := by
        change energyAt l Φ (bohrRawQAngleMap l u) ∉ window J
        rwa [en_angle hl]
      rw [thermal,indicator_of_notMem (show u ∉ inside l Φ J from fun a => hw a.2),
        indicator_of_notMem hb,zero_mul,mul_zero]
    rw [thermal,indicator_of_notMem (show u ∉ inside l Φ J from fun a => h a.1),
      indicator_of_notMem h,zero_mul]
  simp_rw [he]
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm]
  rfl

theorem normalized (hl : 0 < l) (Φ β : ℝ) (J : Band) (f : SingleTest l) :
    prior l Φ β J f =
      (∫ u in Ioi (0:ℝ), thermal l Φ β J u * f (bohrRawQAngleMap l u)) /
      (∫ u in Ioi (0:ℝ), thermal l Φ β J u) := by
  rw [prior,calibrated hl,calibrated hl]
  simp only [ContinuousMap.one_apply,mul_one,mul_div_mul_left _ _ (angle_factor hl).ne']

#print axioms calibrated
#print axioms normalized
end SixBirdsBH.Replica.Gravitational.ThermalUV
