import SixBirdsBH.Replica.Gravitational.ThermalUVKernel
import SixBirdsBH.Replica.Gravitational.ThermalUVStep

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

variable (hl : 0 < l) (g : ℝ) (hΦ : 0 < Φ) (hΩ : 0 < Ω)
abbrev domain (l : ℝ) := Icc 0 (Real.pi/l)

include hl hΦ in
theorem monotone (hu : 0 ≤ u) (hv : v ≤ Real.pi/l) (he : u ≤ v) :
    canonicalQEdgeEnergy l Φ u ≤ canonicalQEdgeEnergy l Φ v := by
  have ha : l*u ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hl.le hu,(le_div_iff₀' hl).mp (he.trans hv)⟩
  have hb : l*v ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hl.le (hu.trans he),(le_div_iff₀' hl).mp hv⟩
  have hk := Real.strictAntiOn_cos.antitoneOn ha hb (mul_le_mul_of_nonneg_left he hl.le)
  exact div_le_div_of_nonneg_right (sub_le_sub_left hk _) (by positivity)

include hΦ in
theorem upward (hu : 0 ≤ u) (hv : v ≤ Real.pi/l) (he : u ≤ v) :
    (cut hl g Φ hΩ).jump (u,v) = 0 := by
  rw [physical_rates,emissionBath,max_eq_right (sub_nonpos.mpr (monotone hl hΦ hu hv he)),
    zero_div,mul_zero]

include hΦ in
theorem change (hu : u ∈ domain l) (f : SingleTest l) :
    (∫ y, (native hl g Φ hΩ).kernel (bohrRawQAngleMap l u,y) * f y ∂bohrRawQProbabilityMeasure l)
      = ∫ v in (0:ℝ)..u, (cut hl g Φ hΩ).jump (u,v) * f (bohrRawQAngleMap l v) := by
  let ψ : SingleTest l := ⟨fun y =>
    (native hl g Φ hΩ).kernel (bohrRawQAngleMap l u,y) * f y,by fun_prop⟩
  change (∫ y, ψ y ∂bohrRawQProbabilityMeasure l) = _
  rw [bohr_raw_q_probability_measure_integral hl ψ]
  have hc : Continuous (fun v => ψ (bohrRawQAngleMap l v) * canonicalQEdgeProbabilityDensity l v) :=
    (ψ.continuous.comp (angle_cont l)).mul (q_continuous hl)
  have he (v : ℝ) : ψ (bohrRawQAngleMap l v) * canonicalQEdgeProbabilityDensity l v =
      (cut hl g Φ hΩ).jump (u,v) * f (bohrRawQAngleMap l v) := mul_right_comm _ _ _
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u (Real.pi/l))]
  have ht : (∫ v in u..Real.pi/l, ψ (bohrRawQAngleMap l v) *
      canonicalQEdgeProbabilityDensity l v) = 0 := by
    rw [intervalIntegral.integral_of_le hu.2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    rw [he,upward hl g hΦ hΩ hu.1 hv.2 hv.1.le,zero_mul]
  rw [ht,add_zero]
  exact intervalIntegral.integral_congr fun v _ => he v

include hΦ in
theorem change_hazard (hu : u ∈ domain l) :
    (native hl g Φ hΩ).hazard (bohrRawQAngleMap l u) = (cut hl g Φ hΩ).hazard u := by
  have he := change hl g hΦ hΩ hu 1
  simp only [ContinuousMap.one_apply,mul_one] at he
  exact he

#print axioms monotone
#print axioms upward
#print axioms change
#print axioms change_hazard
end SixBirdsBH.Replica.Gravitational.ThermalUV
