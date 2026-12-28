import SixBirdsBH.Replica.Gravitational.ThermalUVAngle

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

def inside (l Φ : ℝ) (J : Band) := Iio (Real.pi/l) ∩ (canonicalQEdgeEnergy l Φ ⁻¹' window J)

def thermal (l Φ β : ℝ) (J : Band) :=
  (inside l Φ J).indicator (fun u =>
    canonicalQEdgeDensity l u * Real.exp (-(β*canonicalQEdgeEnergy l Φ u)))

theorem thermal_meas (l Φ β : ℝ) (J : Band) : Measurable (thermal l Φ β J) :=
  ((density_meas _).mul ((measurable_const.mul (energy_cont l Φ).measurable).neg.exp)).indicator
    (measurableSet_Iio.inter ((window_closed J).measurableSet.preimage
      (energy_cont l Φ).measurable))

theorem thermal_nn (l Φ β : ℝ) (J : Band) (u : ℝ) : 0 ≤ thermal l Φ β J u :=
  Set.indicator_nonneg (fun v _ => mul_nonneg (density_nn _ _) (Real.exp_pos _).le) _

theorem thermal_le (hβ : 0 < β) (hΦ : 0 < Φ) (hl : 0 < l)
    (hL : l ≤ 1) (J : Band) (hu : 0 < u) :
    thermal l Φ β J u ≤ envelope β Φ u := by
  by_cases he : u ∈ inside l Φ J
  · rw [thermal,indicator_of_mem he]
    exact thermal_bound hβ hΦ hl hL hu ((lt_div_iff₀' hl).mp he.1).le
  rw [thermal,indicator_of_notMem he]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (rho_pos hu).le) (Real.exp_pos _).le

theorem angle_factor (hl : 0 < l) : 0 < canonicalHeatEdgeFactor l := by
  have hP := (canonical_heat_pochhammer_range l hl).1
  have hq : 0 < 1-canonicalHeatQ l :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  unfold canonicalHeatEdgeFactor
  positivity

#print axioms inside
#print axioms thermal
#print axioms thermal_meas
#print axioms thermal_nn
#print axioms thermal_le
#print axioms angle_factor
end SixBirdsBH.Replica.Gravitational.ThermalUV
