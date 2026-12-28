import SixBirdsBH.Replica.Gravitational.ThermalUVContinuum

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

/-- The measured mark is the energy lost in exactly the transition
used by the observation recursion. This is its unnormalized rate. -/
theorem frequency (g : ℝ) (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hu : 0 < u) (f : ℝ → ℝ) :
    (∫ ω in Ioo 0 (energy Φ u), f ω * emittedFrequencyRate g Φ Ω u ω) =
      ∫ v in (0:ℝ)..u, f ((continuum g Φ hΩ).en u - (continuum g Φ hΩ).en v) *
        (continuum g Φ hΩ).jump (u,v) := by
  let z x := f (recoilFrequency Φ u x) * sourceDropRate g Φ Ω u x
  have he : (∫ v in (0:ℝ)..u, z (u-v)) = ∫ x in Ioo 0 u, z x := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,
      intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo]
  refine (emission_frequency_pushforward hΦ hu g Ω f).trans (he.symm.trans ?_)
  rw [intervalIntegral.integral_of_le hu.le,intervalIntegral.integral_of_le hu.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
  rw [limit_drop g Φ hΩ hv]
  have hw : (continuum g Φ hΩ).en u - (continuum g Φ hΩ).en v = recoilFrequency Φ u (u-v) := by
    change energy Φ u - energy Φ v = _
    unfold energy recoilFrequency
    ring
  rw [hw]

#print axioms frequency
end SixBirdsBH.Replica.Gravitational.ThermalUV
