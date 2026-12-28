import SixBirdsBH.Replica.Gravitational.ThermalUVNormalization
import SixBirdsBH.Replica.Gravitational.MarkedKernels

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

theorem q_continuous {lam : ℝ} (hlam : 0 < lam) :
    Continuous (canonicalQEdgeProbabilityDensity lam) := by
  have hcw : Continuous (canonicalQCircleWeight (T := 2 * Real.pi) lam) :=
    canonical_q_circle_weight_continuous lam hlam
  have hA : Continuous (fun u : ℝ => (↑(lam * u) : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_id)
  have hEq : canonicalQEdgeProbabilityDensity lam =
      fun u => (lam / Real.pi) * (canonicalQCircleWeight lam (↑(lam * u) : AddCircle (2 * Real.pi))).re := by
    funext u
    rw [canonical_q_circle_weight_at_scaled_angle lam u hlam, Complex.ofReal_re]
    field_simp [hlam.ne', Real.pi_ne_zero]
  rw [hEq]
  exact continuous_const.mul (Complex.continuous_re.comp (hcw.comp hA))

structure Rates where
  en : C(ℝ,ℝ)
  jump : C(ℝ × ℝ,ℝ)
  down : ∀ u v, 0 ≤ v → v ≤ u → 0 ≤ jump (u,v)

def cut (hl : 0 < l) (g Φ : ℝ) (hΩ : 0 < Ω) : Rates where
  en := ⟨_,energy_cont l Φ⟩
  jump := ⟨fun p => (native hl g Φ hΩ).kernel
    (bohrRawQAngleMap l p.1,bohrRawQAngleMap l p.2) * canonicalQEdgeProbabilityDensity l p.2,
    ((native hl g Φ hΩ).kernel.continuous.comp (((angle_cont l).comp continuous_fst).prodMk
      ((angle_cont l).comp continuous_snd))).mul ((q_continuous hl).comp continuous_snd)⟩
  down u v _ _ := by
    refine mul_nonneg ((native hl g Φ hΩ).positive _ _) ?_
    rw [canonical_q_edge_density_calibration l _ hl]
    exact mul_nonneg (angle_factor hl).le (density_nn _ _)

theorem native_formula (hl : 0 < l) (g Φ : ℝ) (hΩ : 0 < Ω) (x y : Cell l) :
    (native hl g Φ hΩ).kernel (x,y) = bohrFixedQMehlerKernel g Φ Ω l x.val y.val := by
  dsimp only [native,nativeK,ContinuousMap.mul_apply,test,ContinuousMap.coe_mk,
    ContinuousMap.one_apply,strength,energyAt,bohrSpectralEnergy,bohrFixedQMehlerKernel]
  ring

theorem physical_rates (hl : 0 < l) (g Φ : ℝ) (hΩ : 0 < Ω) (u v : ℝ) :
    (cut hl g Φ hΩ).jump (u,v) =
      g^2 * bohrMehlerScaledKernel l u v *
        emissionBath Ω (canonicalQEdgeEnergy l Φ u - canonicalQEdgeEnergy l Φ v) := by
  rw [cut,ContinuousMap.coe_mk,native_formula]
  exact (bohr_fixed_q_to_scaled_edge_kernel_bridge g Φ Ω l u v hl).2

theorem cut_drop (hl : 0 < l) (g Φ : ℝ) (hΩ : 0 < Ω) (hv : v ∈ Ioo 0 u) :
    (cut hl g Φ hΩ).jump (u,v) = bohrMehlerDropRate g Φ Ω l u v := by
  rw [physical_rates,bohrMehlerDropRate,if_pos (show 0 < v ∧ v < u from hv)]

#print axioms q_continuous
#print axioms Rates
#print axioms cut
#print axioms native_formula
#print axioms physical_rates
#print axioms cut_drop
end SixBirdsBH.Replica.Gravitational.ThermalUV
