import SixBirdsBH.Replica.Gravitational.FullLeadProfile

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

namespace Flow

theorem norm_coeff (z : ℂ) : ‖coeff z‖ = √(2*π)*‖z‖ := by
  simp [coeff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem probability (d : Gap) (T : ℝ) (hT : 0 ≤ T) :
    d.decay * ‖arrival d T‖^2 = 1 - Real.exp (-d.decay*T) := by
  have he (s : ℝ) :
      HasDerivAt (fun x => -Real.exp (-d.decay*x)) (d.decay * Real.exp (-d.decay*s)) s := by
    convert (((hasDerivAt_id' s).const_mul (-d.decay)).exp).neg using 1
    ring
  have hc : Continuous (fun x => d.decay * Real.exp (-d.decay*x)) := by fun_prop
  rw [arrival_mass,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x) (hc.intervalIntegrable _ _),
    mul_zero,Real.exp_zero]
  ring

theorem packet_mass (d : Gap) (T : ℝ) (hT : 0 ≤ T) :
    ‖packet d T‖^2 = 1 - Real.exp (-d.decay*T) := by
  have he := Lp.norm_fourier_eq (𝓕⁻ (arrival d T))
  rw [fourier_fourierInv_eq] at he
  rw [packet,norm_smul,norm_coeff,← he,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact probability d T hT

theorem exhausted (d : Gap) (T : ℝ) (hT : 0 ≤ T) :
    ‖survival d.ground T‖^2 = 1 ∧ ‖survival d.excited T‖^2 + ‖packet d T‖^2 = 1 := by
  rw [survival_norm,d.damping.2.2,survival_norm,d.damping.1,packet_mass d T hT]
  constructor
  · simp
  · rw [sq,← Real.exp_add,show -(d.decay/2)*T + -(d.decay/2)*T = -d.decay*T by ring]
    ring
end Flow

#print axioms Flow.norm_coeff
#print axioms Flow.probability
#print axioms Flow.packet_mass
#print axioms Flow.exhausted
end SixBirdsBH.Replica.Gravitational.FullLead
