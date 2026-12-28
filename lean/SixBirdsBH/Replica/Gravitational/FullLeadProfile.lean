import SixBirdsBH.Replica.Gravitational.FullLeadScalarLimit
import Mathlib.Analysis.Fourier.LpSpace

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

abbrev Wave := Lp ℂ 2 (volume : Measure ℝ)
def pulse (d : Gap) (T : ℝ) := (Ioo 0 T).indicator (timeProfile d T)

theorem profile_cont (d : Gap) (T : ℝ) : Continuous (timeProfile d T) :=
  ((survival_cont d.ground).comp (continuous_const.sub continuous_id)).mul
    (survival_cont d.excited)

theorem pulse_mem (d : Gap) (T : ℝ) : Integrable (pulse d T) :=
  ((profile_cont d T).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    |>.integrable_indicator measurableSet_Ioo

theorem pulse_two (d : Gap) (T : ℝ) : MemLp (pulse d T) 2 := by
  rw [pulse,memLp_indicator_iff_restrict measurableSet_Ioo]
  exact (memLp_two_iff_integrable_sq_norm (profile_cont d T).aestronglyMeasurable).mpr
    ((((profile_cont d T).norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self)

def arrival (d : Gap) (T : ℝ) : Wave := (pulse_two d T).toLp (pulse d T)

def coeff (z : ℂ) := -Complex.I * (↑(√(2*π)) : ℂ) * z

/-- Detuning in cycles per rescaled unit of time. The sign of
the Fourier transform is the one for the outgoing creator. -/
def packet (d : Gap) (T : ℝ) : Wave := coeff (d.v d.val) • 𝓕⁻ (arrival d T)

theorem profile_mass (d : Gap) (T s : ℝ) :
    ‖timeProfile d T s‖^2 = Real.exp (-d.decay*s) := by
  rw [timeProfile,norm_mul,survival_norm,survival_norm,d.damping.2.2,d.damping.1,
    neg_zero,zero_mul,Real.exp_zero,one_mul,sq,← Real.exp_add]
  congr 1
  ring

theorem arrival_mass (d : Gap) (T : ℝ) :
    ‖arrival d T‖^2 = ∫ s in Ioo 0 T, Real.exp (-d.decay*s) := by
  apply Complex.ofReal_injective
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (arrival d T)
  rw [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at hi
  rw [← hi,L2.inner_def,← integral_indicator measurableSet_Ioo,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(pulse_two d T).coeFn_toLp] with s hs
  rw [arrival,hs,pulse]
  by_cases h : s ∈ Ioo (0:ℝ) T
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,profile_mass]
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,inner_zero_right,Complex.ofReal_zero]
end Flow

#print axioms Flow.profile_cont
#print axioms Flow.pulse_mem
#print axioms Flow.pulse_two
#print axioms Flow.profile_mass
#print axioms Flow.arrival_mass
end SixBirdsBH.Replica.Gravitational.FullLead
