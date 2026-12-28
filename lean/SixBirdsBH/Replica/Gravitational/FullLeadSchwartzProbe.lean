import SixBirdsBH.Replica.Gravitational.FullLeadSaturation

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
open Real

def kernel (q s : ℝ) := phase (-(2*π*q)) s

theorem kernel_norm (q s : ℝ) : ‖kernel q s‖ = 1 := phase_norm _ _

theorem inverse (d : Gap) (T q : ℝ) :
    𝓕⁻ (pulse d T) q = ∫ s in Ioo 0 T, kernel q s * timeProfile d T s := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only [pulse]
  rw [show -2 * π * s * -q = - -(2*π*q)*s by ring]
  by_cases h : s ∈ Ioo (0:ℝ) T
  · rw [indicator_of_mem h,indicator_of_mem h]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem h,smul_zero]

theorem paired (d : Gap) (T : ℝ) (z : 𝓢(ℝ,ℂ)) :
    ⟪z.toLp 2 volume,𝓕⁻ (arrival d T)⟫_ℂ = ∫ q, ⟪z q,𝓕⁻ (pulse d T) q⟫_ℂ := by
  have he : (∫ s, ⟪𝓕 z s,pulse d T s⟫_ℂ) = ∫ q, ⟪z q,𝓕⁻ (pulse d T) q⟫_ℂ := by
    simpa [innerSL_apply_apply] using VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ (E := ℂ)) (L := innerₗ ℝ) continuous_fourierChar continuous_inner
      z.integrable (pulse_mem d T)
  rw [← he,← Lp.inner_fourier_eq (z.toLp 2 volume), fourier_fourierInv_eq,SchwartzMap.toLp_fourier_eq,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 z).coeFn_toLp 2 volume, (pulse_two d T).coeFn_toLp] with s hz hp
  rw [hz,arrival,hp]

theorem read_packet (d : Gap) (T : ℝ) (z : 𝓢(ℝ,ℂ)) :
    ⟪z.toLp 2 volume,packet d T⟫_ℂ = ∫ q, ⟪z q,coeff (d.v d.val) *
      ∫ s in Ioo 0 T, kernel q s * timeProfile d T s⟫_ℂ := by
  rw [packet,inner_smul_right,paired,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [inverse]
  exact (inner_smul_right (𝕜 := ℂ) _ _ _).symm
end Flow

#print axioms Flow.kernel_norm
#print axioms Flow.inverse
#print axioms Flow.paired
#print axioms Flow.read_packet
end SixBirdsBH.Replica.Gravitational.FullLead
