import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open FourierTransform SchwartzMap
open scoped FourierTransform ContDiff SchwartzMap

variable {f : ℝ → ℂ}

theorem classical_continuous (hi : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hi

theorem transform_test (hi : Integrable f) (g : 𝓢(ℝ,ℂ)) :
    (∫ x, g x • (𝓕 f) x) = ∫ y, 𝓕 g y • f y := by
  symm
  simpa using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner g.integrable hi

/-- Identify the actual convergent integral with the L² isometry,
using all compactly supported smooth tests. -/
theorem transform_ae (hi : Integrable f) (h : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) := by
  apply ae_eq_of_integral_contDiff_smul_eq (classical_continuous hi).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hc
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hs.toSchwartzMap hd
  calc
    _ = ∫ x, G x • 𝓕 f x := by simp [G]
    _ = ∫ x, 𝓕 G x • f x := transform_test hi G
    _ = Lp.toTemperedDistribution (h.toLp f) (𝓕 G) := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
    _ = Lp.toTemperedDistribution (𝓕 (h.toLp f)) G := by
      rw [← TemperedDistribution.fourier_apply,Lp.fourier_toTemperedDistribution_eq]
    _ = _ := by simp [G]

theorem l2_sq (h : MemLp f 2) : ‖h.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← RCLike.ofReal_eq_complex_ofReal,← inner_self_eq_norm_sq_to_K,
    MeasureTheory.L2.inner_def,← integral_ofReal]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx,inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow ‖f x‖ 2).symm

theorem classical_plancherel (hi : Integrable f) (h : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ (∫ x, ‖(𝓕 f) x‖^2) = ∫ x, ‖f x‖^2 := by
  have he := transform_ae hi h
  have hg := (Lp.memLp _).ae_eq he.symm
  refine ⟨hg,?_⟩
  have ht : hg.toLp (𝓕 f) = 𝓕 (h.toLp f) := Lp.ext (hg.coeFn_toLp.trans he)
  rw [← l2_sq hg,ht,Lp.norm_fourier_eq,l2_sq h]

#print axioms classical_continuous
#print axioms transform_test
#print axioms transform_ae
#print axioms l2_sq
#print axioms classical_plancherel
end SixBirdsBH.Replica.Gravitational.SoftClock
