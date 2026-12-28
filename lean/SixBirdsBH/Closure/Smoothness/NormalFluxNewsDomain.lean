import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A compact smooth energy-news profile need not be the derivative of
a waveform in the homogeneous half-derivative phase. We work in a fixed
angular channel with the real Fourier normalization of Mathlib. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NormalFluxNews
open Filter MeasureTheory Set Topology
open scoped FourierTransform ContDiff
set_option maxHeartbeats 900000

def spectrum (g : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun t => (g t : ℂ))

theorem spectrum_continuous {g : ℝ → ℝ} (hg : Integrable g) :
    Continuous (spectrum g) := by
  have hc : Integrable (fun t => (g t : ℂ)) := hg.ofReal
  exact VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hc

theorem spectrum_origin (g : ℝ → ℝ) : spectrum g 0 = ↑(∫ t, g t) := by
  simp [spectrum,Real.fourier_real_eq_integral_exp_smul,integral_complex_ofReal]

theorem singular {F : ℝ → ℂ} (hc : Continuous F) (hn : F 0 ≠ 0) :
    ¬ Integrable (fun ξ => ‖F ξ‖^2 / |ξ|) := by
  intro hi
  let c := ‖F 0‖^2/2
  have hp : 0 < c := by unfold c; have := norm_pos_iff.2 hn; positivity
  have he : ∀ᶠ ξ in 𝓝 (0:ℝ), c < ‖F ξ‖^2 :=
    (hc.norm.pow 2).continuousAt.eventually (lt_mem_nhds (by change c < ‖F 0‖^2; unfold c at *; linarith))
  obtain ⟨δ,hd,hh⟩ := Metric.eventually_nhds_iff.1 he
  have hbad : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (δ/2) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity : 0 ≤ δ/2)).2
    apply ((hi.const_mul c⁻¹).integrableOn).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hw
    have hw' : 0 < ξ := hw.1
    have hξ := hh (show dist ξ 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_of_pos hw']
      linarith [hw.2])
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.2 hw'),abs_of_pos hw']
    field_simp
    exact hξ.le
  exact (intervalIntegrable_inv_iff.1 hbad).elim (ne_of_lt (by positivity))
    (fun h => h left_mem_uIcc)

/-- Only frequencies away from zero enter this necessary condition.
Adding an arbitrary constant to the waveform cannot remove the obstruction. -/
def HalfPrimitive (g : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℂ, Integrable (fun ξ => |ξ| * ‖G ξ‖^2) ∧
    ∀ᵐ ξ : ℝ, ξ ≠ 0 → spectrum g ξ = (2*Real.pi*ξ : ℝ) * Complex.I * G ξ

theorem must_cancel {g : ℝ → ℝ} (hg : Integrable g) (hp : HalfPrimitive g) :
    (∫ t, g t) = 0 := by
  by_contra hn
  have hz : spectrum g 0 ≠ 0 := by rw [spectrum_origin]; exact_mod_cast hn
  obtain ⟨G,hi,hG⟩ := hp
  apply singular (spectrum_continuous hg) hz
  apply (hi.const_mul ((2*Real.pi)^2)).congr
  filter_upwards [hG] with ξ hξ
  by_cases hw : ξ = 0
  · simp [hw]
  rw [hξ hw,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    mul_one,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have := abs_pos.2 hw
  field_simp

/-- A real, smooth compact witness with integral one and finite news energy. -/
theorem compact_witness :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ t, g t) = 1 ∧ Integrable (fun t => (g t)^2) ∧ ¬ HalfPrimitive g := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g := b.normed volume
  have hc : HasCompactSupport g := b.hasCompactSupport_normed
  have hm : (∫ t, g t) = 1 := b.integral_normed
  refine ⟨g,b.contDiff_normed,hc,hm,?_,fun hp => one_ne_zero (hm.symm.trans
    (must_cancel b.integrable_normed hp))⟩
  exact (b.continuous_normed.pow 2).integrable_of_hasCompactSupport (hc.comp_left (g := fun r : ℝ => r^2) (by norm_num))

#print axioms spectrum_continuous
#print axioms spectrum_origin
#print axioms singular
#print axioms must_cancel
#print axioms compact_witness
end SixBirdsBH.Closure.Smoothness.NormalFluxNews
