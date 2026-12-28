import SixBirdsBH.Replica.Gravitational.SoftClockFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open FourierTransform Real
open scoped FourierTransform

def wave (f : ℝ → ℝ) (b : ℝ) :=
  𝓕 (fun u => (f u : ℂ)) (b/(2*π))

variable {f : ℝ → ℝ}

theorem wave_cont (hf : Integrable f) : Continuous (wave f) :=
  (classical_continuous hf.ofReal).comp (continuous_id.div_const _)

theorem wave_price (hf : Integrable f) (h₂ : MemLp f 2) :
    Integrable (fun b => ‖wave f b‖^2) ∧
    (∫ b, ‖wave f b‖^2) = 2*π * (∫ u, f u ^ 2) := by
  let g (u : ℝ) := (f u : ℂ)
  have he : (fun x => ‖g x‖^2) = fun x => f x ^ 2 := by
    funext x
    simp [g,Real.norm_eq_abs]
  have hg : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm hf.ofReal.aestronglyMeasurable,he]
    exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp h₂
  obtain ⟨hl,hi⟩ := classical_plancherel hf.ofReal hg
  change (∫ x, ‖(𝓕 g) x‖^2) = ∫ x, ‖g x‖^2 at hi
  rw [he] at hi
  let F (t : ℝ) := ‖𝓕 g t‖^2
  have hh : Integrable F :=
    (memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable).mp hl
  refine ⟨(integrable_comp_div_iff F (by positivity : 2*π ≠ 0)).mpr hh,?_⟩
  change (∫ b, F (b/(2*π))) = _
  rw [Measure.integral_comp_div,abs_of_pos (by positivity),smul_eq_mul]
  exact congrArg (2*π * ·) hi

theorem wave_components (hf : Integrable f) (b : ℝ) :
    (wave f b).re = (∫ u, cos (u*b) * f u) ∧
    -(wave f b).im = ∫ u, sin (u*b) * f u := by
  let g (u : ℝ) := Complex.exp ((↑(-(u*b)) : ℂ) * Complex.I) * (f u : ℂ)
  have he : wave f b = ∫ u, g u := by
    rw [wave,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with u
    rw [smul_eq_mul, show -2*π*u*(b/(2*π)) = -(u*b) by field_simp]
  have hi : Integrable g := by
    have hf' : Integrable fun u => (f u : ℂ) := hf.ofReal
    refine hf'.mono ?_ ?_
    · unfold g
      exact (by fun_prop : Continuous (fun u : ℝ =>
        Complex.exp ((↑(-(u*b)) : ℂ)*Complex.I))).aestronglyMeasurable.mul
          hf'.aestronglyMeasurable
    · filter_upwards with u
      simp [g,Complex.norm_exp]
  have hr : (∫ u, g u).re = ∫ u, (g u).re := (integral_re hi).symm
  have him : (∫ u, g u).im = ∫ u, (g u).im := (integral_im hi).symm
  rw [he,hr,him,← integral_neg]
  constructor <;> apply integral_congr_ae <;> filter_upwards with u <;>
    simp only [g,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
      mul_zero,zero_add,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cos_neg,sin_neg,
      neg_mul,neg_neg]

#print axioms wave_cont
#print axioms wave_price
#print axioms wave_components
end SixBirdsBH.Replica.Gravitational.SoftClock
