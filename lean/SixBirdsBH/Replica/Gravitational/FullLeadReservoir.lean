import SixBirdsBH.Replica.Gravitational.FullLeadCorrelation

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

def density (f : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  pairing ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap) f f

theorem density_eq (f : 𝓢(ℝ,ℂ)) (x : ℝ) : density f x = (↑(‖f x‖^2) : ℂ) := by
  change conj (f x) * f x = _
  rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

def weighted (f : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) := smulLeftCLM ℂ (id : ℝ → ℝ) (density f)

theorem weighted_eq (f : 𝓢(ℝ,ℂ)) (x : ℝ) :
    weighted f x = (↑(x * ‖f x‖^2) : ℂ) := by
  rw [weighted,smulLeftCLM_apply_apply Function.HasTemperateGrowth.id,density_eq,
    Complex.real_smul,Complex.ofReal_mul]
  rfl

namespace Gap
variable (d : Gap)

/-- Real.sqrt vanishes on the whole nonpositive half-line. -/
def v (x : ℝ) := (↑(√x) : ℂ) * d.tone x

theorem v_cont : Continuous d.v := (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul d.tone.continuous

theorem dim {x : ℝ} (h : x ≤ 0) : d.v x = 0 := by
  rw [v,Real.sqrt_eq_zero_of_nonpos h,Complex.ofReal_zero,zero_mul]

theorem active : d.v d.val ≠ 0 := mul_ne_zero
  (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr d.pos).ne')
  (fun h => d.present.ne' (by rw [h]; rfl))

theorem spectrum {x : ℝ} (hx : 0 ≤ x) :
    (↑(‖d.v x‖^2) : ℂ) = weighted d.tone x := by
  rw [weighted_eq, v, norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx]

theorem squared : IntegrableOn (fun x => ‖d.v x‖^2) (Ioi 0) := by
  refine ((weighted d.tone).integrable.norm.integrableOn (s := Ioi 0)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [← d.spectrum (le_of_lt hx),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖d.v x‖)]

theorem infrared : IntegrableOn (fun x => ‖d.v x / (↑(√x) : ℂ)‖^2) (Ioi 0) := by
  refine ((density d.tone).integrable.norm.integrableOn (s := Ioi 0)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show 0 < x from hx)).ne'
  simp only [v,density_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖d.tone x‖),
    mul_div_cancel_left₀ _ hn]

def correlation := half (weighted d.tone)

theorem correlation_mem : IntegrableOn d.correlation (Ioi 0) :=
  memory _ (by rw [weighted_eq,zero_mul,Complex.ofReal_zero])
end Gap

#print axioms density
#print axioms density_eq
#print axioms weighted
#print axioms weighted_eq
#print axioms Gap.v
#print axioms Gap.v_cont
#print axioms Gap.dim
#print axioms Gap.active
#print axioms Gap.spectrum
#print axioms Gap.squared
#print axioms Gap.infrared
#print axioms Gap.correlation
#print axioms Gap.correlation_mem
end SixBirdsBH.Replica.Gravitational.FullLead
