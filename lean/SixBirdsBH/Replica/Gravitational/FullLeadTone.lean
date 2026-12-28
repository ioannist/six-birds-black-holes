import SixBirdsBH.Replica.Gravitational.FullLeadSmear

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

def radian : ℝ ≃L[ℝ] ℝ where
  toFun x := x / (2 * π)
  invFun x := x * (2 * π)
  left_inv x := div_mul_cancel₀ _ (by positivity)
  right_inv x := mul_div_cancel_right₀ _ (by positivity)
  map_add' x y := add_div _ _ _
  map_smul' c x := mul_div_assoc _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def phase (t x : ℝ) := Complex.exp (((-t*x : ℝ) : ℂ) * Complex.I)
theorem phase_norm (t x : ℝ) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

namespace Gap
variable (d : Gap)
def tone : 𝓢(ℝ,ℂ) :=
  (↑((√(2*π))⁻¹) : ℂ) • compCLMOfContinuousLinearEquiv ℂ radian (𝓕 d.light)

theorem frequency (u : ℝ) :
    d.tone u = (∫ x, phase u x * (d.g x : ℂ)) / (↑(√(2*π)) : ℂ) := by
  change (↑((√(2*π))⁻¹) : ℂ) * 𝓕 (d.light : ℝ → ℂ) (u/(2*π)) = _
  rw [Real.fourier_real_eq_integral_exp_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]
  apply congrArg (· * (↑(√(2*π)) : ℂ)⁻¹)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show -2 * π * x * (u * (2*π)⁻¹) = -u*x by field_simp]
  rfl

theorem at_gap : Real.cos (1/4) / √(2*π) ≤ (d.tone d.val).re := by
  let z : ℝ → ℂ := fun x => phase d.val x * (d.g x : ℂ)
  have hc : Continuous z := by
    have := d.smooth.continuous
    unfold z phase
    fun_prop
  have hh : HasCompactSupport z :=
    HasCompactSupport.intro (isCompact_Icc (a := -d.width) (b := d.width))
      fun x hx => by
        unfold z
        rw [d.edge (le_of_not_gt fun h => hx (abs_le.mp h.le)),Complex.ofReal_zero,mul_zero]
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) hh
  have lower : Real.cos (1/4) ≤ (∫ x, z x).re := by
    change _ ≤ Complex.reCLM (∫ x, z x)
    rw [← Complex.reCLM.integral_comp_comm hi]
    conv_lhs =>
      rw [← mul_one (Real.cos _)]
      rhs
      rw [← d.unit]
    rw [← integral_const_mul]
    refine integral_mono ((d.smooth.continuous.integrable_of_hasCompactSupport
      d.compact).const_mul _) (Complex.reCLM.integrable_comp hi) ?_
    intro x
    change _ ≤ (phase d.val x * (d.g x : ℂ)).re
    simp only [phase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.exp_ofReal_mul_I_re]
    by_cases h : d.width ≤ |x|
    · rw [d.edge h,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ (d.positive _)
    rw [← Real.cos_abs (-d.val*x)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) ?_
    rw [abs_mul,abs_neg,abs_of_pos d.pos]
    refine (mul_le_mul_of_nonneg_left (le_of_not_ge h) d.pos.le).trans_eq ?_
    have := d.pos
    unfold width
    field_simp
  rw [frequency,Complex.div_ofReal_re]
  exact div_le_div_of_nonneg_right lower (Real.sqrt_nonneg _)

theorem present : 0 < (d.tone d.val).re := by
  have hc := Real.cos_pos_of_mem_Ioo (x := 1/4) (by
    constructor <;> linarith [Real.pi_gt_three])
  exact (div_pos hc (by positivity)).trans_le d.at_gap
end Gap

#print axioms radian
#print axioms phase
#print axioms phase_norm
#print axioms Gap.tone
#print axioms Gap.frequency
#print axioms Gap.at_gap
#print axioms Gap.present
end SixBirdsBH.Replica.Gravitational.FullLead
