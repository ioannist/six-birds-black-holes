import SixBirdsBH.Replica.Gravitational.FullLeadFullMemory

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
namespace Gap
variable (d : Gap)

theorem recovered (w : ℝ) :
    (↑(2*π : ℝ) : ℂ) * d.power w = ∫ t, d.integrand w t := by
  have he : (∫ t, d.integrand w (2*π*t)) = d.power w := by
    conv_rhs =>
      rw [← d.power_mem.fourierInv_fourier_eq d.transform_mem d.power_cont.continuousAt,
        Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [d.transform,show -2 * π * x * -w = - -w * (2*π*x) by ring]
    exact mul_comm _ _
  rw [Measure.integral_comp_mul_left] at he
  rw [← he,Complex.real_smul,abs_inv,abs_of_pos (by positivity : 0 < (2:ℝ)*π),
    ← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one,one_mul]

/-- The dissipative and dispersive parts use the same half-memory
integral. Frequencies at and below threshold carry no damping. -/
theorem golden (w : ℝ) : (d.shift w).re = π * ‖d.v w‖^2 := by
  have he := d.recovered w
  rw [d.fold] at he
  have hr := congrArg Complex.re he
  simp only [power,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.add_re,Complex.conj_re] at hr
  linarith

def excited := d.shift d.val
def ground := 2 * d.shift (-d.val)
def decay := 2*π*‖d.v d.val‖^2

theorem damping : d.excited.re = d.decay/2 ∧ 0 < d.decay ∧ d.ground.re = 0 := by
  have h := norm_pos_iff.mpr d.active
  refine ⟨?_,by unfold decay; positivity,?_⟩
  · rw [excited,d.golden,decay]
    ring
  · rw [ground,two_mul,Complex.add_re,d.golden,d.dim (neg_nonpos.mpr d.pos.le)]
    simp
end Gap

#print axioms Gap.recovered
#print axioms Gap.golden
#print axioms Gap.damping
end SixBirdsBH.Replica.Gravitational.FullLead
