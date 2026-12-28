import SixBirdsBH.Replica.Gravitational.ThermalWindowNormalization
import Mathlib.Probability.Distributions.Cauchy

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Probability
variable {x y u h s a b d : ℝ}

def halfLine (x : ℝ) := Complex.Gamma (1/2+(x:ℂ)*Complex.I)
def ratio (a x : ℝ) :=
  let z := (a:ℂ)-1/2+(x:ℂ)*Complex.I
  Complex.Gamma (conj z) / Complex.Gamma (z+1)

/-- Exact vertical-line modulus, including x = 0. -/
theorem reflection (x : ℝ) : ‖halfLine x‖^2 = π/cosh (π*x) := by
  let z : ℂ := 1/2 + (x:ℂ)*Complex.I
  have hh : 1-z = conj z := by
    simp [z,Complex.conj_I,map_ofNat]
    ring
  have hs : Complex.sin (π*z) = ↑(cosh (π*x)) := by
    rw [show (π:ℂ)*z = π/2 + ((π:ℂ)*x)*Complex.I by unfold z; ring,Complex.sin_add,
      Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I,one_mul,zero_mul,add_zero,
      Complex.ofReal_cosh,Complex.ofReal_mul]
  have hi := Complex.Gamma_mul_Gamma_one_sub z
  rw [hh,Complex.Gamma_conj,Complex.mul_conj,hs,← Complex.ofReal_div] at hi
  rw [halfLine,← Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective hi

theorem half_bound (x : ℝ) : ‖halfLine x‖^2 ≤ 2*π*exp (-π*|x|) := by
  rw [reflection,← Real.cosh_abs,abs_mul,abs_of_pos pi_pos,
    div_le_iff₀ (cosh_pos _),cosh_eq]
  have h : exp (-π*|x|) *exp (π*|x|) = 1 := by rw [← exp_add]; ring_nf;simp
  nlinarith [congrArg (fun t => π*t) h,
    mul_nonneg pi_pos.le (mul_nonneg (exp_pos (-π*|x|)).le (exp_pos (-(π*|x|))).le)]

theorem quotient (ha : 2 ≤ a) (x : ℝ) :
    ‖ratio a x‖^2 ≤ (x^2+1)⁻¹ := by
  let z := (a:ℂ)-1/2+(x:ℂ)*Complex.I
  have hz : z.re = a - 1/2 := by simp [z]
  have hi : z.im = x := by simp [z]
  have hp : 0 < z.re := by linarith
  have hn : z ≠ 0 := by intro h; rw [h] at hp; exact lt_irrefl _ hp
  have hg := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp)
  change ‖Complex.Gamma (conj z) / Complex.Gamma (z+1)‖^2 ≤ _
  rw [Complex.Gamma_conj,Complex.Gamma_add_one _ hn,norm_div,RCLike.norm_conj,norm_mul,
    div_mul_eq_div_div_swap,div_self hg,one_div,inv_pow,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,hz,hi]
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

#print axioms halfLine
#print axioms ratio
#print axioms reflection
#print axioms half_bound
#print axioms quotient
end SixBirdsBH.Replica.Gravitational.ThermalMark
