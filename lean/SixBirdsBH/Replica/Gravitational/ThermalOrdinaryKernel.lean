import SixBirdsBH.Replica.Gravitational.ThermalMarkNative
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def phase (x : ℝ) := Complex.exp (x * Complex.I)
def ohm (r : ℝ) : ℂ := 4 / (2 + r*Complex.I)^2

theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by simp [phase,Complex.norm_exp]
theorem ohm_ne (x : ℝ) : (2 + (x:ℂ)*Complex.I) ≠ 0 := by
  intro h; have := congrArg Complex.re h; norm_num at this

theorem ohm_norm (x : ℝ) : ‖ohm x‖ = 4/(4+x^2) := by
  rw [ohm,norm_div,norm_pow,Complex.norm_eq_sqrt_sq_add_sq (2+_*Complex.I),
    sq_sqrt (by positivity)]
  norm_num

theorem rescale (x : ℝ) : ‖ohm x‖ = (1 + (2⁻¹*x)^2)⁻¹ := by
  rw [ohm_norm];field_simp;ring

theorem ohm_cont : Continuous ohm := by
  unfold ohm
  exact continuous_const.div (by fun_prop) (fun x => pow_ne_zero _ (ohm_ne x))

theorem ohm_int : Integrable ohm := by
  apply (integrable_norm_iff ohm_cont.aestronglyMeasurable).mp
  simp_rw [rescale]
  exact integrable_inv_one_add_sq.comp_mul_left' (by norm_num)

theorem memory : ∫ t in Set.Ioi (0:ℝ), ‖ohm t‖ = π := by
  simp_rw [rescale]
  rw [integral_comp_mul_left_Ioi (fun t => (1+t^2)⁻¹) _ (by norm_num : (0:ℝ) < 2⁻¹),
    integral_Ioi_inv_one_add_sq]
  simp;ring

theorem tail (hr : 0 < R) : ∫ t in Set.Ioi R, ‖ohm t‖ ≤ 4 / R := by
  calc
    _ ≤ ∫ t in Set.Ioi R, 4*t^(-2:ℝ) := by
      refine setIntegral_mono_on ohm_int.norm.integrableOn
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hr).const_mul _) measurableSet_Ioi ?_
      intro t ht
      have ht' := hr.trans ht
      rw [ohm_norm,Real.rpow_neg ht'.le,Real.rpow_two,← div_eq_mul_inv]
      gcongr;linarith
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hr]
      norm_num [Real.rpow_neg hr.le]; ring

theorem weight_int : IntegrableOn weight (Set.Ioi 0) := by
  by_contra hn
  have := integral_undef hn
  rw [normalized] at this
  norm_num at this

#print axioms phase
#print axioms ohm
#print axioms phase_norm
#print axioms ohm_ne
#print axioms ohm_norm
#print axioms rescale
#print axioms ohm_cont
#print axioms ohm_int
#print axioms memory
#print axioms tail
#print axioms weight_int
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
