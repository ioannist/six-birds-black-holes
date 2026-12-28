import SixBirdsBH.Replica.Gravitational.ThermalWindowFamily

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

def phase (z t : ℝ) := Complex.exp (↑(t*z) * Complex.I)
def pulse (T z : ℝ) := ∫ t in (0:ℝ)..T, phase z t

theorem centered (z T : ℝ) :
    pulse T z * phase z (-T/2) = ∫ t in (0:ℝ)..T, phase z (t-T/2) := by
  rw [pulse,← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [phase,phase,phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem real_pulse (h : 0 ≤ T) (z : ℝ) :
    (∫ t in (0:ℝ)..T, cos ((t-T/2)*z)) ≤ ‖pulse T z‖ := by
  have hc : Continuous (fun t => phase z (t-T/2)) := by unfold phase;fun_prop
  have he : (∫ t in (0:ℝ)..T, cos ((t-T/2)*z)) =
      (pulse T z * phase z (-T/2)).re := by
    rw [centered,intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    have hi : IntegrableOn (fun t => phase z (t-T/2)) (Set.Ioc 0 T) volume :=
      hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine Eq.trans ?_ (integral_re hi)
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (Complex.exp_ofReal_mul_I_re ((t-T/2)*z)).symm)
  rw [he]
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem quadratic (T z : ℝ) :
    (∫ t in (0:ℝ)..T, 1-((t-T/2)*z)^2/2) = T - T^3*z^2/24 := by
  have hc : Continuous (fun t => ((t-T/2)*z)^2/2) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_div]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_sub_right
    (fun t : ℝ => t^2),integral_pow]
  norm_num
  ring

theorem capture (h : 0 < T) (hx : |x| ≤ 2/T) : 5*T/6 ≤ ‖pulse T x‖ := by
  have hq : (T*x)^2 ≤ 2^2 := by
    have he := (le_div_iff₀ h).mp hx
    rw [← sq_abs (T*x),abs_mul,abs_of_pos h,mul_comm T]
    exact pow_le_pow_left₀ (by positivity) he 2
  have hc : Continuous (fun t => 1-((t-T/2)*x)^2/2) := by fun_prop
  have hj : Continuous (fun t => cos ((t-T/2)*x)) := by fun_prop
  have he := intervalIntegral.integral_mono_on (μ := volume) h.le (hc.intervalIntegrable 0 T)
    (hj.intervalIntegrable 0 T) (fun t _ => Real.one_sub_sq_div_two_le_cos)
  rw [quadratic] at he
  refine le_trans ?_ (he.trans (real_pulse h.le x))
  nlinarith [mul_le_mul_of_nonneg_left hq h.le]

#print axioms phase
#print axioms pulse
#print axioms centered
#print axioms real_pulse
#print axioms quadratic
#print axioms capture
end SixBirdsBH.Replica.Gravitational.ThermalWindow
