import SixBirdsBH.Replica.Gravitational.WallEndpointReturn
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import SixBirdsBH.Replica.Gravitational.SoftClockIsonormal

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {lam b₀ B b x y t K M : ℝ} {n : ℕ}
variable {W : Type*} [MeasurableSpace W]
theorem gamma_euler_bound (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz,Complex.GammaIntegral]
  refine norm_integral_le_of_norm_le (Real.GammaIntegral_convergent hz) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  rw [norm_mul,Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_cpow_eq_rpow_re_of_pos hx _]
  simp

def orderPoint (t : ℝ) : ℂ := 2 + (t : ℂ) * Complex.I

theorem order_real (t : ℝ) : (orderPoint t).re = 2 := by simp [orderPoint]
theorem order_imag (t : ℝ) : (orderPoint t).im = t := by simp [orderPoint]

theorem order_size (t : ℝ) : 2 ≤ ‖orderPoint t‖ ∧ |t| ≤ ‖orderPoint t‖ := by
  exact ⟨(order_real t).symm.le.trans (Complex.re_le_norm _),
    (congrArg (|·|) (order_imag t).symm).le.trans (Complex.abs_im_le_norm _)⟩

theorem order_price (t : ℝ) : ‖orderPoint t‖ * ‖Complex.Gamma (orderPoint t)‖ ≤ 2 := by
  have hn : orderPoint t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (order_size t).1)
  have he : (orderPoint t+1).re = (2:ℕ)+1 := by rw [Complex.add_re,order_real];norm_num
  have ha := gamma_euler_bound (orderPoint t+1) (by rw [he]; norm_num)
  rw [he,Real.Gamma_nat_eq_factorial,Complex.Gamma_add_one _ hn,norm_mul] at ha
  norm_num [Nat.factorial] at ha
  exact ha

theorem order_continuous : Continuous (fun t => Complex.Gamma (orderPoint t)) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_Gamma _ ?_).comp (show ContinuousAt orderPoint t by
      unfold orderPoint;fun_prop)
  intro m he
  have ht := congrArg Complex.re he
  rw [order_real,Complex.neg_re,Complex.natCast_re] at ht
  linarith [Nat.cast_nonneg (α := ℝ) m]

#print axioms gamma_euler_bound
#print axioms orderPoint
#print axioms order_real
#print axioms order_imag
#print axioms order_size
#print axioms order_price
#print axioms order_continuous
end SixBirdsBH.Replica.Gravitational.WallInverse
