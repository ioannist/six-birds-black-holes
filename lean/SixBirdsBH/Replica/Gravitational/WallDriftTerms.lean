import SixBirdsBH.Replica.Gravitational.WallDriftTrace

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R : ℝ}

open Polynomial.Chebyshev

variable {U : ℕ → ℝ} (hU : control lam b₀ U) (n : ℕ) {x : ℝ} (hx : |x| ≤ bohrRawRadius lam)


def linearKernel (lam b₀ : ℝ) (n : ℕ) (x : ℝ) :=
  (n+1:ℝ) * amplitude lam b₀ x n * bohrWardTraceMode lam n x
def squareKernel (lam b₀ : ℝ) (n : ℕ) (x : ℝ) :=
  (n+1:ℝ) * (amplitude lam b₀ x n)^2

include hl

theorem trace_unit (hx : |x| ≤ bohrRawRadius lam) :
    |bohrWardTraceMode lam n x| ≤ 1 := by
  have ha := radius_pos hl
  apply abs_eval_T_real_le_one
  rw [abs_div,abs_of_pos ha]
  exact (div_le_one ha).mpr hx

theorem trace_angle (θ : ℝ) :
    bohrWardTraceMode lam n (bohrRawRadius lam * cos θ) = cos ((n+1:ℝ)*θ) := by
  rw [bohrWardTraceMode,mul_div_cancel_left₀ _ (radius_pos hl).ne',T_real_cos]
  push_cast
  <;> rfl

omit hl in
theorem trace_twice_cont (m : ℕ) :
    Continuous (deriv (deriv (bohrWardTraceMode lam m))) := by
  let P := T ℝ ((m:ℤ)+1)
  have he : ContDiff ℝ 2 (fun x : ℝ => P.eval x) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) 2
  have hd : ContDiff ℝ (1+1) (bohrWardTraceMode lam m) := by
    simpa using (show ContDiff ℝ 2 (bohrWardTraceMode lam m) from
      he.comp (contDiff_id.div_const (bohrRawRadius lam)))
  exact hd.deriv'.continuous_deriv le_rfl

theorem linear_meas : Measurable (linearKernel lam b₀ n) :=
  (measurable_const.mul (measurable_const.mul (mode_measurable hl n))).mul
    (trace_smooth n lam).continuous.measurable

theorem square_meas : Measurable (squareKernel lam b₀ n) :=
  measurable_const.mul ((measurable_const.mul (mode_measurable hl n)).pow_const 2)

include hU hx

theorem amplitude_price :
    (n+1:ℝ)*|amplitude lam b₀ x n| ≤ U n := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (level_ge hl n) (abs_nonneg _)).trans
    (hU.2 n x (hx.trans (band_inside hl).le))

theorem linear_price : |linearKernel lam b₀ n x| ≤ U n := by
  rw [linearKernel,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (n+1:ℝ))]
  exact (mul_le_of_le_one_right (by positivity) (trace_unit hl n hx)).trans
    (amplitude_price hl hU n hx)

theorem square_price : |squareKernel lam b₀ n x| ≤ U n * ∑' j, U j := by
  have hp := amplitude_price hl hU n hx
  have he := (le_mul_of_one_le_left (abs_nonneg _) (by simp : (1:ℝ) ≤ n+1)).trans hp
  have hu : U n ≤ ∑' j, U j := hU.1.le_tsum n (fun i _ => control.nn hl i hU)
  rw [squareKernel,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < (n+1:ℝ)),sq,←mul_assoc]
  exact mul_le_mul hp (he.trans hu) (abs_nonneg _) (control.nn hl n hU)

#print axioms linearKernel
#print axioms squareKernel
#print axioms trace_unit
#print axioms trace_angle
#print axioms trace_twice_cont
#print axioms linear_meas
#print axioms square_meas
#print axioms amplitude_price
#print axioms linear_price
#print axioms square_price
end SixBirdsBH.Replica.Gravitational.WallInverse
