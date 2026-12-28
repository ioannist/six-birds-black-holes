import SixBirdsBH.Replica.Gravitational.WallDriftOrder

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


def thinWall (lam : ℝ) :=
  let w := Real.arcosh (bohrRawWallFactor (canonicalHeatQ lam))
  w + (lam/2 - w)/20
def ellipseArg (lam t : ℝ) : ℂ := thinWall lam + (t : ℂ)*Complex.I
def ellipsePoint (lam t : ℝ) : ℂ := bohrRawRadius lam * Complex.cosh (ellipseArg lam t)
def ellipseRoot (lam t : ℝ) : ℂ := bohrRawRadius lam * Complex.sinh (ellipseArg lam t)

include hl in
theorem thin_pos : 0 < thinWall lam := by
  have hw := Real.arcosh_nonneg (bohr_raw_wall_factor_ge_one (canonicalHeatQ lam))
  unfold thinWall;linarith

theorem ellipse_arg_re (lam t : ℝ) : (ellipseArg lam t).re = thinWall lam := by
  simp [ellipseArg]

include hl in
theorem root_ne (t : ℝ) : ellipseRoot lam t ≠ 0 := by
  have ha : (bohrRawRadius lam : ℂ) ≠ 0 := by exact_mod_cast (radius_pos hl).ne'
  apply mul_ne_zero ha
  intro he
  have he' := Complex.two_sinh (ellipseArg lam t)
  rw [he,mul_zero,eq_comm,sub_eq_zero] at he'
  have hn := congrArg (fun z : ℂ => ‖z‖) he'
  simp only [Complex.norm_exp,Complex.neg_re,ellipse_arg_re,Real.exp_eq_exp] at hn
  linarith [thin_pos hl]

theorem root_squared (lam t : ℝ) :
    ellipseRoot lam t ^ 2 = ellipsePoint lam t ^ 2 - (bohrRawRadius lam : ℂ)^2 := by
  unfold ellipseRoot ellipsePoint
  rw [mul_pow,mul_pow]
  linear_combination - (bohrRawRadius lam : ℂ)^2 * Complex.cosh_sq_sub_sinh_sq (ellipseArg lam t)

theorem ellipse_deriv (lam t : ℝ) :
    HasDerivAt (ellipsePoint lam) (Complex.I * ellipseRoot lam t) t := by
  have he : HasDerivAt (ellipseArg lam) Complex.I t := by
    simpa only [ellipseArg,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
      (thinWall lam : ℂ)
  convert (((Complex.hasDerivAt_cosh _).comp t he).const_mul
    (bohrRawRadius lam:ℂ)) using 1
  unfold ellipseRoot; ring

include hl in
theorem ellipse_mode (t : ℝ) :
    (T ℂ ((m:ℤ)+1)).eval (ellipsePoint lam t / (bohrRawRadius lam:ℂ)) =
      Complex.cosh (((m:ℂ)+1)*ellipseArg lam t) := by
  have ha : (bohrRawRadius lam : ℂ) ≠ 0 := by exact_mod_cast (radius_pos hl).ne'
  rw [ellipsePoint,mul_div_cancel_left₀ _ ha,T_complex_cosh]
  push_cast
  rfl

#print axioms thinWall
#print axioms ellipseArg
#print axioms ellipsePoint
#print axioms ellipseRoot
#print axioms thin_pos
#print axioms ellipse_arg_re
#print axioms root_ne
#print axioms root_squared
#print axioms ellipse_deriv
#print axioms ellipse_mode
end SixBirdsBH.Replica.Gravitational.WallInverse
