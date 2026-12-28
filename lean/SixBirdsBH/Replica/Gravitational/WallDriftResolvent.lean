import SixBirdsBH.Replica.Gravitational.WallDriftEllipse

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


def oldResolvent (lam t : ℝ) : ℂ :=
  let a := bohrRawRadius lam
  let H := bohrRawQProfile lam a
  let R := ellipseRoot lam t
  (a:ℂ)^2/(4*(H:ℂ)*R^5) - (a:ℂ)*((deriv (bohrRawQProfile lam) a : ℝ):ℂ)/(8*(H:ℂ)^2*R^3)

def oldWeight (lam t : ℝ) : ℂ := oldResolvent lam t * ellipseRoot lam t

def oldWave (lam : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  Complex.cosh (((m:ℂ)+1)*ellipseArg lam t)

def oldIntegrand (lam : ℝ) (m : ℕ) (s : ℝ) :=
  (oldWave lam m (2*π*s)*oldWeight lam (2*π*s)).re

def oldBG (lam : ℝ) (m : ℕ) := ∫ s, oldIntegrand lam m s ∂seg

include hl

theorem old_weight_cont : Continuous (oldWeight lam) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := radius_pos hl
  have H := bohr_raw_q_profile_positive (x := a) hl (abs_of_pos ha).le
  have hh : (bohrRawQProfile lam a:ℂ) ≠ 0 := by exact_mod_cast H.ne'
  have hc : Continuous (ellipseRoot lam) := by unfold ellipseRoot ellipseArg;fun_prop
  unfold oldWeight oldResolvent
  apply Continuous.mul _ hc
  apply Continuous.sub
  · exact continuous_const.div (continuous_const.mul (hc.pow 5))
      (fun t => mul_ne_zero (mul_ne_zero (by norm_num) hh) (pow_ne_zero _ (root_ne hl t)))
  · exact continuous_const.div (continuous_const.mul (hc.pow 3))
      (fun t => mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hh))
        (pow_ne_zero _ (root_ne hl t)))

theorem old_int : Integrable (oldIntegrand lam m) seg := by
  apply on_seg.int
  have hc := old_weight_cont hl
  exact Complex.continuous_re.comp (Continuous.mul
    (show Continuous (fun t : ℝ => oldWave lam m (2*π*t)) by unfold oldWave ellipseArg;fun_prop)
    (hc.comp (by fun_prop)))

theorem wave_price (t : ℝ) :
    ‖oldWave lam m t‖ ≤ exp (thinWall lam * (m+1:ℝ)) := by
  let z := ((m:ℂ)+1)*ellipseArg lam t
  have hz : z.re = thinWall lam * (m+1:ℝ) := by
    simp [z,Complex.mul_re,ellipse_arg_re,mul_comm]
  have h₀ : 0 ≤ z.re := by rw [hz];exact mul_nonneg (thin_pos hl).le (by positivity)
  change ‖Complex.cosh z‖ ≤ _
  rw [←hz,Complex.cosh,norm_div,show ‖(2:ℂ)‖ = 2 by simp]
  refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((norm_add_le _ _).trans ?_)
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  linarith [exp_le_exp.mpr (neg_le_self h₀)]

#print axioms oldResolvent
#print axioms oldWeight
#print axioms oldWave
#print axioms oldIntegrand
#print axioms oldBG
#print axioms old_weight_cont
#print axioms old_int
#print axioms wave_price
end SixBirdsBH.Replica.Gravitational.WallInverse
