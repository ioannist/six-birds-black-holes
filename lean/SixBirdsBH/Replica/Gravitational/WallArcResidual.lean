import SixBirdsBH.Replica.Gravitational.WallArcDensity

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

variable (h : Field (-wall lam) (wall lam) v)

def residual (lam : ℝ) (x : ℝ) :=
  deriv (potential lam) x + arcs lam (coeff lam) x

include hl

theorem residual_smooth : ContDiff ℝ 3 (residual lam) := by
  have hp : ContDiff ℝ (3+1) (potential lam) := by simpa using regular hl
  have ha := A_smooth (n := 3) (coeff_reg hl 4) (bohrRawRadius lam)
  exact hp.deriv'.add (by simpa [arcs] using ha)

theorem product_mean (hv : ContDiff ℝ 1 v) :
    (∫ x, v x * arcs lam (coeff lam) x ∂prob hl) =
      -(∫ x, marginal hl v x ∂prob hl) := by
  have he := q_swap hl hv
  have hi : Continuous (fun x => v x * arcs lam (coeff lam) x) :=
    hv.continuous.mul (A_cont (coeff_one hl) _)
  have hj : Continuous (fun x => 2 * marginal hl v x) :=
    continuous_const.mul (marginal_cont hl hv)
  simp_rw [q_product hl hv] at he
  rw [integral_add ((on_q hl).int hi) ((on_q hl).int hj), integral_const_mul] at he
  linarith

theorem residual_mean (hv : ContDiff ℝ 1 v) :
    (∫ x, v x * residual lam x ∂prob hl) = base hl (potential lam) v := by
  have hi : Continuous (drift (potential lam) v) :=
    ((regular hl).continuous_deriv (by norm_num)).mul hv.continuous
  have hj : Continuous (fun x => v x * arcs lam (coeff lam) x) :=
    hv.continuous.mul (A_cont (coeff_one hl) _)
  have he (x : ℝ) : v x * residual lam x =
      drift (potential lam) v x + v x * arcs lam (coeff lam) x := by
    unfold residual drift; ring
  simp_rw [he]
  rw [integral_add ((on_q hl).int hi) ((on_q hl).int hj),product_mean hl hv]
  rfl

#print axioms residual
#print axioms residual_smooth
#print axioms product_mean
#print axioms residual_mean
end SixBirdsBH.Replica.Gravitational.WallInverse
