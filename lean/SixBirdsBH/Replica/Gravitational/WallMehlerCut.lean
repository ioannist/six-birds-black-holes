import SixBirdsBH.Replica.Gravitational.WallMehlerSeries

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

variable {q d R u x y L : ℝ} {z : Plane}

def logFloor (d x : ℝ) := Real.log (x^2 + smoothTransition (d^2-x^2)) / 2

theorem floor_positive (hd : 0 < d) (x : ℝ) : 0 < x^2 + smoothTransition (d^2-x^2) := by
  rcases lt_or_ge (x^2) (d^2) with h|h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (smoothTransition.pos_of_pos (sub_pos.mpr h))
  · rw [smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),add_zero]
    exact (sq_pos_of_pos hd).trans_le h

theorem logFloor_eq (hd : 0 < d) (hx : d ≤ x) : logFloor d x = Real.log x := by
  have he := pow_le_pow_left₀ hd.le hx 2
  rw [logFloor,smoothTransition.zero_of_nonpos (sub_nonpos.mpr he),add_zero,log_pow]
  push_cast;ring

theorem logFloor_reg (hd : 0 < d) : ContDiff ℝ 3 (logFloor d) := by
  have hg : ContDiff ℝ 3 smoothTransition := smoothTransition.contDiff (n := 3)
  exact ((show ContDiff ℝ 3 (fun x : ℝ => x^2 + smoothTransition (d^2-x^2))
    by fun_prop).log (fun x => (floor_positive hd x).ne')).div_const _

def fade (R x : ℝ) := smoothTransition (((R+1)^2 - x^2) / ((R+1)^2-R^2))
def mask (R : ℝ) (z : Plane) := fade R z.1 * fade R z.2

theorem fade_center (hx : |x| ≤ R) : fade R x = 1 := by
  have hp : 0 ≤ R := (abs_nonneg _).trans hx
  refine smoothTransition.one_of_one_le ((le_div_iff₀ (by nlinarith :
    0 < (R+1)^2-R^2)).mpr ?_)
  nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _))]

theorem fade_out (hR : 0 ≤ R) (hx : R+1 < |x|) : fade R x = 0 := by
  have he : |R+1| < |x| := by rw [abs_of_pos (by linarith : 0 < R+1)];exact hx
  exact smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sq_lt_sq.mpr he).le) (by nlinarith))

theorem mask_reg (R : ℝ) : ContDiff ℝ 3 (mask R) := by
  have hg : ContDiff ℝ 3 smoothTransition := smoothTransition.contDiff (n := 3)
  unfold mask fade;fun_prop

theorem masked_out (hR : 0 ≤ R) (hz : R+1 < ‖z‖) : mask R z = 0 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hz
  rcases lt_max_iff.mp hz with h|h
  · rw [mask,fade_out hR h,zero_mul]
  · rw [mask,fade_out hR h,mul_zero]

#print axioms logFloor
#print axioms floor_positive
#print axioms logFloor_eq
#print axioms logFloor_reg
#print axioms fade
#print axioms mask
#print axioms fade_center
#print axioms fade_out
#print axioms mask_reg
#print axioms masked_out
end SixBirdsBH.Replica.Gravitational.WallInverse
