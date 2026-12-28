import SixBirdsBH.Replica.Gravitational.WallLatentAverage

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

variable {vD : ℕ → ℝ → ℝ} {S : ℝ} {x y z : ℝ}

variable (hf : ContDiff ℝ 2 f) (hr : Row b K (deriv f))


theorem grain_tends (S : ℝ) : Tendsto (fun d => grain d S) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/8)).comp
    tendsto_natCast_atTop_atTop).mul_const S
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  simp only [Function.comp_apply,grain,bohr_latent_scale_exact hd,neg_div]

theorem grain_square (S : ℝ) :
    Tendsto (fun d : ℕ => (d:ℝ)*grain d S^2) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    tendsto_natCast_atTop_atTop).mul_const (S^2)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  simp only [Function.comp_apply,grain,bohr_latent_scale_exact hd,mul_pow]
  rw [show -(3/4:ℝ) = 1+(-7/8)*(2:ℕ) by norm_num,rpow_add (by positivity),
    rpow_one,rpow_mul_natCast (Nat.cast_nonneg d),mul_assoc]

include bey in
theorem distance_paid :
    Tendsto (fun d : ℕ => (d:ℝ)*meanDistance hl d) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (meanDistance_nn hl)) ?_ (distance_decay hl bey)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  apply mul_le_mul_of_nonneg_right _ (meanDistance_nn hl)
  conv_lhs => rw [←Real.rpow_one (d:ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by norm_num)

theorem grain_fits (S : ℝ) (hw : wall lam < b) :
    ∀ᶠ d in atTop, grain d S ≤ 1 ∧ wall lam + 2*grain d S ≤ b := by
  have ha := ((grain_tends S).const_mul 2).const_add (wall lam)
  rw [mul_zero,add_zero] at ha
  exact ((grain_tends S).eventually_le_const zero_lt_one).and (ha.eventually_le_const hw)

#print axioms grain_tends
#print axioms grain_square
#print axioms distance_paid
#print axioms grain_fits
end SixBirdsBH.Replica.Gravitational.WallInverse
