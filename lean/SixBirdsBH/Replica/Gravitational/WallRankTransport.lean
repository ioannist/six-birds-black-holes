import SixBirdsBH.Replica.Gravitational.WallRankDecay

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

include bey

theorem stronger :
    Tendsto (fun d : ℕ => (d:ℝ)^(3/2:ℝ)*secondCost hl d) atTop (𝓝 0) := by
  have ht := ((distance_decay hl bey).const_mul 2).add
    (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      tendsto_natCast_atTop_atTop).const_mul (8*(bohrRawRadius lam)^2))
  rw [mul_zero,mul_zero,add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (by positivity) (cost_nn hl)) ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  have hp : (0:ℝ) < d := by
    have : 0 < d := by omega
    positivity
  refine (mul_le_mul_of_nonneg_left (cost_mean hl hD) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply]
  rw [show -(1/2:ℝ) = 3/2 + (-1)*(2:ℕ) by norm_num,rpow_add hp,
    rpow_mul_natCast hp.le,rpow_neg_one]
  ring

theorem stronger_first :
    Tendsto (fun d : ℕ => (d:ℝ)^(3/4:ℝ)*firstCost hl d) atTop (𝓝 0) := by
  have ht := (stronger hl bey).sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun d =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => positive_cost hl)) ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hD
  refine (mul_le_mul_of_nonneg_left (cost_variance hl hD) (by positivity)).trans_eq ?_
  rw [show (3/2:ℝ) = 3/4*(2:ℕ) by norm_num,rpow_mul_natCast (Nat.cast_nonneg _),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

#print axioms stronger
#print axioms stronger_first
end SixBirdsBH.Replica.Gravitational.WallInverse
