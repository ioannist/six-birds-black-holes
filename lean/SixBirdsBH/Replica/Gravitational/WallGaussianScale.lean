import SixBirdsBH.Replica.Gravitational.WallGaussianCount

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint
variable {c L M B Ω S : ℝ} {T : Type*} {l : Filter T} {A J d K : T → ℝ}
variable (sch : Schedule l c L A J d K)

include sch

theorem weighted_radius (hS : 0 ≤ S) :
    Tendsto (fun i => K i * radiusPair (A i) S) l (𝓝 0) := by
  have ht := (tendsto_log_atTop.comp sch.dimension).atTop_mul_const
    (by norm_num : (0:ℝ) < 1/8)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const S
  rw [zero_mul] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [count_bound sch, sch.dimension.eventually (eventually_gt_atTop 0)]
      with i hk hd
    rw [radiusPair_eq hd]
    exact mul_nonneg (zero_le_one.trans hk.1) (by positivity)
  · filter_upwards [count_bound sch, sch.dimension.eventually (eventually_gt_atTop 0)]
      with i hk hd
    change K i * radiusPair (A i) S ≤ exp (-(log (A i) * (1/8))) * S
    rw [radiusPair_eq hd,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hS
    rw [← exp_log (zero_lt_one.trans_le hk.1),←exp_add]
    exact exp_le_exp.mpr (by linarith [hk.2])

theorem square_radius (S : ℝ) :
    Tendsto (fun i => A i * radiusPair (A i) S ^ 2) l (𝓝 0) := by
  have ht := (tendsto_log_atTop.comp sch.dimension).atTop_mul_const
    (by norm_num : (0:ℝ) < 3/4)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const (S^2)
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [sch.dimension.eventually (eventually_gt_atTop 0)] with i hi
  change exp (-(log (A i) * (3/4))) * S^2 = _
  rw [radiusPair_eq hi,mul_pow,←exp_nat_mul,←mul_assoc]
  conv_rhs => lhs; lhs; rw [←exp_log hi]
  rw [←exp_add]
  push_cast
  ring_nf

#print axioms weighted_radius
#print axioms square_radius
end SixBirdsBH.Replica.Gravitational.WallInverse
