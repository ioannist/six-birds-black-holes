import SixBirdsBH.Replica.Gravitational.WallGaussianScale

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open Joint
variable {c L M B Ω S : ℝ} {T : Type*} {l : Filter T} {A J d K : T → ℝ}
variable (sch : Schedule l c L A J d K)

include sch

theorem fields_decay (hS : 0 ≤ S) (B M Ω : ℝ) :
    Tendsto (fun i => A i * (B * (100 * radiusPair (A i) S^2))) l (𝓝 0) ∧
    Tendsto (fun i => A i *
      twiceBill (A i) M B Ω (d i) (K i) (radiusPair (A i) S)) l (𝓝 0) := by
  have h₁ := (square_radius sch S).const_mul (100*B)
  have h₂ := ((sch.final_price M (B*8705) Ω).add
      ((square_radius sch S).const_mul (8700*B))).add
        ((weighted_radius sch hS).const_mul (8704*B*(1+M)))
  simp only [mul_zero,add_zero] at h₁ h₂
  refine ⟨h₁.congr (fun i => by ring),h₂.congr' ?_⟩
  filter_upwards [sch.dimension.eventually (eventually_gt_atTop 0)] with i hi
  unfold twiceBill
  field_simp

theorem scaled_limit {f g : T → ℝ} (h : ∀ᶠ i in l, |f i| ≤ g i)
    (ht : Tendsto (fun i => A i * g i) l (𝓝 0)) :
    Tendsto (fun i => A i * f i) l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h,sch.dimension.eventually (eventually_gt_atTop 0)] with i hi hd
  rw [sub_zero,Real.norm_eq_abs,abs_mul,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left hi hd.le

#print axioms fields_decay
#print axioms scaled_limit
end SixBirdsBH.Replica.Gravitational.WallInverse
