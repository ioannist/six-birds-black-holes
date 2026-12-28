import SixBirdsBH.Singularity.RetirementRadialLimits
import SixBirdsBH.Closure.Smoothness.RetimedCommonRate

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

open SixBirdsBH.Closure.Smoothness.NarrowStation
namespace Frozen
variable (p : Frozen)

def Room : Prop := p.a < p.k*(p.k+3)*p.d/(4*(2+p.k))

theorem room_of_seed {μ ζ : ℝ} (hμ : 0 < μ) (hζ : ζ < (p.k+3)/(4*(p.k+2)))
    (hd : p.d = μ/p.k) (ha : p.a = ζ*μ) : p.Room := by
  have hk := p.small.1
  unfold Room
  rw [ha,hd,lt_div_iff₀ (by positivity)]
  have he : p.k*(p.k+3)*(μ/p.k) = (p.k+3)*μ := by field_simp
  rw [he]
  have h := (lt_div_iff₀ (show 0 < 4*(p.k+2) by positivity)).mp hζ
  linarith [mul_lt_mul_of_pos_right h hμ]

theorem room_cost (h : p.Room) : (2+p.k)*p.a < p.d*p.k := by
  have hd := mul_pos p.deficit p.small.1
  have hk := p.small.1
  have e := (lt_div_iff₀ (show 0 < 4*(2+p.k) by positivity)).mp h
  linarith [mul_lt_mul_of_pos_right (show p.k+3 < 4 by linarith [p.small.2]) hd]

theorem mild : Tendsto (fun r => r*p.slope r) atTop (𝓝 0) := by
  have hh := (p.slope_limit.mul p.z_jet.value).mul p.H_jet.value
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp only [z,H,Pi.mul_apply]
  rw [mul_right_comm _ _ (x^(-p.k)),← Real.rpow_add hx, add_neg_cancel_right,
    Real.rpow_two]
  field_simp

theorem reserves (h : p.Room) : ∀ᶠ r in atTop,
    0 < r ∧ 0 < p.mass r ∧ 2*p.mass r ≤ r ∧ 0 < p.density r ∧ 0 < p.slope r ∧
    r*p.slope r ≤ 1/12 ∧ 3*p.density r ≤ 2*p.density r-r*deriv p.density r ∧
    -p.density r ≤ r^2*deriv p.slope r := by
  have hk := mul_pos p.deficit p.small.1
  have hi := (p.density_rate.2.add p.density_limit).eventually
    (gt_mem_nhds (show -(1+p.k)*(p.d*p.k)+p.d*p.k < 0 by
       linarith [mul_pos p.small.1 hk]))
  have hj := (p.slope_rate.2.add p.density_limit).eventually
    (lt_mem_nhds (show 0 < -(2+p.k)*p.a+p.d*p.k by linarith [p.room_cost h]))
  filter_upwards [eventually_gt_atTop (0:ℝ),p.mass_jet.value.eventually
    (Ioo_mem_nhds p.μ_pos (show p.μ < p.μ+1 by linarith)),
    eventually_ge_atTop (2*(p.μ+1)),p.tail,p.slope_bound,p.mild.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num)),hi,hj] with r hr hm hb hn hf ht hx hy
  refine ⟨hr,hm.1,by linarith [hm.2],hn.1,hf.1,le_of_lt ht,?_⟩
  have hx' : r*deriv p.density r+p.density r < 0 := by
    apply (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hr (1+p.k))).mp
    rw [mul_zero]
    rw [mul_add,← mul_assoc,← Real.rpow_add_one hr.ne',show 1+p.k+1=2+p.k by ring]
    exact hx
  have hy' : 0 < r^2*deriv p.slope r+p.density r := by
    apply pos_of_mul_pos_right _ (Real.rpow_nonneg hr.le (1+p.k))
    rw [mul_add,← mul_assoc,← Real.rpow_two,← Real.rpow_add hr,show 1+p.k+2=3+p.k by ring]
    exact hy
  constructor <;> linarith
end Frozen

#print axioms Frozen.room_of_seed
#print axioms Frozen.room_cost
#print axioms Frozen.mild
#print axioms Frozen.reserves
end SixBirdsBH.Singularity.Retirement
