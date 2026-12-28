import SixBirdsBH.Singularity.RetirementSlopeEuler
import SixBirdsBH.Singularity.RetirementEulerRecover

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1300000

namespace Frozen
variable (p : Frozen)
theorem slope_limit : Tendsto (fun r : ℝ => r^(2+p.k)*p.slope r) atTop (𝓝 p.a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hu := p.z_jet.value.const_mul p.charge
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [p.slope_bound,eventually_gt_atTop (0:ℝ)] with x he hx
  have ha := mul_le_mul_of_nonneg_left he.2.1 (Real.rpow_nonneg hx.le (2+p.k))
  have h₁ : x^(2+p.k)*x^(-2-p.k)=1 := by
    rw [← Real.rpow_add hx,show (2+p.k)+(-2-p.k)=0 by ring,Real.rpow_zero]
  have h₂ : x^(2+p.k)*x^(-2-2*p.k)=p.z x := by
    rw [← Real.rpow_add hx,show (2+p.k)+(-2-2*p.k)= -p.k by ring,z]
  rw [← abs_of_pos (Real.rpow_pos_of_pos hx (2+p.k)),← abs_mul,mul_sub,
     mul_left_comm _ p.a,h₁,mul_one,abs_of_pos (Real.rpow_pos_of_pos hx (2+p.k)),
     mul_left_comm _ p.charge,h₂] at ha
  rw [Real.dist_eq]
  exact ha

theorem density_rate :
    (∀ᶠ r in atTop, DifferentiableAt ℝ p.density r ∧ ContinuousAt (deriv p.density) r) ∧
    Tendsto (fun r : ℝ => r^(2+p.k)*deriv p.density r)
      atTop (𝓝 (-(1+p.k)*(p.d*p.k))) := by
  have hu : Tendsto (fun r : ℝ => r^p.k*euler p.mass r) atTop (𝓝 (p.d*p.k)) := by
    refine p.density_limit.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [add_comm,Real.rpow_add_one hr.ne',mul_assoc]
    rfl
  have hh := remove_weight (n:=1) (g:=p.density) p.mass_second.next
    (Eventually.of_forall fun r => by rw [Real.rpow_one]; rfl) hu
  rw [show 1+p.k+1 = 2+p.k by ring,show -p.k*(p.d*p.k)-1*(p.d*p.k)=
     -(1+p.k)*(p.d*p.k) by ring] at hh
  exact hh

theorem slope_rate :
    (∀ᶠ r in atTop, DifferentiableAt ℝ p.slope r ∧ ContinuousAt (deriv p.slope) r) ∧
    Tendsto (fun r : ℝ => r^(3+p.k)*deriv p.slope r)
      atTop (𝓝 (-(2+p.k)*p.a)) := by
  have hu : Tendsto (fun r : ℝ => r^p.k*p.scaledSlope r) atTop (𝓝 p.a) := by
    refine p.slope_limit.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [add_comm,Real.rpow_add hr,Real.rpow_two,mul_assoc]
    rfl
  have hh := remove_weight (n:=2) (g:=p.slope) p.slope_first
    (Eventually.of_forall fun r => by rw [Real.rpow_two]; rfl) hu
  rw [show 1+p.k+2 = 3+p.k by ring,show -p.k*p.a-2*p.a= -(2+p.k)*p.a by ring] at hh
  exact hh
end Frozen

#print axioms Frozen.slope_limit
#print axioms Frozen.density_rate
#print axioms Frozen.slope_rate
end SixBirdsBH.Singularity.Retirement
