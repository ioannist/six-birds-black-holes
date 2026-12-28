import SixBirdsBH.Replica.Gravitational.ThermalWindowDetuning

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

theorem omega_mean :
    (∫⁻ ω in Set.Icc (1:ℝ) 3, ENNReal.ofReal ω) = ENNReal.ofReal 4 := by
  have hi : IntegrableOn (fun x : ℝ => x) (Set.Icc (1:ℝ) 3) volume :=
    continuous_id.integrableOn_Icc
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Set.Icc (1:ℝ) 3))] (fun x : ℝ => x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact le_trans (by norm_num : (0:ℝ) ≤ 1) hx.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3),
    integral_id]
  norm_num

theorem born_ge (ht : 4 ≤ T) (q : ℝ) :
    ENNReal.ofReal ((50/9)*q^2*T*d.base) ≤ d.born q T := by
  let c := q^2/2*(d.base*(25/9)*T)
  have hc : 0 ≤ c := by have := d.base_pos; unfold c;positivity
  have he (ω : ℝ) (hw : ω ∈ Set.Icc (1:ℝ) 3) :
      ENNReal.ofReal c * ENNReal.ofReal ω ≤ ENNReal.ofReal (q^2/2*ω)*d.rate T ω := by
    rw [← ENNReal.ofReal_mul hc,show c*ω = q^2/2*ω*(d.base*(25/9)*T) by unfold c;ring]
    have hn : 0 ≤ ω := le_trans zero_le_one hw.1
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (d.rate_ge ht hw) _
  have hx := setLIntegral_mono' (μ := volume) measurableSet_Icc he
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,omega_mean,
    ← ENNReal.ofReal_mul hc,show c*4 = 50/9*q^2*T*d.base by unfold c;ring] at hx
  exact hx

def unitEnergy (q T : ℝ) := q^2*T*d.r/d.μ^4

theorem first (ht : 4 ≤ T) (q : ℝ) :
    ENNReal.ofReal ((13/20)^2*d.unitEnergy q T) ≤ d.born q T := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (d.born_ge ht q)
  have hr : d.r ≤ 4*π*d.cγ := min_le_right _ _
  have hp : π ≤ 22/7 := by linarith [Real.pi_lt_d4]
  have hu : (13/20)^2*d.r ≤ (50/9)*d.cγ := by
    nlinarith [mul_le_mul_of_nonneg_right hp d.cg_pos.le,d.cg_pos]
  unfold unitEnergy base
  have := d.pos
  have hm := mul_le_mul_of_nonneg_left hu (show 0 ≤ q^2*T/d.μ^4 by positivity)
  convert hm using 1 <;> ring

end Family

#print axioms Family.omega_mean
#print axioms Family.born_ge
#print axioms Family.unitEnergy
#print axioms Family.first
end SixBirdsBH.Replica.Gravitational.ThermalWindow
