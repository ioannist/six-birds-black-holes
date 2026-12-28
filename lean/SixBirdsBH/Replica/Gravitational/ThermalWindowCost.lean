import SixBirdsBH.Replica.Gravitational.ThermalWindowFamily

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

theorem price : d.diffusion*d.eps = d.κ/(4*d.μ*(1+d.μ)) := by
  have := d.beta
  have := d.pos
  unfold diffusion phi eps
  field_simp

theorem amp_le : d.amp ≤ d.Astar := by
  have hm := d.pos
  have hk := d.heat
  have hx : d.diffusion*d.eps ≤ d.κ/8 := by
    rw [price,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [d.large]) hk.le
  have he : exp (16*d.diffusion*d.eps) ≤ exp (2*d.κ) := by
    rw [exp_le_exp,mul_assoc]
    linarith
  have hs : 32*√(π*d.diffusion*d.eps) ≤ 16*√(π*d.κ/2) := by
    rw [mul_assoc]
    apply le_of_sq_le_sq _ (by positivity)
    have hd : 0 < d.diffusion*d.eps := by rw [price];positivity
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hx pi_pos.le]
  exact add_le_add le_rfl (mul_le_mul hs he (exp_pos _).le (by positivity))

theorem basis_price : 16*d.phi^2/d.eps^2 ≤ 64/d.κ^2 * d.μ^4 := by
  have hk := d.heat
  have hb := d.beta
  have hm := d.pos
  have h : (1+d.μ)^2 ≤ (2*d.μ)^2 := pow_le_pow_left₀ (by positivity) (by linarith [d.large]) 2
  unfold phi eps
  field_simp
  nlinarith

theorem C_le : d.C ≤ d.Cstar*d.μ^4 := by
  have ha : 0 ≤ d.amp := by unfold amp; positivity
  have hk := d.heat
  unfold C Cstar
  refine (mul_le_mul d.basis_price (pow_le_pow_left₀ ha d.amp_le 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

end Family

#print axioms Family.price
#print axioms Family.amp_le
#print axioms Family.basis_price
#print axioms Family.C_le
end SixBirdsBH.Replica.Gravitational.ThermalWindow
