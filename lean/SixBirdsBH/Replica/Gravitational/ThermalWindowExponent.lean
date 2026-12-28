import SixBirdsBH.Replica.Gravitational.ThermalWindowStrip

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

def decay (s t : ℝ) := -s^2/(4*d.μ)-d.κ*(s^2+t^2)/(2*d.μ*(1+d.μ))

theorem literal (s t : ℝ) :
    -(d.β+2*d.eps)*d.high s-2*d.eps*d.high t = d.decay s t := by
  have := d.beta
  have := d.pos
  unfold high phi eps decay
  field_simp
  ring

theorem bump (hs : s ∈ d.window) : 4*π^2*d.μ-1/4 ≤ 2*π*s-s^2/(4*d.μ) := by
  have hp := d.pos
  have hd : (s-d.mid)^2 ≤ d.μ := by
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hs.1)
      (sub_le_iff_le_add'.mpr hs.2) 2) (sq_sqrt hp.le).le
  unfold mid at hd
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  nlinarith

theorem extra (hs : s ∈ d.window) (ht : 1 ≤ t) (hst : t ≤ s) :
    d.κ*(s^2+t^2)/(2*d.μ*(1+d.μ)) ≤ d.κ*(4*π+1)^2 := by
  have hm := d.pos
  have hk := d.heat
  rw [div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have ht2 := pow_le_pow_left₀ (by linarith : 0 ≤ t) hst 2
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ s) (d.in_window hs).2 2
  rw [mul_pow] at he
  nlinarith [mul_nonneg (sq_nonneg (4*π+1)) hm.le]

theorem exponent (hs : s ∈ d.window) (ht : 1 ≤ t) (hst : t ≤ s)
    (hgap : 2*π*t ≥ 2*π*s-6*d.β) :
    exp (4*π^2*d.μ)*exp d.cost ≤ exp (2*π*t)*exp (d.decay s t) := by
  rw [← exp_add,← exp_add,exp_le_exp,decay,cost,neg_div (4*d.μ) (s^2)]
  linarith [d.bump hs,d.extra hs ht hst]

end Family

#print axioms Family.decay
#print axioms Family.literal
#print axioms Family.bump
#print axioms Family.extra
#print axioms Family.exponent
end SixBirdsBH.Replica.Gravitational.ThermalWindow
