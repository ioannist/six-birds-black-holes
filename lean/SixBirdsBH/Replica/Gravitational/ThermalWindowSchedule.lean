import SixBirdsBH.Replica.Gravitational.ThermalWindowBorn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

def q (e : ℝ) := e / d.μ^44
def clock (e : ℝ) := d.μ^22 / √e

theorem q_eq (e : ℝ) : d.q e = e * d.μ ^ (-44:ℤ) := by
  rw [q,zpow_neg,div_eq_mul_inv]
  rfl
theorem clock_eq (e : ℝ) (he : 0 ≤ e) : d.clock e = e ^ (-(1/2):ℝ)* d.μ^22 := by
  rw [clock,Real.sqrt_eq_rpow,Real.rpow_neg he,div_eq_mul_inv,mul_comm]

theorem q_pos (h : 0 < x) : 0 < d.q x := div_pos h (pow_pos d.pos _)
theorem clock_pos (h : 0 < x) : 0 < d.clock x := div_pos (pow_pos d.pos _) (sqrt_pos_of_pos h)

theorem at_date (h : 0 < x) : d.q x * d.clock x ^2 = 1 := by
  have := d.pos
  rw [q,clock,div_pow,sq_sqrt h.le]
  field_simp

theorem date_lower (h : 0 < x) (h0 : x ≤ (d.r/2304)^2) :
    2304*d.μ^4 ≤ d.clock x*d.r := by
  have hr := d.r_pos
  have he : √x ≤ d.r/2304 := (Real.sqrt_le_iff).mpr ⟨by positivity,h0⟩
  have hm := d.pos
  have hi : d.μ^4 ≤ d.μ^22 := pow_le_pow_right₀ d.large (by decide)
  rw [clock,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he (pow_pos hm 4).le,
    mul_le_mul_of_nonneg_right hi hr.le]

theorem at_least (h : 0 < x) (h0 : x ≤ (d.r/2304)^2) : 4 ≤ d.clock x := by
  nlinarith [d.date_lower h h0,one_le_pow₀ (n := 4) d.large,
    mul_le_mul_of_nonneg_left d.r_le (d.clock_pos h).le]

theorem paid (h : 0 < x) :
    d.unitEnergy (d.q x) (d.clock x) = d.r*x^((3:ℝ)/2)*d.μ^(-70:ℤ) := by
  have he : x^((3:ℝ)/2) = x*√x := by
    rw [sqrt_eq_rpow,show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add h,rpow_one]
  rw [he,zpow_neg,unitEnergy,q,clock]
  have := d.pos
  field_simp
  rw [sq_sqrt h.le]

end Family

#print axioms Family.q
#print axioms Family.clock
#print axioms Family.q_eq
#print axioms Family.clock_eq
#print axioms Family.q_pos
#print axioms Family.clock_pos
#print axioms Family.at_date
#print axioms Family.date_lower
#print axioms Family.at_least
#print axioms Family.paid
end SixBirdsBH.Replica.Gravitational.ThermalWindow
