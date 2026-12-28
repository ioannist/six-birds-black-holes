import SixBirdsBH.Replica.Gravitational.ThermalWindowSchedule

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

theorem price_tail (h : 0 < x) (h0 : x ≤ (d.r/2304)^2) :
    6 * d.q x ≤ (7/24)*√(d.unitEnergy (d.q x) (d.clock x)) := by
  have hm := d.pos
  have hq := d.q_pos h
  have ha := d.clock_pos h
  have hr := d.r_pos
  have he : 2304*(d.q x)^2 ≤ d.unitEnergy (d.q x) (d.clock x) := by
    rw [unitEnergy,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (d.date_lower h h0) (sq_nonneg (d.q x))]
  apply le_of_sq_le_sq _ (by positivity)
  have hn : 0 ≤ d.unitEnergy (d.q x) (d.clock x) := by unfold unitEnergy;positivity
  rw [mul_pow (7/24:ℝ),sq_sqrt hn]
  nlinarith

theorem transfer (h : 0 < x) (h0 : x ≤ (d.r/2304)^2) {b e : ℝ}
    (hb : 0 ≤ b) (hfirst : d.born (d.q x) (d.clock x) = ENNReal.ofReal (b^2))
    (hrest : b ≤ √e+6*d.q x) (he : 0 ≤ e) :
    d.r/8*x^((3:ℝ)/2)*d.μ^(-70:ℤ) ≤ e := by
  let U := d.unitEnergy (d.q x) (d.clock x)
  have hu : 0 ≤ U := by
    have := d.q_pos h
    have := d.r_pos
    have := d.pos
    have := d.clock_pos h
    unfold U unitEnergy
    positivity
  have hl : (13/20)*√U ≤ b := by
    apply le_of_sq_le_sq _ hb
    rw [mul_pow,sq_sqrt hu]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      ((d.first (d.at_least h h0) (d.q x)).trans_eq hfirst)
  have hh : (43/120)*√U ≤ √e := by
    have ht : 6*d.q x ≤ (7/24)*√U := d.price_tail h h0
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_sqrt hu,sq_sqrt he] at hsq
  have hi : U/8 ≤ e := by linarith
  unfold U at hi
  rw [paid d h] at hi
  linarith

end Family

#print axioms Family.price_tail
#print axioms Family.transfer
end SixBirdsBH.Replica.Gravitational.ThermalWindow
