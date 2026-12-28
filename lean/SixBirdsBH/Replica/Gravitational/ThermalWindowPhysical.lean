import SixBirdsBH.Replica.Gravitational.ThermalWindowExponent
import SixBirdsBH.Replica.Gravitational.ThermalWindowDensities
import SixBirdsBH.Replica.Gravitational.ThermalWindowCost

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

/-- s is the higher spectral parameter in both rows. -/
def down (s t : ℝ) := d.core s t * exp (d.decay s t) / (d.C^2*d.Z)
def up (s t : ℝ) := d.core s t * exp (d.decay t s) / (d.C^2*d.Z)
def W (s t : ℝ) := d.sigma s*d.sigma t*quartet s t *
  exp (-(d.β+2*d.eps)*d.high s-2*d.eps*d.high t)/(d.C^2*d.Z)

theorem both (s t : ℝ) :
    d.down s t = s/(2*d.phi)*d.W s t ∧
    d.up s t = s/(2*d.phi)*d.W t s := by
  unfold down up W core
  rw [d.literal,d.literal,exchange t s,← d.jacobian s]
  constructor <;> ring

theorem kms (s t : ℝ) : d.down s t = exp (-d.β*(d.high s-d.high t)) * d.up s t := by
  have he : d.decay s t = -d.β*(d.high s-d.high t)+d.decay t s := by
    rw [← d.literal,← d.literal];ring
  rw [down,up,he,exp_add]
  ring

theorem real_gap (h : 0 ≤ s^2-4*d.phi*ν) : d.high s - d.high (d.low ν s) = ν := by
  have := d.phi_pos
  rw [high,high,low,Real.sq_sqrt h]
  field_simp
  ring

theorem mid_cost (hs : s ∈ d.window) (ht : 1 ≤ t) :
    d.mid^4 ≤ s*(s+t)^3 := by
  have hm := d.pos
  have hm0 : 0 ≤ d.mid := by unfold mid;positivity
  rw [show d.mid ^ 4 = d.mid * d.mid ^ 3 by ring]
  exact mul_le_mul hs.1 (pow_le_pow_left₀ hm0 (by linarith [hs.1]) 3)
    (pow_nonneg hm0 _) (hm0.trans hs.1)

end Family

#print axioms Family.down
#print axioms Family.up
#print axioms Family.W
#print axioms Family.both
#print axioms Family.kms
#print axioms Family.real_gap
#print axioms Family.mid_cost
end SixBirdsBH.Replica.Gravitational.ThermalWindow
