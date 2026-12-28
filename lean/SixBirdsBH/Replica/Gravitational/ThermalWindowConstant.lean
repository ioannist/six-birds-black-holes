import SixBirdsBH.Replica.Gravitational.ThermalWindowCharged

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

/-- This positive ceiling is uniform in μ. Any smaller choice,
including the more restrictive certified schedule, works. -/
def ceiling := min ((d.r/2304)^2) ((d.r/(512*cg^2))^2)

theorem ceiling_pos : 0 < d.ceiling := by
  have := d.r_pos
  have := ThermalWindow.cg_pos
  unfold ceiling
  exact lt_min (pow_pos (div_pos d.r_pos (by norm_num)) _)
    (pow_pos (div_pos d.r_pos (mul_pos (by norm_num) (pow_pos ThermalWindow.cg_pos _))) _)

theorem independent (d' : Family) (hb : d.β = d'.β) (hk : d.κ = d'.κ) :
    d.r = d'.r ∧ d.ceiling = d'.ceiling := by
  simp only [ceiling,r,cγ,Cstar,Astar,cost,hb,hk,and_self]

end Family

#print axioms Family.ceiling
#print axioms Family.ceiling_pos
#print axioms Family.independent
end SixBirdsBH.Replica.Gravitational.ThermalWindow
