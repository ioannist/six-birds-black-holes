import SixBirdsBH.Replica.Gravitational.ThermalWindowQuartet

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

/-- The shrinking, two-flavour family, with right ADM frequencies. -/
structure Family where
  β : ℝ
  κ : ℝ
  μ : ℝ
  beta : 0 < β
  heat : 0 < κ
  large : 1 ≤ μ
  size : β ≤ μ

namespace Family
variable (d : Family)
theorem pos : 0 < d.μ := one_pos.trans_le d.large
def phi := d.β*d.μ
def eps := d.κ*d.β/(1+d.μ)
def diffusion := 1/(4*d.phi)
def amp := 1+32*√(π*d.diffusion*d.eps)*exp (16*d.diffusion*d.eps)
def C := 16*d.phi^2/d.eps^2 * d.amp^2
def Astar := 1+16*√(π*d.κ/2)*exp (2*d.κ)
def Cstar := 64/d.κ^2 * d.Astar^2
def Z := 4*d.μ*√d.μ*exp (4*π^2*d.μ)/√π

def cost := -1/4-6*d.β-d.κ*(4*π+1)^2
def cγ := (8*d.β*π*√π/(3*d.Cstar^2))*exp d.cost
def r := min 1 (4*π*d.cγ)

theorem phi_pos : 0 < d.phi := mul_pos d.beta d.pos
theorem eps_pos : 0 < d.eps := by
  have := d.beta
  have := d.heat
  have := d.pos
  unfold eps
  positivity
theorem C_pos : 0 < d.C := by
  have := d.phi_pos
  have := d.eps_pos
  unfold C amp
  positivity
theorem Cs_pos : 0 < d.Cstar := by
  have := d.heat
  unfold Cstar Astar
  positivity
theorem Z_pos : 0 < d.Z := by
  have := d.pos
  unfold Z
  positivity
theorem cg_pos : 0 < d.cγ := by
  have := d.beta
  have := d.Cs_pos
  unfold cγ
  positivity
theorem r_pos : 0 < d.r := by
  have := d.cg_pos
  unfold r
  positivity
theorem r_le : d.r ≤ 1 := min_le_left _ _
end Family

#print axioms Family
#print axioms Family.phi
#print axioms Family.eps
#print axioms Family.amp
#print axioms Family.C
#print axioms Family.Cstar
#print axioms Family.Z
#print axioms Family.cγ
#print axioms Family.r
#print axioms Family.C_pos
#print axioms Family.Z_pos
#print axioms Family.r_pos
end SixBirdsBH.Replica.Gravitational.ThermalWindow
