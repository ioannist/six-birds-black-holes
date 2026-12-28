import SixBirdsBH.Replica.Gravitational.ThermalWindowPhysical

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

def base := d.cγ/d.μ^4

theorem price_exact : d.base / √d.μ * ((d.Cstar*d.μ^4)^2 * d.Z) =
    d.phi*d.mid^4/(24*π^3)*(exp (4*π^2*d.μ)*exp d.cost) := by
  have := d.Cs_pos
  have := d.pos
  unfold base cγ phi mid Z
  field_simp
  ring

theorem base_pos : 0 < d.base := div_pos d.cg_pos (pow_pos d.pos _)

theorem weight_ge (hs : s ∈ d.window) (ht : 1 ≤ t) (hst : t ≤ s)
    (hgap : 2*π*t ≥ 2*π*s-6*d.β) :
    d.base / √d.μ ≤ d.down s t := by
  have hp := d.phi_pos
  have hz := d.Z_pos
  have hc := d.C_pos
  have hm := d.pos
  have hg := d.base_pos
  rw [down,le_div_iff₀ (by positivity)]
  have he : d.phi*d.mid^4/(24*π^3) ≤ d.phi*s*(s+t)^3/(24*π^3) := by
    rw [mul_assoc d.phi s]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (d.mid_cost hs ht) hp.le) (by positivity)
  have he' : d.phi*d.mid^4/(24*π^3)*exp (2*π*t) ≤ d.core s t :=
    le_trans (mul_le_mul_of_nonneg_right he (exp_pos _).le) (d.core_ge ht hst)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hc.le d.C_le 2) hz.le) (by positivity : 0 ≤ d.base / √d.μ)).trans ?_
  rw [price_exact]
  refine le_trans (mul_le_mul_of_nonneg_left (d.exponent hs ht hst hgap) (by positivity)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he' (exp_pos _).le

theorem on_strip (hs : s ∈ d.window) (hv : ν ∈ Set.Icc (1/2:ℝ) (7/2)) :
    d.base / √d.μ ≤ d.down s (d.low ν s) := by
  obtain ⟨_,_,h1,h2,h3⟩ := d.strip hs hv
  exact d.weight_ge hs h1 h2 h3

end Family

#print axioms Family.base
#print axioms Family.price_exact
#print axioms Family.base_pos
#print axioms Family.weight_ge
#print axioms Family.on_strip
end SixBirdsBH.Replica.Gravitational.ThermalWindow
