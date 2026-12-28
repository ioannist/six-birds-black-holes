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

def rho (s : ℝ) := s*sinh (2*π*s)/π^2
def sigma (s : ℝ) := 2*d.phi*sinh (2*π*s)/π^2
def core (s t : ℝ) := rho s*d.sigma t*quartet s t

theorem jacobian (s : ℝ) : s/(2*d.phi)*d.sigma s = rho s := by
  have := d.phi_pos
  unfold sigma rho
  field_simp

theorem rho_ge (hs : 1 ≤ s) : s*exp (2*π*s)/(4*π^2) ≤ rho s := by
  have hp : 1 ≤ 2*π*s := by nlinarith [Real.pi_gt_three]
  unfold rho
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_left (sinh_big hp) (show 0 ≤ s*π^2 by positivity)
  linarith

theorem sigma_ge (ht : 1 ≤ t) : d.phi*exp (2*π*t)/(2*π^2) ≤ d.sigma t := by
  have hp : 1 ≤ 2*π*t := by nlinarith [Real.pi_gt_three]
  unfold sigma
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := d.phi_pos
  have he := mul_le_mul_of_nonneg_left (sinh_big hp) (show 0 ≤ d.phi*π^2 by positivity)
  linarith

theorem quartet_ge (ht : 1 ≤ t) (hst : t ≤ s) :
    2*π*(s+t)^3*exp (-(π*(s+t)))*exp (-(π*(s-t)))/6 ≤ quartet s t := by
  have h := sum_lower (show 0 < s+t by linarith)
  have he := diff_lower (sub_nonneg.mpr hst)
  have hp : 0 < s+t := by linarith
  have hn : 0 ≤ G (s+t) := le_trans (by positivity) h
  exact div_le_div_of_nonneg_right (mul_le_mul h he (exp_pos _).le hn) (by norm_num)

theorem core_ge (ht : 1 ≤ t) (hst : t ≤ s) :
    d.phi*s*(s+t)^3/(24*π^3)*exp (2*π*t) ≤ d.core s t := by
  have hr := rho_ge (ht.trans hst)
  have hσ := d.sigma_ge ht
  have hg := quartet_ge ht hst
  have := d.phi_pos
  have hs : 1 ≤ s := ht.trans hst
  have hr0 : 0 ≤ rho s := le_trans (by positivity) hr
  have hσ0 : 0 ≤ d.sigma t := le_trans (by positivity) hσ
  have hm := mul_le_mul (mul_le_mul hr hσ (by positivity) hr0) hg (by positivity)
    (mul_nonneg hr0 hσ0)
  refine le_trans (le_of_eq ?_) hm
  have he : exp (2*π*s)*exp (2*π*t)*exp (-(π*(s+t)))*exp (-(π*(s-t))) =
      exp (2*π*t) := by
    rw [← exp_add,← exp_add,← exp_add];congr 1;ring
  nth_rw 1 [← he]
  field_simp
  ring

end Family

#print axioms Family.rho
#print axioms Family.sigma
#print axioms Family.core
#print axioms Family.jacobian
#print axioms Family.rho_ge
#print axioms Family.sigma_ge
#print axioms Family.quartet_ge
#print axioms Family.core_ge
end SixBirdsBH.Replica.Gravitational.ThermalWindow
