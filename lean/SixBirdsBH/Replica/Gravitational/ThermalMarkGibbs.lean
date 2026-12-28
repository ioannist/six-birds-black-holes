import SixBirdsBH.Replica.Gravitational.ThermalMarkLower

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {x y u h s a b d φ κ β C : ℝ}
variable {i j : ℕ}
open scoped Classical

def main (z : ℝ) := 4*π*exp (-1*z^2)
def blanket (z : ℝ) := (4*π+2*|z|)*exp (-1*z^2)
def gibbs (μ z : ℝ) :=
  let s := center μ z
  if 0 ≤ s then s/μ * exp (-1*z^2) * (1-exp (-4*π*s)) else 0
def portion (μ z : ℝ) := gibbs μ z * take μ (center μ z)

/-- Exact coordinate change in the common trace, before normalizing. -/
theorem coordinate (hm : 0 < μ) (z : ℝ) (hz : 0 ≤ center μ z) :
    ρ (center μ z)*exp (-(center μ z)^2/(4*μ))*(2*√μ) =
      μ*√μ/π^2*exp (4*π^2*μ) * gibbs μ z := by
  let s := center μ z
  have he : 2*π*s + -s^2/(4*μ) = 4*π^2*μ + -1*z^2 := by
    unfold s center
    field_simp
    nlinarith [congrArg (fun a => a * z^2) (sq_sqrt hm.le)]
  have he' : exp (2*π*s) * exp (-s^2/(4*μ)) = exp (4*π^2*μ) * exp (-1*z^2) := by
    rw [← exp_add,← exp_add,he]
  have hi : exp (-(2*π*s)) * exp (-s^2/(4*μ)) =
      exp (4*π^2*μ)*exp (-1*z^2)*exp (-4*π*s) := by
    rw [← he',← exp_add,← exp_add,← exp_add];congr 1;ring
  unfold gibbs
  dsimp only
  rw [if_pos hz,ρ,sinh_eq]
  change s * ((exp (2*π*s) - exp (-(2*π*s)))/2)/π^2 * exp (-s^2/(4*μ))*_ =
    _ * (s/μ * exp (-1*z^2)*(1-exp (-4*π*s)))
  calc
    _ = s*√μ/π^2 * (exp (2*π*s)*exp (-s^2/(4*μ)) - exp (-(2*π*s))*exp (-s^2/(4*μ))) := by ring
    _ = _ := by rw [he',hi];field_simp

theorem both_meas (μ : ℝ) : Measurable (gibbs μ) ∧ Measurable (portion μ) := by
  have hc : Continuous (center μ) := by unfold center;fun_prop
  have hg : Measurable (gibbs μ) := by
    unfold gibbs
    dsimp only
    exact Measurable.ite (measurableSet_le measurable_const hc.measurable) (by fun_prop)
      measurable_const
  exact ⟨hg,hg.mul ((take_measurable μ).comp hc.measurable)⟩

theorem sandwich (hm : 1 ≤ μ) (z : ℝ) :
    0 ≤ portion μ z ∧ portion μ z ≤ gibbs μ z ∧ gibbs μ z ≤ blanket z := by
  have hp := one_pos.trans_le hm
  let s := center μ z
  unfold portion gibbs
  dsimp only
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := take_bounds hp h
    have hh := sub_nonneg.mpr (exp_le_one_iff.mpr (show -4*π*center μ z ≤ 0 by
      rw [neg_mul,neg_mul];exact neg_nonpos.mpr (by positivity)))
    refine ⟨by positivity, mul_le_of_le_one_right (by positivity) hu,?_⟩
    apply (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le)).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [div_le_iff₀ hp,center]
    have hv : √μ ≤ μ := by nlinarith [sq_sqrt hp.le]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self z) (sqrt_nonneg μ),
      mul_le_mul_of_nonneg_right hv (abs_nonneg z)]
  simp only [zero_mul,le_refl,true_and]
  unfold blanket;positivity

#print axioms main
#print axioms blanket
#print axioms gibbs
#print axioms portion
#print axioms coordinate
#print axioms both_meas
#print axioms sandwich
end SixBirdsBH.Replica.Gravitational.ThermalMark
