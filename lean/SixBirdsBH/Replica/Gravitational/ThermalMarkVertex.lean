import SixBirdsBH.Replica.Gravitational.ThermalMarkRacah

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

def ρ (x : ℝ) := x*sinh (2*π*x)/π^2
def normalizer (κ μ : ℝ) :=
  16/κ^2 * μ^2*(1+μ)^2 *
  (1 + 16 * √(π*κ/(μ*(1+μ))) * exp (4*κ/(μ*(1+μ))))^2
def heat (κ μ x y : ℝ) := -(κ*(x^2+y^2)/(2*μ*(1+μ)))
def vertex (κ μ x y : ℝ) := quartet x y * exp (heat κ μ x y) / (normalizer κ μ)^2

theorem norm_lower (hk : 0 < κ) (hm : 0 < μ) : 16/κ^2*μ^4 ≤ normalizer κ μ := by
  let c := 16 * √(π*κ/(μ*(1+μ))) * exp (4*κ/(μ*(1+μ)))
  have he : 0 ≤ c := by unfold c;positivity
  unfold normalizer
  calc
    _ = 16/κ^2 * μ^2*μ^2 * 1 := by ring
    _ ≤ _ := by gcongr; nlinarith; nlinarith

theorem rho_pos (hx : 0 < x) : 0 < ρ x :=
  div_pos (mul_pos hx (sinh_pos_iff.mpr (by positivity))) (by positivity)
theorem rho_nonneg (hx : 0 ≤ x) : 0 ≤ ρ x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h];simp [ρ]
  exact (rho_pos h).le

theorem rho_bound (hx : 0 ≤ x) : ρ x ≤ x*exp (2*π*x)/(2*π^2) := by
  rw [ρ,sinh_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hx (exp_pos (-(2*π*x))).le) (sq_nonneg π)]

theorem G_pos (x : ℝ) : 0 < G x := by
  have ht : ∀ t : ℝ, 0 ≤ t → 0 < G t := by
    intro t h
    rw [G];split
    · norm_num
    rename_i hn
    have := lt_of_le_of_ne h (Ne.symm hn)
    exact div_pos (by positivity) (sinh_pos_iff.mpr (by positivity))
  rcases le_total 0 x with h|h
  · exact ht x h
  rw [← evenG]
  exact ht _ (by linarith)

theorem vertex_pos (hk : 0 < κ) (hm : 0 < μ) (x y : ℝ) :
    0 < vertex κ μ x y := by
  have hc : 0 < normalizer κ μ := lt_of_lt_of_le (by positivity) (norm_lower hk hm)
  unfold vertex quartet
  have := G_pos (x+y)
  have := G_pos (x-y)
  positivity

theorem damp_G (hx : 0 < x) :
    G x = (1+x^2)*2*π*x*exp (-π*x) / (1-exp (-(2*π*x))) := by
  have hp := mul_pos pi_pos hx
  have hw : 0 < 1-exp (-(2*π*x)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [G,if_neg hx.ne',div_eq_div_iff (sinh_pos_iff.mpr hp).ne' hw.ne',sinh_eq]
  have hi : exp (-π*x)*exp (π*x) = 1 := by rw [← exp_add]; ring_nf;simp
  have hj : exp (-π*x)*exp (-(π*x)) = exp (-(2*π*x)) := by rw [← exp_add];congr 1;ring
  linear_combination -(1+x^2)*π*x*hi + (1+x^2)*π*x*hj

theorem G_upper (hx : 0 ≤ x) :
    G x ≤ (1+2*π)*(1+x)^3*exp (-π*x) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h];simp [G,pi_pos.le]
  have hp := mul_pos pi_pos h
  have hw : 0 < 1-exp (-(2*π*x)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hz : 2*π*x ≤ (1+2*π*x)*(1-exp (-(2*π*x))) := by
    have hu := mul_le_mul_of_nonneg_right (add_one_le_exp (2*π*x)) (exp_pos (-(2*π*x))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hu
    linarith
  rw [damp_G h,div_le_iff₀ hw]
  calc
    _ = (1+x^2)*(2*π*x)*exp (-π*x) := by ring
    _ ≤ (1+x)^2*((1+2*π)*(1+x)*(1-exp (-(2*π*x))))*exp (-π*x) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact mul_le_mul (by nlinarith) (hz.trans (mul_le_mul_of_nonneg_right
        (show 1+2*π*x ≤ (1+2*π)*(1+x) by nlinarith [pi_pos]) hw.le)) (by positivity) (by positivity)
    _ = _ := by ring

#print axioms ρ
#print axioms normalizer
#print axioms heat
#print axioms vertex
#print axioms norm_lower
#print axioms rho_pos
#print axioms rho_nonneg
#print axioms rho_bound
#print axioms G_pos
#print axioms vertex_pos
#print axioms damp_G
#print axioms G_upper
end SixBirdsBH.Replica.Gravitational.ThermalMark
