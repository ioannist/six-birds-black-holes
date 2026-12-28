import SixBirdsBH.Replica.Gravitational.ThermalMarkVertex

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

theorem quartet_bound (hx : 0 ≤ x) (hy : 0 ≤ y) :
    quartet x y ≤ (1+2*π)^2*(1+x+y)^6*exp (-π*(x+y)) := by
  have hh : G (x-y) ≤ (1+2*π)*(1+x+y)^3 := by
    have hu : G (x-y) = G |x-y| := by
      rcases le_total x y with h|h
      · rw [abs_of_nonpos (by linarith : x-y ≤ 0),evenG]
      rw [abs_of_nonneg (by linarith : 0 ≤ x-y)]
    rw [hu]
    apply (G_upper (abs_nonneg _)).trans
    apply (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le)
        (abs_nonneg _)))).trans
    have hq : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 1+|x-y| ≤ 1+x+y by linarith) 3) (by positivity)
  have hl := G_upper (show 0 ≤ x+y by positivity)
  have he := mul_le_mul hl hh (G_pos _).le (by positivity)
  rw [← add_assoc] at he
  unfold quartet
  apply (div_le_self (mul_nonneg (G_pos _).le (G_pos _).le) (by norm_num : (1:ℝ) ≤ 6)).trans
  exact he.trans (le_of_eq (by ring))

def density2 (a u h κ μ x y φ : ℝ) :=
  ρ x * ρ y * vertex κ μ x y * ‖Racah a u h y x φ‖^2

theorem beyond (u h y x : ℝ) :
    2*π*x + 2*π*y - π*(x+y) - 2*π*diag u h y x ≤ -π*(u+h) := by
  unfold diag
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (u+y) (h+x)) pi_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (u+y) (h+x)) pi_pos.le
  linarith

theorem two_body (ha : 2 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : 0 < κ)
    (hm : 0 < μ) (u h φ : ℝ) :
    density2 a u h κ μ x y φ ≤
      (1+2*π)^2/normalizer κ μ ^2 * exp (-π*(u+h)) *
        ((1+x+y)^8 * exp (heat κ μ x y)) := by
  have hc : 0 < normalizer κ μ := lt_of_lt_of_le (by positivity) (norm_lower hk hm)
  have hw := (whole ha u h y x φ).2
  have hq := quartet_bound hx hy
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq
    (exp_pos (heat κ μ x y)).le) (sq_nonneg (normalizer κ μ))
  have hr := mul_le_mul (rho_bound hx) (rho_bound hy) (rho_nonneg hy) (by positivity)
  have hp := mul_le_mul hr hh (vertex_pos hk hm x y).le (by positivity)
  unfold density2
  apply (mul_le_mul hp (pow_le_pow_left₀ (norm_nonneg _) hw 2) (sq_nonneg _) (by positivity)).trans
  let e := 2*π*x + 2*π*y - π*(x+y) - 2*π*diag u h y x
  calc
    _ = (1+2*π)^2/normalizer κ μ ^2 * exp e *
        ((x*y*(1+x+y)^6) * exp (heat κ μ x y)) := by
      rw [show e = 2*π*x + 2*π*y + -π*(x+y) + (-π*diag u h y x + -π*diag u h y x) by
        unfold e;ring,exp_add,exp_add,exp_add,exp_add]
      field_simp
    _ ≤ _ := by
      have hv : x*y*(1+x+y)^6 ≤ (1+x+y)^8 := by
        rw [show 8 = 2+6 by rfl,pow_add]
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hx hy]) (by positivity)
      have hd := Real.exp_le_exp.mpr (beyond u h y x)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
        (mul_le_mul_of_nonneg_right hv (exp_pos _).le) (by positivity) (by positivity)

#print axioms quartet_bound
#print axioms density2
#print axioms beyond
#print axioms two_body
end SixBirdsBH.Replica.Gravitational.ThermalMark
