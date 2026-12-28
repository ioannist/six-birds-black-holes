import SixBirdsBH.Replica.Gravitational.ThermalMarkCancellation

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

theorem decay (hk : 0 < κ) (hm : 1 ≤ μ) (x y : ℝ) :
    (1+x+y)/μ + heat κ μ x y ≤ 1 + 8/κ + (-μ⁻¹)*x + (-μ⁻¹)*y := by
  have hp : 0 < μ := by linarith
  have hh : heat κ μ x y ≤ -(κ*(x^2+y^2)/(4*μ^2)) := by
    unfold heat
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
  apply (add_le_add_right hh _).trans
  field_simp
  nlinarith [sq_nonneg (κ*x-4*μ),sq_nonneg (κ*y-4*μ),
    mul_nonneg (mul_nonneg hk.le hp.le) (sub_nonneg.mpr hm)]

def capPrice (κ : ℝ) := (1+2*π)^2/(16/κ^2)^2 * (8:ℕ).factorial * exp (1+8/κ)

theorem C_pos (hk : 0 < κ) : 0 < capPrice κ := by unfold capPrice; positivity

theorem poly (hk : 0 < κ) (hm : 1 ≤ μ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+x+y)^8 * exp (heat κ μ x y) ≤
      μ^8 * (8:ℕ).factorial * exp (1+8/κ)*exp ((-μ⁻¹)*x)*exp ((-μ⁻¹)*y) := by
  have hp : 0 < μ := by linarith
  have hw := (div_le_iff₀ (by positivity : 0 < ((8:ℕ).factorial:ℝ))).mp
    (pow_div_factorial_le_exp ((1+x+y)/μ) (by positivity) 8)
  rw [div_pow,div_le_iff₀ (by positivity)] at hw
  apply (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans
  have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (decay hk hm x y))
    (show 0 ≤ μ^8 * (8:ℕ).factorial by positivity)
  simp only [exp_add] at hb ⊢
  linarith

theorem simple (hk : 0 < κ) (hm : 1 ≤ μ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+2*π)^2/normalizer κ μ ^2 * ((1+x+y)^8 * exp (heat κ μ x y)) ≤
      capPrice κ*exp ((-μ⁻¹)*x)*exp ((-μ⁻¹)*y) := by
  have hp : 0 < μ := by linarith
  have hh := div_le_div_of_nonneg_left (sq_nonneg (1+2*π))
    (show 0 < (16/κ^2*μ^4)^2 by positivity)
    (pow_le_pow_left₀ (by positivity) (norm_lower hk hp) 2)
  apply (mul_le_mul hh (poly hk hm hx hy) (by positivity) (by positivity)).trans
  apply le_of_eq
  unfold capPrice
  field_simp

theorem vacant (hk : 0 < κ) (hm : 1 ≤ μ) (hu : 0 ≤ u) (hh : 0 ≤ h) :
    vertex κ μ u h ≤ capPrice κ * exp (-π*(u+h)) := by
  have hp := one_pos.trans_le hm
  have ha := mul_le_mul_of_nonneg_right (quartet_bound hu hh) (exp_pos (heat κ μ u h)).le
  have hd := div_le_div_of_nonneg_right ha (sq_nonneg (normalizer κ μ))
  refine hd.trans ?_
  have hi := simple hk hm hu hh
  have he (z : ℝ) (hz : 0 ≤ z) : exp (-μ⁻¹*z) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hz)
  have hc := C_pos hk
  have hv := hi.trans ((mul_le_of_le_one_right (by positivity) (he h hh)).trans
    (mul_le_of_le_one_right hc.le (he u hu)))
  have hb := mul_le_mul_of_nonneg_right hv (exp_pos (-π*(u+h))).le
  apply le_trans _ hb
  rw [show (1+2*π)^2*(1+u+h)^6*exp (-π*(u+h))*exp (heat κ μ u h)/normalizer κ μ ^2 =
      (1+2*π)^2/normalizer κ μ ^2 * ((1+u+h)^6 * exp (heat κ μ u h)) * exp (-π*(u+h))
        by ring]
  gcongr <;> linarith

theorem occupied (ha : 2 ≤ a) (hk : 0 < κ) (hm : 1 ≤ μ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (u h φ : ℝ) :
    density2 a u h κ μ x y φ ≤
      capPrice κ * exp (-π*(u+h))*exp ((-μ⁻¹)*x)*exp ((-μ⁻¹)*y) := by
  apply (two_body ha hx hy hk (one_pos.trans_le hm) u h φ).trans
  convert mul_le_mul_of_nonneg_right (simple hk hm hx hy) (exp_pos (-π*(u+h))).le using 1 <;> ring

#print axioms decay
#print axioms capPrice
#print axioms C_pos
#print axioms poly
#print axioms simple
#print axioms vacant
#print axioms occupied
end SixBirdsBH.Replica.Gravitational.ThermalMark
