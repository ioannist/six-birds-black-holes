import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryEnvelope

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def ratio (s t : ℝ) := (1-exp (-(4*π*t))) / (1-exp (-(2*π*(s+t))))
def coeff (κ μ : ℝ) := normalizer κ μ / μ^4
def poly3 (μ s t : ℝ) := (1/μ^2 + ((s+t)/μ)^2)*2*π*((s+t)/μ)
def diff (d : ℝ) := exp (-π*d) * G d

theorem factor (hk : 0 < κ) (hm : 0 < μ) (h : 0 < s+t) (β : ℝ) :
    μ^4 * rate κ β μ s t = (β/π^2 * poly3 μ s t / 6) * ratio s t *
      diff (s-t) * exp (heat κ μ s t) / (coeff κ μ)^2 := by
  have hn : 0 < normalizer κ μ := lt_of_lt_of_le (by positivity) (norm_lower hk hm)
  have he : 0 < 1-exp (-(2*π*(s+t))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have ht : 2*sinh (2*π*t)*exp (-π*(s+t)) =
      (1-exp (-(4*π*t)))*exp (-π*(s-t)) := by
    rw [sinh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_mul,sub_mul,one_mul,
      ←exp_add,←exp_add,←exp_add,show 2*π*t + -π*(s+t) = -π*(s-t) by ring,
      show -(2*π*t) + -π*(s+t) = -(4*π*t) + -π*(s-t) by ring]
  unfold rate vertex quartet poly3 ratio diff coeff
  rw [damp_G h]
  rw [show 2*β*μ*sinh (2*π*t)/π^2 *
       ((1+(s+t)^2)*2*π*(s+t)*exp (-π*(s+t))/(1-exp (-(2*π*(s+t))))*G (s-t)/6 *
       exp (heat κ μ s t)/normalizer κ μ^2) =
       β*μ/π^2 * ((1+(s+t)^2)*2*π*(s+t)*(2*sinh (2*π*t)*exp (-π*(s+t))) /
       (1-exp (-(2*π*(s+t))))*G (s-t)/6 * exp (heat κ μ s t)/normalizer κ μ^2) by ring, ht]
  field_simp

theorem ratio_bounds (hs : 0 < s) (ht : 0 ≤ t) (h : t ≤ s) :
    0 ≤ ratio s t ∧ ratio s t ≤ 1 := by
  have hp : 0 < 1-exp (-(2*π*(s+t))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  refine ⟨div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (by positivity)))) hp.le, (div_le_one hp).mpr ?_⟩
  apply sub_le_sub_left
  rw [Real.exp_le_exp];nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]

def diffCap := (1+2*π) * (3:ℕ).factorial * exp 1

theorem diff_bound (hd : 0 ≤ d) : diff d ≤ diffCap := by
  have hw := (div_le_iff₀ (by positivity : 0 < ((3:ℕ).factorial:ℝ))).mp
    (pow_div_factorial_le_exp (1+d) (by positivity) 3)
  have he : -π*d + (1+d) + -π*d ≤ 1 := by nlinarith [pi_gt_three]
  unfold diff
  apply (mul_le_mul_of_nonneg_left (G_upper hd) (exp_pos _).le).trans
  calc
    _ ≤ exp (-π*d) * ((1+2*π)*(exp (1+d)*(3:ℕ).factorial)*exp (-π*d)) := by gcongr
    _ = (1+2*π)*(3:ℕ).factorial * exp (-π*d + (1+d) + -π*d) := by
      simp only [exp_add];ring
    _ ≤ _ := by unfold diffCap;gcongr

theorem coeff_limit (κ : ℝ) : Tendsto (coeff κ) atTop (𝓝 (16/κ^2)) := by
  have hp : Tendsto (fun μ : ℝ => μ*(1+μ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (0:ℝ)).mono fun x hx =>
      show x ≤ x*(1+x) by nlinarith) tendsto_id
  have h₁ := (tendsto_const_nhds (x := π*κ)).div_atTop hp
  have h₂ := (tendsto_const_nhds (x := 4*κ)).div_atTop hp
  have ha := ((h₁.sqrt.const_mul 16).mul h₂.rexp).const_add 1
  have h := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).add_const 1).pow 2).const_mul (16/κ^2)
  have he := h.mul (ha.pow 2)
  simp only [sqrt_zero,mul_zero,zero_mul,add_zero,zero_add,one_pow,mul_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with μ hm
  unfold coeff normalizer
  field_simp

#print axioms ratio
#print axioms coeff
#print axioms poly3
#print axioms diff
#print axioms factor
#print axioms ratio_bounds
#print axioms diffCap
#print axioms diff_bound
#print axioms coeff_limit
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
