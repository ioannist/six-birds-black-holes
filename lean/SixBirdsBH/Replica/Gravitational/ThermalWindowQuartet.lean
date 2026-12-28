import SixBirdsBH.Access.ThermalCoolingHeralded

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

/-- The mass-two Gamma quartet has a removable point at zero. -/
def G (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1 + x^2) * π * x / sinh (π*x)
def quartet (s t : ℝ) := G (s+t) * G (s-t) / 6

theorem evenG (x : ℝ) : G (-x) = G x := by
  by_cases hx : x = 0
  · simp [hx]
  simp [G,hx,mul_neg,sinh_neg]

theorem exchange (s t : ℝ) : quartet s t = quartet t s := by
  rw [quartet,quartet,add_comm s t,← neg_sub t s,evenG]

theorem sinh_big (h : 1 ≤ x) : exp x / 4 ≤ sinh x := by
  have he : 2 ≤ exp x := by linarith [add_one_le_exp x]
  have hn : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [sinh_eq]
  linarith

theorem sinh_small (hx : 0 ≤ x) : sinh x ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(2*x))) (exp_pos x).le
  rw [← exp_add,show -(2*x)+x = -x by ring] at h
  rw [sinh_eq]
  linarith

theorem diff_lower (hx : 0 ≤ x) : exp (-(π*x)) ≤ G x := by
  rw [G]
  split
  · subst x
    simp
  rename_i h
  have hp := mul_pos pi_pos (hx.lt_of_ne (Ne.symm h))
  rw [le_div_iff₀ (sinh_pos_iff.mpr hp)]
  calc
    _ ≤ exp (-(π*x)) * (π*x * exp (π*x)) :=
      mul_le_mul_of_nonneg_left (sinh_small hp.le) (exp_pos _).le
    _ = π*x := by rw [mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg x) hp.le]

theorem sum_lower (hx : 0 < x) : 2*π*x^3*exp (-(π*x)) ≤ G x := by
  have hp := mul_pos pi_pos hx
  rw [G,if_neg hx.ne',le_div_iff₀ (sinh_pos_iff.mpr hp)]
  calc
    _ ≤ 2*π*x^3*exp (-(π*x)) * (exp (π*x)/2) :=
      mul_le_mul_of_nonneg_left (by rw [sinh_eq]; linarith [exp_pos (-(π*x))]) (by positivity)
    _ = π*x^3 := by rw [exp_neg];field_simp
    _ ≤ _ := by linarith

#print axioms G
#print axioms quartet
#print axioms evenG
#print axioms exchange
#print axioms sinh_big
#print axioms sinh_small
#print axioms diff_lower
#print axioms sum_lower
end SixBirdsBH.Replica.Gravitational.ThermalWindow
