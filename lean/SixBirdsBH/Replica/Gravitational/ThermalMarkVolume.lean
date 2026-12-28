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
variable {i j : ℕ}

def V (s : ℝ) := ((2*π*s)*cosh (2*π*s) - sinh (2*π*s))/(4*π^4)

theorem derivative (s : ℝ) : HasDerivAt V (ρ s) s := by
  let f (z : ℝ) := 2*π*z
  have hd : HasDerivAt f (2*π) s := by simpa [f] using (hasDerivAt_id' s).const_mul (2*π)
  convert ((hd.mul hd.cosh).sub hd.sinh).div_const (4*π^4) using 1
  unfold ρ f
  field_simp
  ring

theorem V_cont : Continuous V := continuous_iff_continuousAt.mpr fun s => (derivative s).continuousAt

theorem V_zero : V 0 = 0 := by simp [V]
theorem V_inc : StrictMonoOn V (Set.Ici 0) := by
  intro x hx y _ hxy
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope V ρ hxy V_cont.continuousOn
    (fun z _ => derivative z)
  have hh := rho_pos (lt_of_le_of_lt hx hz.1)
  have hp := mul_pos hh (sub_pos.mpr hxy)
  rw [he,div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'] at hp
  exact sub_pos.mp hp

theorem V_nonneg (hx : 0 ≤ x) : 0 ≤ V x := by
  simpa only [V_zero] using V_inc.monotoneOn (Set.self_mem_Ici) hx hx

theorem V_pos (hx : 0 < x) : 0 < V x := by
  simpa only [V_zero] using V_inc (Set.self_mem_Ici) hx.le hx

theorem V_bounds (hx : 0 ≤ x) :
    (2*π*x-1)*exp (2*π*x) ≤ V x * (8*π^4) ∧
    V x * (8*π^4) ≤ 2*(2*π*x)*exp (2*π*x) := by
  have hi : 0 ≤ 2*π*x := by positivity
  have ht := exp_le_exp.mpr (show -(2*π*x) ≤ 2*π*x by linarith)
  have he : V x * (8*π^4) = (2*π*x-1)*exp (2*π*x) + (2*π*x+1)*exp (-(2*π*x)) := by
    rw [V,cosh_eq,sinh_eq]; field_simp;ring
  rw [he]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*π*x+1 by positivity)]

theorem V_next (hx : 0 ≤ x) : 4*V x ≤ V (x+1) := by
  have hp := Real.pi_gt_three
  have he : 8 ≤ exp (2*π) := by
    have := Real.pow_div_factorial_le_exp (2*π) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 8*π^4 by positivity)
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (V_bounds hx).2 (by norm_num : (0:ℝ) ≤ 4)).trans
  apply le_trans _ (V_bounds (show 0 ≤ x+1 by linarith)).1
  rw [mul_add,mul_one,exp_add]
  have hw := mul_le_mul (show 2*π*x ≤ 2*π*x+2*π-1 by linarith) he
    (by norm_num) (by nlinarith [mul_nonneg pi_pos.le hx])
  nlinarith [mul_le_mul_of_nonneg_left hw (exp_pos (2*π*x)).le]

#print axioms V
#print axioms derivative
#print axioms V_cont
#print axioms V_zero
#print axioms V_inc
#print axioms V_nonneg
#print axioms V_pos
#print axioms V_bounds
#print axioms V_next
end SixBirdsBH.Replica.Gravitational.ThermalMark
