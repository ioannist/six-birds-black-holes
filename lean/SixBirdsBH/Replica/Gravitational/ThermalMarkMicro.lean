import SixBirdsBH.Replica.Gravitational.ThermalMarkGrid
import SixBirdsBH.Replica.Gravitational.ThermalMarkClock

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

theorem vol_upper (hm : 100 ≤ μ) : vol μ ≤ exp (π^2*μ) := by
  have hp := Real.pi_gt_three
  have hm' : 0 < μ := by linarith
  have hs : 10 ≤ √μ := Real.le_sqrt_of_sq_le (by linarith)
  let t := 2*π*(2*√μ)
  have he : 2*t ≤ π^2*μ := by
    have hh : 8 ≤ π*√μ := by nlinarith
    have hi := mul_le_mul_of_nonneg_right hh (show 0 ≤ π*√μ by positivity)
    dsimp [t]
    nlinarith [congrArg (fun z => π^2*z) (sq_sqrt hm'.le)]
  have hw : 2 ≤ 8*π^4 := by nlinarith [one_le_pow₀ (show 1 ≤ π by linarith) (n:=4)]
  have hk := (V_bounds (show 0 ≤ 2*√μ by positivity)).2
  calc
    vol μ ≤ exp t * exp t := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 8*π^4 by positivity)
      apply hk.trans
      change 2*t*exp t ≤ _
      nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos t).le,
        mul_le_mul_of_nonneg_left hw (sq_nonneg (exp t)),exp_pos t]
    _ ≤ _ := by rw [← exp_add];exact exp_le_exp.mpr (by linarith)

theorem rho_big (hm : 100 ≤ μ) (hx : 3*π*μ ≤ x) : exp (6*π^2*μ) ≤ ρ x := by
  have hp := Real.pi_gt_three
  have hw := Real.pi_lt_four
  have hs : 4*π^2 ≤ x := by nlinarith
  have hh : 1 ≤ 2*π*x := by nlinarith
  have hx' : 0 ≤ x := by nlinarith
  apply (exp_le_exp.mpr (show 6*π^2*μ ≤ 2*π*x by
    nlinarith [mul_le_mul_of_nonneg_left hx pi_pos.le])).trans
  rw [ρ,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (sinh_big hh) hx',
    mul_le_mul_of_nonneg_right hs (exp_pos (2*π*x)).le]

theorem width (hm : 100 ≤ μ) (hs : 3*π*μ ≤ s) (h : s ≤ x)
    (hv : V x - V s ≤ 2*vol μ) : x - s ≤ rate μ := by
  have hp := Real.pi_gt_three
  rcases h.eq_or_lt with he|he
  · rw [← he,sub_self]; exact (exp_pos _).le
  obtain ⟨z,hz,hρ⟩ := exists_hasDerivAt_eq_slope V ρ he V_cont.continuousOn (fun z _ => derivative z)
  have hi := mul_le_mul_of_nonneg_right (rho_big hm (hs.trans hz.1.le)) (sub_nonneg.mpr he.le)
  rw [hρ,div_mul_cancel₀ _ (sub_pos.mpr he).ne'] at hi
  apply le_of_mul_le_mul_left _ (exp_pos (6*π^2*μ))
  apply (hi.trans hv).trans
  have hk : 2 ≤ exp (4*π^2*μ) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ π^2 by nlinarith) (show 0 ≤ μ by linarith)]
  apply (mul_le_mul hk (vol_upper hm) (vol_pos (by linarith)).le (exp_pos _).le).trans
  rw [rate,← exp_add,← exp_add]; apply le_of_eq;congr 1;ring

theorem top_close (hm : 100 ≤ μ) (hs : 3*π*μ ≤ s) :
    point μ (slot μ s+1) - s ≤ rate μ := by
  have hp := Real.pi_gt_three
  have hh : 0 < μ := by linarith
  have hw : 0 ≤ s := by nlinarith
  obtain ⟨hl,hu⟩ := bracket_slot hh hw
  refine width hm hs hu.le ?_
  have hi := V_inc.monotoneOn (point_nonneg _ _) hw hl
  rw [point_value hh] at hi
  rw [point_value hh,Nat.cast_succ]; linarith [vol_pos hh]

#print axioms vol_upper
#print axioms rho_big
#print axioms width
#print axioms top_close
end SixBirdsBH.Replica.Gravitational.ThermalMark
