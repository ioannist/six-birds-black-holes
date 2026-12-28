import SixBirdsBH.Replica.Gravitational.HawkingCooling
import Mathlib.Analysis.ODE.Gronwall
import SixBirdsBH.Replica.Gravitational.TimedStoppedMaximum

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

open Real

theorem growth {K D u : ℝ} (hK : 0 < K) (hD : 0 ≤ D) :
    D / K * (exp (K*u) - 1) ≤ D*u * exp (K*u) := by
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K*u))) (exp_pos (K*u)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ hK]
  exact (mul_le_mul_of_nonneg_left (show exp (K*u)-1 ≤ K*u*exp (K*u) by linarith) hD).trans_eq
    (by ring)

/-- Continuous comparison on a single gap. The noise budget B stays fixed
when the inequality is composed across successive gaps. -/
theorem propagate {f f' : ℝ → ℝ} {a b K D B : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hK : 0 < K) (hD : 0 ≤ D)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hstart : |f a| + B ≤ (B + D*a)*exp (K*a))
    (hb : ∀ t ∈ Ico a b, |f' t| ≤ K*(|f t|+B)+D) :
    |f b| + B ≤ (B + D*b)*exp (K*b) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (K := K) (ε := K*B+D) hc hd le_rfl (fun t ht => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hb t ht).trans_eq (by ring)) b ⟨hab,le_rfl⟩
  rw [gronwallBound_of_K_ne_0 hK.ne', Real.norm_eq_abs,Real.norm_eq_abs] at h
  have he := mul_le_mul_of_nonneg_right hstart (exp_pos (K*(b-a))).le
  rw [mul_assoc, ← exp_add, show K*a+K*(b-a) = K*b by ring] at he
  have he' := mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (show K*(b-a) ≤ K*b by nlinarith)) (mul_nonneg hD (sub_nonneg.2 hab))
  have hd' := (growth (u := b-a) hK hD).trans he'
  have heq : (K*B+D)/K = B+D/K := by field_simp
  rw [heq] at h
  linarith

#print axioms growth
#print axioms propagate
end SixBirdsBH.Replica.Gravitational.TimedDrops
