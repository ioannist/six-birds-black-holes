import SixBirdsBH.Replica.Gravitational.WallDriftEnvelope

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}


def headLog (D : ℕ) := log ((D:ℝ) + exp (exp 1))
def slowHead (D : ℕ) := ⌊headLog D / √(log (headLog D))⌋₊

theorem headLog_grows : Tendsto headLog atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (exp (exp 1))
    tendsto_natCast_atTop_atTop)

theorem headLog_small : ∀ᶠ D in atTop, headLog D ≤ 2*log (D:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp (exp 1))),eventually_ge_atTop (2:ℕ)] with d h h₂
  have hd : (2:ℝ) ≤ d := by exact_mod_cast h₂
  refine (log_le_log (by positivity) (show (d:ℝ)+exp (exp 1) ≤ (d:ℝ)^2 by nlinarith)).trans_eq ?_
  rw [log_pow]
  norm_num

theorem head_scale (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ D in atTop, exp (K*(slowHead D:ℝ)) ≤ (D:ℝ)^(1/4:ℝ) := by
  have ht := tendsto_log_atTop.comp headLog_grows
  filter_upwards [ht.eventually (eventually_ge_atTop ((8*K)^2)),headLog_small,
    headLog_grows.eventually (eventually_ge_atTop 2),eventually_ge_atTop (2:ℕ)] with d h h₁ h₂ h₃
  have h₄ : (0:ℝ) < d := by
    have : 0 < d := by omega
    positivity
  have h₅ : 0 < headLog d := by linarith
  have hc : 0 < √(log (headLog d)) := Real.sqrt_pos.mpr (log_pos (by linarith))
  have hs : 8*K ≤ √(log (headLog d)) := Real.le_sqrt_of_sq_le h
  have ha : (slowHead d:ℝ)*√(log (headLog d)) ≤ headLog d :=
    (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
  rw [rpow_def_of_pos h₄,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (slowHead d))]

theorem sum_exp_price (J : ℕ) {P : ℕ → ℝ} (hK : 0 ≤ K)
    (h : ∀ m : ℕ, |P m| ≤ exp (K*(m+1:ℝ))) :
    |∑ m ∈ Finset.range J, P m| ≤ exp ((K+1)*J) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => exp (K*(J:ℝ))) ?_).trans ?_)
  · intro i hi
    have hu : (i+1:ℝ) ≤ J := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    exact (h i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hK))
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,add_mul,one_mul,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp _)) (exp_pos _).le

#print axioms headLog
#print axioms slowHead
#print axioms headLog_grows
#print axioms headLog_small
#print axioms head_scale
#print axioms sum_exp_price
end SixBirdsBH.Replica.Gravitational.WallInverse
