import SixBirdsBH.Replica.Gravitational.WallLatentReturn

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


def safeGrowth (P : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, |P m| ≤ exp (K*(m+1:ℝ))

theorem safeGrowth.dominate (h : safeGrowth P) (hQ : ∀ m, |Q m| ≤ |P m|) :
    safeGrowth Q := by
  obtain ⟨K,hK,he⟩ := h
  exact ⟨K,hK,fun m => (hQ m).trans (he m)⟩

theorem growth_const (a : ℝ) : safeGrowth (fun _ => a) := by
  refine ⟨|a|,abs_nonneg _,fun m => ?_⟩
  exact (le_mul_of_one_le_right (abs_nonneg _) (by simp : (1:ℝ) ≤ m+1)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

theorem growth_index : safeGrowth (fun m => (m+1:ℝ)) := by
  refine ⟨1,zero_le_one,fun m => ?_⟩
  rw [abs_of_pos (by positivity),one_mul]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

theorem growth_exp (a : ℝ) : safeGrowth (fun m => exp (a*(m+1:ℝ))) := by
  refine ⟨|a|,abs_nonneg _,fun m => ?_⟩
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem safeGrowth.mul (h : safeGrowth P) (k : safeGrowth Q) :
    safeGrowth (fun m => P m * Q m) := by
  obtain ⟨A,hA,hp⟩ := h
  obtain ⟨B,hB,hq⟩ := k
  refine ⟨A+B,add_nonneg hA hB,fun m => ?_⟩
  rw [abs_mul,add_mul,exp_add]
  exact mul_le_mul (hp _) (hq _) (abs_nonneg _) (exp_pos _).le

theorem safeGrowth.pair (h : safeGrowth P) (k : safeGrowth Q) :
    safeGrowth (fun m => |P m| + |Q m|) := by
  obtain ⟨A,hA,hp⟩ := h
  obtain ⟨B,hB,hq⟩ := k
  refine ((growth_const 2).mul (growth_exp (A+B))).dominate ?_
  intro m
  rw [abs_of_nonneg (by positivity : 0 ≤ |P m|+|Q m|),
    abs_of_pos (by positivity : 0 < 2 * exp ((A+B)*(m+1:ℝ))),two_mul]
  exact add_le_add ((hp m).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right hB) (by positivity)))) ((hq m).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))))

theorem safeGrowth.add (h : safeGrowth P) (k : safeGrowth Q) :
    safeGrowth (fun m => P m + Q m) :=
  (h.pair k).dominate fun m => (abs_add_le _ _).trans (le_abs_self _)

theorem safeGrowth.sub (h : safeGrowth P) (k : safeGrowth Q) :
    safeGrowth (fun m => P m - Q m) :=
  (h.pair k).dominate fun m => (abs_sub _ _).trans (le_abs_self _)

theorem safeGrowth.pow (h : safeGrowth P) (n : ℕ) :
    safeGrowth (fun m => P m ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact growth_const _
  | succ n ih => simp only [pow_succ];exact ih.mul h

#print axioms safeGrowth
#print axioms safeGrowth.dominate
#print axioms growth_const
#print axioms growth_index
#print axioms growth_exp
#print axioms safeGrowth.mul
#print axioms safeGrowth.pair
#print axioms safeGrowth.add
#print axioms safeGrowth.sub
#print axioms safeGrowth.pow
end SixBirdsBH.Replica.Gravitational.WallInverse
