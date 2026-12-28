import SixBirdsBH.Replica.Gravitational.WeightedGrid

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩


variable (h : 0 < l) (ha : 0 < a) (u : SquareTest l) (v : SingleTest l)

def residual (B : Coupling D) (x : ListOf D) (i : Fin D) : ℝ :=
  weighted B (fun j => squareGrid h u x (i,j)) i - v (point h (x i))

def rowCost (R : Reference D) (w : Sample) :=
  ‖u‖ * ((‖Bp h ha R w‖ + limitPrice l) * ‖Bp h ha R w - Cquant h R‖) +
    limitPrice l ^ 2 * gridGap h u (level l a D w) +
    gridGap h (atStart v) (level l a D w)

theorem cost_small (bey : BeyTheorem24) (R : ∀ d, Reference d) :
    Small (law h ha) (fun d => rowCost h ha u v (R d)) :=
  ((((B_price bey h ha R).add (Price.const (limit_nn l))).times
    (coupling_small bey h ha R) |>.scale (norm_nonneg u)).add
    ((grid_gap_small bey h ha u).scale (sq_nonneg (limitPrice l)))).add
      (grid_gap_small bey h ha (atStart v))

theorem residual_bound (R : Reference D) (w : Sample) (i : Fin D) :
    |residual h u v (Bp h ha R w) (level l a D w) i -
      residual h u v (Cquant h R) (quant h D) i| ≤ rowCost h ha u v R w := by
  let B := Bp h ha R w
  let A := Cquant h R
  let x := level l a D w
  let y := quant h D
  let f (j : Fin D) := squareGrid h u x (i,j)
  let k (j : Fin D) := squareGrid h u y (i,j)
  have ht := weight_change B A f k i (M := ‖u‖) (fun j => u.norm_coe_le_norm _)
    (fun j => gap_slot h u x i j)
  change |(weighted B f i - v (point h (x i))) - (weighted A k i - v (point h (y i)))| ≤ _
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add (ht.trans (add_le_add ?_ ?_)) (gap_slot h (atStart v) x i i))
  · rw [mul_comm _ ‖u‖,mul_comm ‖B-A‖]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl _) (reference_le h R)) (norm_nonneg _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (reference_le h R) 2)
      (norm_nonneg _)

theorem residual_meas (R : Reference D) (i : Fin D) :
    Measurable (fun w => residual h u v (Bp h ha R w) (level l a D w) i) := by
  refine Measurable.sub (Finset.measurable_fun_sum _ fun j _ => ?_)
    (v.continuous.measurable.comp (continuous_projIcc.measurable.comp
      ((measurable_pi_apply i).comp (level_meas h a D))))
  have hb := (RecordKernel.entry j i).comp (RecordKernel.Bp_meas h ha R)
  exact (hb.norm.pow_const 2).mul ((measurable_pi_apply (i,j)).comp
    ((square_cont h u D).measurable.comp (level_meas h a D)))

def squaredAverage (f : Fin D → ℝ) : ℝ := (D : ℝ)⁻¹ * ∑ i, f i ^ 2

theorem avg_le (f k : Fin D → ℝ) (hf : ∀ i, |f i - k i| ≤ M) :
    squaredAverage f ≤ 2 * squaredAverage k + 2 * M^2 := by
  by_cases hd : D = 0
  · subst D; simp [squaredAverage]; positivity
  have hn : (D : ℝ) ≠ 0 := by exact_mod_cast hd
  have hb (i : Fin D) : f i ^ 2 ≤ 2 * k i ^ 2 + 2 * M^2 := by
    have hc := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
    rw [sq_abs] at hc
    nlinarith [sq_nonneg (f i - 2*k i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hb i))
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,squaredAverage]
  field_simp

#print axioms cost_small
#print axioms residual_bound
#print axioms residual_meas
#print axioms avg_le
end SixBirdsBH.Replica.Gravitational.SourceLimit
