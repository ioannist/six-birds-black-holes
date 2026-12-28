import SixBirdsBH.Replica.Gravitational.WallArcExpected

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

theorem price_balance (hD : 2 ≤ D) (h : Field (-wall lam) (wall lam) v)
    (hv : ContDiff ℝ 2 v) :
    error hl D v - bias hl D (xi hl (potential lam) v) = base hl (potential lam) v := by
  haveI := probability hl hD
  have he := centered_mean hl (D := D) (by omega) h
    ((regular hl).of_le (by norm_num))
  have hi := wall_int hl hD (second_cont hl D h.regular)
  have hj := wall_int hl hD (error_cont hl D
    (xi_smooth hl ((regular hl).of_le (by norm_num)) hv).continuous)
  have hk : Integrable (fun X => second hl X (chord v) -
      delta hl X (xi hl (potential lam) v)) (law lam D) := hi.sub hj
  rw [integral_sub hk (integrable_const _),integral_sub hi hj,integral_const,
    probReal_univ,one_smul] at he
  exact sub_eq_zero.mp he

include bey in
theorem zero_base (h : Field (-wall lam) (wall lam) v) (hv : ContDiff ℝ 3 v) :
    base hl (potential lam) v = 0 := by
  have hc := xi_smooth hl ((regular hl).of_le (by norm_num)) (hv.of_le (by norm_num))
  obtain ⟨K,hK,hp⟩ := lip_of_smooth (wall lam) hc
  obtain ⟨C,hC,hh⟩ := chord_price hv (wall lam)
  have ht := ((cost_small hl bey).const_mul C).add ((first_small hl bey).const_mul K)
  rw [mul_zero,mul_zero,add_zero] at ht
  have he : Tendsto (fun _ : ℕ => base hl (potential lam) v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
    rw [Real.norm_eq_abs,←price_balance hl hd h (hv.of_le (by norm_num))]
    exact (abs_sub _ _).trans (add_le_add (error_le hl hd h.regular hC hh)
      (bias_le hl hd hc.continuous hK hp))
  exact tendsto_nhds_unique tendsto_const_nhds he

include bey in
theorem scaled_score (h : Field (-wall lam) (wall lam) v) (hv : ContDiff ℝ 3 v) :
    Tendsto (fun d : ℕ => (d:ℝ) * bias hl d (xi hl (potential lam) v)) atTop (𝓝 0) := by
  obtain ⟨K,hk,hp⟩ := chord_price hv (wall lam)
  have ht := (cost_decay hl bey).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  have he := price_balance hl hd h (hv.of_le (by norm_num))
  rw [zero_base hl bey h hv] at he
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),←sub_eq_zero.mp he,
    mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (error_le hl hd h.regular hk hp) (Nat.cast_nonneg d)

#print axioms price_balance
#print axioms zero_base
#print axioms scaled_score
end SixBirdsBH.Replica.Gravitational.WallInverse
