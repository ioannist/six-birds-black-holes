import SixBirdsBH.Replica.Gravitational.WallLatentTrace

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


def traceGap (X : Fin D → ℝ) (m : ℕ) :=
  (D:ℝ) * delta hl X (bohrWardTraceMode lam m)

theorem gap_cont (D : ℕ) : Continuous (fun X : Fin D → ℝ => traceGap hl X m) :=
  continuous_const.mul (error_cont hl D (trace_smooth m lam).continuous)

theorem gap_center (hD : 2 ≤ D) (X : Fin D → ℝ) :
    modes lam X m = traceGap hl X m - ∫ Y, traceGap hl Y m ∂law lam D := by
  haveI := probability hl hD
  have hd : (D:ℝ) ≠ 0 := by
    have : 0 < D := by omega
    positivity
  let T (Y : Fin D → ℝ) := ∑ i, bohrWardTraceMode lam m (Y i)
  let c := (D:ℝ)*(∫ x, bohrWardTraceMode lam m x ∂(qLaw hl : Measure ℝ))
  have he (Y : Fin D → ℝ) : traceGap hl Y m = T Y - c := by
    unfold traceGap delta sample T c
    rw [mul_sub,←mul_assoc,mul_inv_cancel₀ hd,one_mul]
  have ht : Continuous T := continuous_finset_sum _ fun i _ =>
    (trace_smooth m lam).continuous.comp (continuous_apply i)
  simp_rw [he]
  rw [integral_sub (wall_int hl hD ht) (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_sub_sub_cancel_right]
  rfl

theorem gap_square (hD : 2 ≤ D) :
    (∫ X : Fin D → ℝ, traceGap hl X m ^ 2 ∂law lam D) ≤
      ((D:ℝ)*bohrWardModeClipPrice lam m)^2*secondCost hl D := by
  rw [secondCost,←integral_const_mul]
  refine integral_mono_ae (wall_int hl hD ((gap_cont hl m D).pow 2))
    ((wall_int hl hD ((cost_cont hl D).pow 2)).const_mul _) ?_
  refine (inside lam D).mono fun X hx => ?_
  dsimp only
  rw [←mul_pow]
  apply sq_le_sq.mpr
  rw [traceGap,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (transport hl (by omega) (band_inside hl).le hx
    (trace_smooth m lam).continuous (clip_price_pos hl m).le (clip_lip m))
    (Nat.cast_nonneg _)).trans (le_abs_self _)

#print axioms traceGap
#print axioms gap_cont
#print axioms gap_center
#print axioms gap_square
end SixBirdsBH.Replica.Gravitational.WallInverse
