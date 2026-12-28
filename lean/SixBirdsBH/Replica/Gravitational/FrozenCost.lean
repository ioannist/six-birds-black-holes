import SixBirdsBH.Replica.Gravitational.FrozenSlices

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : 0 < l} {R : ∀ d, Reference d} {n : ℕ → ℕ} {A : Actions l E}

def offResidual (h : 0 < l) (R : Reference D) (u : SquareTest l) (i : Fin D) : ℝ :=
  residual h u (averageK h u) (removed l R) (oldLevel l R.r) i

theorem deletion (h : 0 < l) (R : Reference D) (u : SquareTest l) (i : Fin D) :
    bareResidual h R u i - offResidual h R u i =
      ‖bare l R i i‖ ^ 2 * u (Sslot h R i,Sslot h R i) := by
  unfold bareResidual offResidual residual weighted
  rw [sub_sub_sub_cancel_right,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [removed,off,Sslot,squareGrid]
  · intro j _ hji
    simp [removed,off,diagonal_apply_ne _ hji,bare]
  · simp

theorem deletion_cost (h : 0 < l) (R : Reference D) (u : SquareTest l) :
    squaredAverage (offResidual h R u) ≤
      2 * squaredAverage (bareResidual h R u) +
        2 * (2*nativeB l * ‖u‖)^2 * diagonalMass (bare l R) := by
  have hb (i : Fin D) : ‖bare l R i i‖ ≤ 2*nativeB l :=
    (SoftClock.entry_le _ _ _).trans (matter_le l R.e R.W)
  have he (i : Fin D) :
      offResidual h R u i ^ 2 ≤ 2 * bareResidual h R u i ^ 2 +
        2 * (2*nativeB l * ‖u‖)^2 * ‖bare l R i i‖^2 := by
    have hc : |bareResidual h R u i - offResidual h R u i| ≤
        (2*nativeB l * ‖u‖) * ‖bare l R i i‖ := by
      rw [deletion h R u i,abs_mul,abs_of_nonneg (sq_nonneg _),sq,mul_assoc,mul_comm (2*nativeB l * ‖u‖)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb i) (u.norm_coe_le_norm _)
        (abs_nonneg _) ((norm_nonneg _).trans (hb i))) (norm_nonneg _)
    have ht := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs,mul_pow] at ht
    nlinarith only [ht,sq_nonneg (offResidual h R u i - 2*bareResidual h R u i)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => he i))
    (inv_nonneg.mpr (Nat.cast_nonneg D))).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,squaredAverage,diagonalMass]
  ring

theorem Native.off (H : Native h A) (hw : SourceWords h R n A.mass) (u : SquareTest l) :
    Tendsto (fun j => squaredAverage (offResidual h (R (n j)) u)) atTop (𝓝 0) := by
  have ht := ((H.square hw u).const_mul 2).add
    ((H.diagonal hw).const_mul (2 * (2*nativeB l * ‖u‖)^2))
  rw [mul_zero,mul_zero,add_zero] at ht
  exact squeeze_zero (fun _ => by unfold squaredAverage; positivity)
    (fun j => deletion_cost h (R (n j)) u) ht

#print axioms deletion
#print axioms deletion_cost
#print axioms Native.off
end SixBirdsBH.Replica.Gravitational.SourceLimit
