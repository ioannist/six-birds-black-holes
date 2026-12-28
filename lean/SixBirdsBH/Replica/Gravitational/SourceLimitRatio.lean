import SixBirdsBH.Replica.Gravitational.SourceLimitModes
import SixBirdsBH.Replica.Gravitational.SourceLimitMultiplier

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

/-- Estimate of the Schur multiplier close to the identity. -/
theorem error_from_ratio {lam : ℝ} (h : 0 < lam)
    {z s : ListOf D} (hz : UnitBand lam z) (hs : UnitBand lam s) (C : Coupling D) :
    ‖bohrMehlerBaseMatrix lam z s C - C‖ ≤
      (Real.exp (∑' k, costOf lam z s k) - 1) * ‖C‖ := by
  let a := bohrRawRadius lam
  let L (i j : Fin D) : ℝ :=
    (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam (z i) (z j) / bohrMehlerKernel lam (s i) (s j))
  have hL_bound (M : Matrix (Fin D) (Fin D) ℂ) :
      ‖bohrWindingSchur L M‖ ≤ (∑' k, costOf lam z s k) * ‖M‖ := by
    let term (k : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
      Complex.ofReal (bohrMehlerLogCoeff lam k) •
        (bohrChebyshevDiag a z (k + 1) * M * bohrChebyshevDiag a z (k + 1) -
         bohrChebyshevDiag a s (k + 1) * M * bohrChebyshevDiag a s (k + 1))
    have hterm_norm (k : ℕ) : ‖term k‖ ≤ costOf lam z s k * ‖M‖ := by
      dsimp [term]
      rw [norm_smul, Real.norm_of_nonneg (coeff_nn h k)]
      refine (mul_le_mul_of_nonneg_left (both_sides (diag_le hz _) (diag_le hs _) M)
        (coeff_nn h k)).trans_eq ?_
      unfold costOf changeAt
      ring
    have hmaj : Summable (fun k => costOf lam z s k * ‖M‖) :=
      (sum_cost h hz hs).mul_right _
    have htnorm : Summable (fun k => ‖term k‖) :=
      hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm
    have htsum : Summable term := htnorm.of_norm
    have hEq : bohrWindingSchur L M = ∑' k, term k := by
      ext i j
      let E : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap ⟨⟨fun N => N i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      have hE (N : Matrix (Fin D) (Fin D) ℂ) : E N = N i j := rfl
      have hmap : (∑' k, term k) i j = ∑' k, term k i j := by
        simpa only [hE] using E.map_tsum htsum
      rw [hmap, bohrWindingSchur]
      have hser := bohr_mehler_log_ratio_series h (hz i) (hz j) (hs i) (hs j)
      have hcomp := (Complex.ofRealCLM.hasSum hser).mul_right (M i j)
      dsimp only [Complex.ofRealCLM_apply] at hcomp
      change Complex.ofReal (L i j) * M i j = ∑' k, term k i j
      rw [← hcomp.tsum_eq]
      apply tsum_congr
      intro k
      dsimp [term]
      simp only [bohrChebyshevDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Complex.ofReal_mul, Complex.ofReal_sub, Nat.cast_add, Nat.cast_one]
      ring
    rw [hEq]
    have hbound := (norm_tsum_le_tsum_norm htnorm).trans (htnorm.tsum_le_tsum hterm_norm hmaj)
    exact hbound.trans_eq (tsum_mul_right)
  have hbase_eq : bohrMehlerBaseMatrix lam z s C =
      bohrWindingSchur (fun i j => Real.exp (L i j)) C := by
    ext i j
    simp only [bohrMehlerBaseMatrix, bohrWindingSchur, bohrMehlerRatio]
    congr 2
    have hpos : 0 < bohrMehlerKernel lam (z i) (z j) / bohrMehlerKernel lam (s i) (s j) :=
      div_pos (bohr_mehler_kernel_pos h (hz i) (hz j)) (bohr_mehler_kernel_pos h (hs i) (hs j))
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  rw [hbase_eq]
  exact exp_defect L (tsum_nonneg (cost_nn h z s)) hL_bound C

theorem base_compose (h : 0 < l) {z s y : ListOf D}
    (hz : UnitBand l z) (hs : UnitBand l s) (hy : UnitBand l y) (B : Coupling D) :
    bohrMehlerBaseMatrix l z y B =
      bohrMehlerBaseMatrix l z s (bohrMehlerBaseMatrix l s y B) := by
  ext i j
  have hp := bohr_mehler_kernel_pos h (hz i) (hz j)
  have he := bohr_mehler_kernel_pos h (hs i) (hs j)
  simp only [bohrMehlerBaseMatrix,bohrWindingSchur,bohrMehlerRatio]
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.sqrt_mul (div_pos hp he).le,
    div_mul_div_cancel₀ he.ne']

#print axioms error_from_ratio
#print axioms base_compose
end SixBirdsBH.Replica.Gravitational.SourceLimit
