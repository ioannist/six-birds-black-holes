import SixBirdsBH.Replica.Gravitational.RecordKernelFullBand

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

/- Keep the zero term separate in the expansion from BohrMehlerSchur. -/
theorem exp_defect {D : ℕ} (L : Fin D → Fin D → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ C : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur L C‖ ≤ B * ‖C‖)
    (C : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrWindingSchur (fun i j => Real.exp (L i j)) C - C‖ ≤ (Real.exp B - 1) * ‖C‖ := by
  let iter (n : ℕ) : Matrix (Fin D) (Fin D) ℂ := (bohrWindingSchur L)^[n] C
  have hiter_entry (n : ℕ) (i j : Fin D) :
      iter n i j = Complex.ofReal (L i j ^ n) * C i j := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have hsucc : iter (n + 1) = bohrWindingSchur L (iter n) := Function.iterate_succ_apply' _ n C
      rw [hsucc, bohrWindingSchur, ih, pow_succ', Complex.ofReal_mul, mul_assoc]
  have hiter_norm (n : ℕ) : ‖iter n‖ ≤ B ^ n * ‖C‖ := by
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have hsucc : iter (n + 1) = bohrWindingSchur L (iter n) := Function.iterate_succ_apply' _ n C
      rw [hsucc]
      exact (hL (iter n)).trans ((mul_le_mul_of_nonneg_left ih hB).trans_eq (by rw [pow_succ', mul_assoc]))
  let term (n : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
    Complex.ofReal ((n.factorial : ℝ)⁻¹) • iter n
  have hterm_norm (n : ℕ) : ‖term n‖ ≤ (B ^ n / (n.factorial : ℝ)) * ‖C‖ := by
    dsimp [term]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hiter_norm n) (by positivity)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have hexp_sum : HasSum (fun n : ℕ => (B ^ n / (n.factorial : ℝ)) * ‖C‖) (Real.exp B * ‖C‖) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) B
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_right ‖C‖
  have htsum_norm : Summable (fun n => ‖term n‖) :=
    hexp_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_norm
  have htsum : Summable term := htsum_norm.of_norm
  have hEq : bohrWindingSchur (fun i j => Real.exp (L i j)) C = ∑' n, term n := by
    ext i j
    let E : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hE (M : Matrix (Fin D) (Fin D) ℂ) : E M = M i j := rfl
    have hmap : (∑' n, term n) i j = ∑' n, term n i j := by
      simpa only [hE] using E.map_tsum htsum
    rw [hmap, bohrWindingSchur]
    have hreal : HasSum (fun n : ℕ => (L i j) ^ n / (n.factorial : ℝ)) (Real.exp (L i j)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (L i j)
    have hcomp : HasSum (fun n : ℕ => Complex.ofReal ((L i j) ^ n / (n.factorial : ℝ)) * C i j)
        (Complex.ofReal (Real.exp (L i j)) * C i j) :=
      (Complex.ofRealCLM.hasSum hreal).mul_right (C i j)
    rw [← hcomp.tsum_eq]
    apply tsum_congr
    intro n
    dsimp [term]
    rw [hiter_entry, ← mul_assoc, ← Complex.ofReal_mul,
      div_eq_mul_inv, mul_comm ((L i j) ^ n)]

  have hz : term 0 = C := by simp [term,iter]
  rw [hEq,htsum.tsum_eq_zero_add,hz,add_sub_cancel_left]
  have hs := (summable_nat_add_iff 1).2 htsum_norm
  have ht := (summable_nat_add_iff 1).2 hexp_sum.summable
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (fun n => hterm_norm (n+1)) ht).trans_eq ?_)
  have hu := hexp_sum.tsum_eq
  rw [hexp_sum.summable.tsum_eq_zero_add] at hu
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at hu
  linarith

#print axioms exp_defect
end SixBirdsBH.Replica.Gravitational.SourceLimit
