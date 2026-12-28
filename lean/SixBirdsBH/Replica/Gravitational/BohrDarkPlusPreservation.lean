import SixBirdsBH.Replica.Gravitational.BohrPlusSource
import SixBirdsBH.Replica.Gravitational.BohrClippingComparison
import SixBirdsBH.Replica.Gravitational.BohrPlusAbsorption
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Preservation of specified kinetic data, trace-word centered covariances,
and fixed-horizon emission/population laws under the DARK and PLUS source
perturbations (`prop:cooling` (vi), `app_o.tex:1382-1388`, `app_g.tex:362-378`).

Working directly on the literal `darkBohrEnergy`, `darkBohrCoupling`,
`plusBohrEnergy`, `plusBohrCoupling`, `bohrSimpleTransitionRate`,
`bohrTickPopulation`, and `bohrFirstVisitWeight` constructions:
1. Operator-norm contraction for DARK (`‖darkBohrCoupling B‖ ≤ ‖B‖`) and
   exact `O(D⁻³)` operator-norm perturbation bounds for PLUS
   (`‖ΔH_plus‖ ≤ (1/(2Φ)) D⁻³`, `‖ΔB_plus‖ ≤ D⁻³`).
2. Trace-word perturbation estimates:
   - DARK decomposes into a bounded deterministic reference bias (`≤ 4 m M^m`)
     plus a dimension-free random residual (`≤ 4 m² M^(m-1) δ_op`, no `D` factor),
     and exact-mean centering cancels the bias identically so centered
     covariances agree whenever `δ_op → 0` in `L²`.
   - PLUS has unnormalized trace-word difference `≤ D m M^(m-1) δ_op = O(D⁻²)`,
     preserving both means and centered covariances directly against DARK.
3. DARK kinetic data and finite-horizon population laws:
   - Exact manuscript row-averaged squared generator change
     `(1/D) ∑_{i≥2} |(L_dark f - L f)(i)|² ≤ 4 ‖f‖_∞² C_D² (2/D)` and matching
     `P`-row bound `≤ 4 ‖f‖_∞² C_D² (2/D)`.
   - Exact entrywise domination `P_dark(i, j) ≥ P_orig(i, j)` outside `P = {0,1}`,
     giving the fixed-horizon `L¹` population difference bound
     `‖p P_dark^N - p P_orig^N‖₁ ≤ 2 · bohrFirstVisitWeight ... {0,1} N ≤ 4 P (1 + C T e^{TC})`.
   - Bad-sector enlargement `bad ∪ {0,1}` adds at most `2` states to
     `bohr_quantum_first_visit_bound` with the same rate ceiling `C = g² ‖O‖²`.
4. PLUS kinetic data and Duhamel semigroup / discrete-tick stability:
   - Disjoint support of `O_dark` and `ΔO_plus` plus `(1/Ω)`-Lipschitzness of
     `emissionBath Ω` yield uniform row-sum and column-sum rate differences
     `≤ g² ‖O_dark‖² (1/(2ΦΩ)) D⁻³ + g² α_q² D⁻⁶ = O(D⁻³)`.
   - Exact stochasticity of continuous Markov semigroups `exp(t • L)` and
     Duhamel's bound `∑_j |(exp(t • L_plus) - exp(t • L_dark)) i j| ≤ t · 2 · rate_err`,
     plus discrete-tick horizon stability `∑_j |(P_plus^N - P_dark^N) i j| ≤ N · (2δ + (δ²/2) C_plus) · rate_err`. -/

set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory Set NormedSpace
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

section NormBounds

/-- Orthogonal coordinate projector onto the rank-2 DARK subspace `{0, 1}`. -/
def darkProj (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal (fun i => if i.val < 2 then 1 else 0)

/-- Complementary coordinate projector `I - P` onto `{i | 2 ≤ i.val}`. -/
def darkCompProj (D : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  diagonal (fun i => if i.val < 2 then 0 else 1)

private theorem darkProj_add_darkCompProj (D : ℕ) :
    darkProj D + darkCompProj D = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < 2 <;> simp [darkProj, darkCompProj, hi]
  · simp [darkProj, darkCompProj, hij]

theorem darkBohrCoupling_eq_mul {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    darkBohrCoupling B = darkCompProj D * B * darkCompProj D := by
  ext j i
  simp only [darkBohrCoupling, darkCompProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hj : j.val < 2 <;> by_cases hi : i.val < 2 <;> simp [hj, hi]

theorem darkBohrEnergy_diag_eq_mul {D : ℕ} (E : Fin D → ℝ) :
    diagonal (fun i => (darkBohrEnergy E i : ℂ)) =
      darkCompProj D * diagonal (fun i => (E i : ℂ)) * darkCompProj D := by
  ext j i
  by_cases hij : j = i
  · subst hij
    by_cases hj : j.val < 2 <;> simp [darkBohrEnergy, darkCompProj, hj]
  · simp [darkCompProj, Matrix.mul_diagonal, hij]

private theorem diagonal_l2_opNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    ‖Matrix.diagonal d‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  change ‖Matrix.toLpLin 2 2 (Matrix.diagonal d) x‖ ≤ M * ‖x‖
  rw [Matrix.toLpLin_apply]
  have hsq : ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ x.ofLp)‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
  have hnonneg : 0 ≤ M * ‖x‖ := mul_nonneg hM (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (Matrix.diagonal d *ᵥ x.ofLp)), hnonneg]

private theorem darkCompProj_norm_le_one (D : ℕ) : ‖darkCompProj D‖ ≤ 1 := by
  apply diagonal_l2_opNorm_le _ zero_le_one
  intro i; by_cases hi : i.val < 2 <;> simp [hi]

private theorem darkProj_norm_le_one (D : ℕ) : ‖darkProj D‖ ≤ 1 := by
  apply diagonal_l2_opNorm_le _ zero_le_one
  intro i; by_cases hi : i.val < 2 <;> simp [hi]

/-- Compressing any coupling matrix onto `I - P` contracts `L²` operator norm. -/
theorem darkBohrCoupling_norm_le {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    ‖darkBohrCoupling B‖ ≤ ‖B‖ := by
  rw [darkBohrCoupling_eq_mul]
  have hQ := darkCompProj_norm_le_one D
  calc ‖darkCompProj D * B * darkCompProj D‖
      ≤ ‖darkCompProj D * B‖ * ‖darkCompProj D‖ := norm_mul_le _ _
    _ ≤ (‖darkCompProj D‖ * ‖B‖) * ‖darkCompProj D‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖B‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)) hQ (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg _))
    _ = ‖B‖ := by ring

/-- Exact `O(D⁻³)` operator-norm bound for the PLUS energy splitting. -/
theorem plusBohrEnergy_diag_diff_norm_le {D : ℕ} (hD : 0 < D) (E : Fin D → ℝ)
    {Φ ξ : ℝ} (hΦ : 0 < Φ) (hξ : ξ ∈ Set.Icc 1 2) :
    ‖diagonal (fun i => (plusBohrEnergy E Φ ξ i : ℂ)) -
        diagonal (fun i => (darkBohrEnergy E i : ℂ))‖ ≤
      (1 / (2 * Φ)) * plusBohrEpsilon D := by
  have hdiag_sub : diagonal (fun i => (plusBohrEnergy E Φ ξ i : ℂ)) -
      diagonal (fun i => (darkBohrEnergy E i : ℂ)) =
      diagonal (fun i => (plusBohrEnergy E Φ ξ i : ℂ) - (darkBohrEnergy E i : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_sub]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hbound_nn : 0 ≤ (1 / (2 * Φ)) * plusBohrEpsilon D := by
    unfold plusBohrEpsilon; positivity
  apply diagonal_l2_opNorm_le _ hbound_nn
  intro i
  have hsub : (plusBohrEnergy E Φ ξ i : ℂ) - (darkBohrEnergy E i : ℂ) =
      (((1 / (4 * Φ)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / D) : ℝ) : ℂ) := by
    simp [plusBohrEnergy]
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 ≤ (1 / (4 * Φ)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / D) := by
    have hξ0 : 0 ≤ ξ := zero_le_one.trans hξ.1
    unfold plusBohrEpsilon; positivity
  rw [abs_of_nonneg hpos]
  have hi_le : (i.val : ℝ) / D ≤ 1 := (div_le_one hD').mpr (by exact_mod_cast i.isLt.le)
  have heps : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  calc (1 / (4 * Φ)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / D)
      ≤ (1 / (4 * Φ)) * plusBohrEpsilon D * 2 * 1 := by
        have h1 : (1 / (4 * Φ)) * plusBohrEpsilon D * ξ ≤ (1 / (4 * Φ)) * plusBohrEpsilon D * 2 :=
          mul_le_mul_of_nonneg_left hξ.2 (by positivity)
        have h2 : (1 / (4 * Φ)) * plusBohrEpsilon D * ξ * ((i.val : ℝ) / D) ≤
            (1 / (4 * Φ)) * plusBohrEpsilon D * ξ * 1 :=
          mul_le_mul_of_nonneg_left hi_le (by have := zero_le_one.trans hξ.1; positivity)
        linarith
    _ = (1 / (2 * Φ)) * plusBohrEpsilon D := by ring

/-- Exact `D⁻³` operator-norm bound for the PLUS rank-2 star coupling perturbation. -/
theorem plusBohrCoupling_diff_norm_le {D : ℕ} (hD : 2 ≤ D) (B : Matrix (Fin D) (Fin D) ℂ) :
    ‖plusBohrCoupling B - darkBohrCoupling B‖ ≤ plusBohrEpsilon D := by
  have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have heps : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  let c : ℝ := plusBohrEpsilon D / Real.sqrt ((D : ℝ) - 1)
  have hc_nn : 0 ≤ c := div_nonneg heps (Real.sqrt_nonneg _)
  let Δ : Matrix (Fin D) (Fin D) ℂ := plusBohrCoupling B - darkBohrCoupling B
  have hΔ_entry (j i : Fin D) :
      Δ j i = if (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0) then (c : ℂ) else 0 := by
    simp [Δ, plusBohrCoupling, c]
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ heps
  intro x
  change ‖Matrix.toLpLin 2 2 Δ x‖ ≤ plusBohrEpsilon D * ‖x‖
  rw [Matrix.toLpLin_apply]
  let z : Fin D := ⟨0, by omega⟩
  have hsq : ‖WithLp.toLp 2 (Δ *ᵥ x.ofLp)‖ ^ 2 ≤ (plusBohrEpsilon D * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ j : Fin D, ‖(Δ *ᵥ x.ofLp) j‖ ^ 2 =
        ‖(Δ *ᵥ x.ofLp) z‖ ^ 2 + ∑ j ∈ univ.erase z, ‖(Δ *ᵥ x.ofLp) j‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    rw [hsplit]
    have hxsplit : ∑ j : Fin D, ‖x.ofLp j‖ ^ 2 =
        ‖x.ofLp z‖ ^ 2 + ∑ j ∈ univ.erase z, ‖x.ofLp j‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    rw [hxsplit, mul_add]
    have hcard_erase : ((univ.erase z : Finset (Fin D)).card : ℝ) = (D : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
      have h1 : 1 ≤ D := by omega
      simpa using (Nat.cast_sub h1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - ((1 : ℕ) : ℝ))
    have hcsq : c ^ 2 * ((D : ℝ) - 1) = plusBohrEpsilon D ^ 2 := by
      dsimp [c]
      rw [div_pow, Real.sq_sqrt hD1.le, div_mul_cancel₀ _ hD1.ne']
    have hrow0 : ‖(Δ *ᵥ x.ofLp) z‖ ^ 2 ≤ plusBohrEpsilon D ^ 2 * ∑ i ∈ univ.erase z, ‖x.ofLp i‖ ^ 2 := by
      have hval : (Δ *ᵥ x.ofLp) z = (c : ℂ) * ∑ i ∈ univ.erase z, x.ofLp i := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        have hz0 : Δ z z * x.ofLp z = 0 := by simp [hΔ_entry, z]
        rw [hz0, zero_add]
        apply Finset.sum_congr rfl
        intro i hi
        have hi0 : i.val ≠ 0 := fun hv => (Finset.mem_erase.mp hi).1 (Fin.ext hv)
        simp [hΔ_entry, z, hi0]
      rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nn, mul_pow]
      have hcs : ‖∑ i ∈ univ.erase z, x.ofLp i‖ ^ 2 ≤
          ((univ.erase z).card : ℝ) * ∑ i ∈ univ.erase z, ‖x.ofLp i‖ ^ 2 := by
        calc ‖∑ i ∈ univ.erase z, x.ofLp i‖ ^ 2
            ≤ (∑ i ∈ univ.erase z, ‖x.ofLp i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ ((univ.erase z).card : ℝ) * ∑ i ∈ univ.erase z, ‖x.ofLp i‖ ^ 2 := by
              have h := sq_sum_le_card_mul_sum_sq (s := univ.erase z) (f := fun i => ‖x.ofLp i‖)
              simpa [nsmul_eq_mul] using h
      calc c ^ 2 * ‖∑ i ∈ univ.erase z, x.ofLp i‖ ^ 2
          ≤ c ^ 2 * (((univ.erase z).card : ℝ) * ∑ i ∈ univ.erase z, ‖x.ofLp i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
        _ = (c ^ 2 * ((D : ℝ) - 1)) * ∑ i ∈ univ.erase z, ‖x.ofLp i‖ ^ 2 := by
            rw [hcard_erase]; ring
        _ = plusBohrEpsilon D ^ 2 * ∑ i ∈ univ.erase z, ‖x.ofLp i‖ ^ 2 := by rw [hcsq]
    have hrest : ∑ j ∈ univ.erase z, ‖(Δ *ᵥ x.ofLp) j‖ ^ 2 =
        plusBohrEpsilon D ^ 2 * ‖x.ofLp z‖ ^ 2 := by
      have hterm (j : Fin D) (hj : j ∈ univ.erase z) :
          ‖(Δ *ᵥ x.ofLp) j‖ ^ 2 = c ^ 2 * ‖x.ofLp z‖ ^ 2 := by
        have hj0 : j.val ≠ 0 := fun hv => (Finset.mem_erase.mp hj).1 (Fin.ext hv)
        have hval : (Δ *ᵥ x.ofLp) j = (c : ℂ) * x.ofLp z := by
          rw [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single z]
          · simp [hΔ_entry, z, hj0]
          · intro i _ hi
            have hi0 : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
            simp [hΔ_entry, hj0, hi0]
          · simp
        rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nn, mul_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard_erase,
        mul_comm ((D : ℝ) - 1), hcsq]
    linarith
  have hnonneg : 0 ≤ plusBohrEpsilon D * ‖x‖ := mul_nonneg heps (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (Δ *ᵥ x.ofLp)), hnonneg]

end NormBounds

section TraceWordsAndCovariances

/-- Evaluate a binary operator word (`false ↦ H`, `true ↦ O`) in `Matrix (Fin D) (Fin D) ℂ`. -/
def bohrEvalWord {D : ℕ} (H O : Matrix (Fin D) (Fin D) ℂ) : List Bool → Matrix (Fin D) (Fin D) ℂ
  | [] => 1
  | b :: bs => (if b then O else H) * bohrEvalWord H O bs

private theorem bohrEvalWord_append {D : ℕ} (H O : Matrix (Fin D) (Fin D) ℂ)
    (w₁ w₂ : List Bool) :
    bohrEvalWord H O (w₁ ++ w₂) = bohrEvalWord H O w₁ * bohrEvalWord H O w₂ := by
  induction w₁ with
  | nil => simp [bohrEvalWord]
  | cons b bs ih => simp [bohrEvalWord, ih, Matrix.mul_assoc]

private theorem bohrEvalWord_norm_le {D : ℕ} (H O : Matrix (Fin D) (Fin D) ℂ)
    {M : ℝ} (hM : 1 ≤ M) (hH : ‖H‖ ≤ M) (hO : ‖O‖ ≤ M) (w : List Bool) :
    ‖bohrEvalWord H O w‖ ≤ M ^ w.length := by
  induction w with
  | nil =>
    simp only [bohrEvalWord, List.length_nil, pow_zero]
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖Matrix.toLpLin 2 2 (1 : Matrix (Fin D) (Fin D) ℂ) x‖ ≤ 1 * ‖x‖
    rw [Matrix.toLpLin_apply, Matrix.one_mulVec, one_mul]
  | cons b bs ih =>
    simp only [bohrEvalWord, List.length_cons, pow_succ']
    have hb : ‖if b then O else H‖ ≤ M := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hH
      · simp only [↓reduceIte]; exact hO
    exact (norm_mul_le _ _).trans (mul_le_mul hb ih (norm_nonneg _) (zero_le_one.trans hM))

private theorem bohrEvalWord_diff_norm_le {D : ℕ}
    (H O H' O' : Matrix (Fin D) (Fin D) ℂ)
    {M δ : ℝ} (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hH : ‖H‖ ≤ M) (hO : ‖O‖ ≤ M) (hH' : ‖H'‖ ≤ M) (hO' : ‖O'‖ ≤ M)
    (hdH : ‖H - H'‖ ≤ δ) (hdO : ‖O - O'‖ ≤ δ) (w : List Bool) :
    ‖bohrEvalWord H O w - bohrEvalWord H' O' w‖ ≤ (w.length : ℝ) * M ^ (w.length - 1) * δ := by
  induction w with
  | nil => simp [bohrEvalWord]
  | cons b bs ih =>
    let X := if b then O else H
    let X' := if b then O' else H'
    have hX : ‖X‖ ≤ M := by
      dsimp only [X]; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hH
      · simp only [↓reduceIte]; exact hO
    have hX' : ‖X'‖ ≤ M := by
      dsimp only [X']; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hH'
      · simp only [↓reduceIte]; exact hO'
    have hdX : ‖X - X'‖ ≤ δ := by
      dsimp only [X, X']; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hdH
      · simp only [↓reduceIte]; exact hdO
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    have hsplit : bohrEvalWord H O (b :: bs) - bohrEvalWord H' O' (b :: bs) =
        (X - X') * bohrEvalWord H O bs + X' * (bohrEvalWord H O bs - bohrEvalWord H' O' bs) := by
      simp [bohrEvalWord, X, X', sub_mul, mul_sub]
    rw [hsplit]
    have ht1 : ‖(X - X') * bohrEvalWord H O bs‖ ≤ M ^ bs.length * δ := by
      calc ‖(X - X') * bohrEvalWord H O bs‖
          ≤ ‖X - X'‖ * ‖bohrEvalWord H O bs‖ := norm_mul_le _ _
        _ ≤ δ * M ^ bs.length := mul_le_mul hdX (bohrEvalWord_norm_le H O hM hH hO bs) (norm_nonneg _) hδ
        _ = M ^ bs.length * δ := mul_comm _ _
    have ht2 : ‖X' * (bohrEvalWord H O bs - bohrEvalWord H' O' bs)‖ ≤
        (bs.length : ℝ) * M ^ bs.length * δ := by
      cases bs with
      | nil => simp [bohrEvalWord]
      | cons b2 bs2 =>
        calc ‖X' * (bohrEvalWord H O (b2 :: bs2) - bohrEvalWord H' O' (b2 :: bs2))‖
            ≤ ‖X'‖ * ‖bohrEvalWord H O (b2 :: bs2) - bohrEvalWord H' O' (b2 :: bs2)‖ := norm_mul_le _ _
          _ ≤ M * (((b2 :: bs2).length : ℝ) * M ^ ((b2 :: bs2).length - 1) * δ) :=
              mul_le_mul hX' ih (norm_nonneg _) hM0
          _ = ((b2 :: bs2).length : ℝ) * M ^ (b2 :: bs2).length * δ := by
              simp only [List.length_cons, Nat.add_sub_cancel, pow_succ']; ring
    calc ‖(X - X') * bohrEvalWord H O bs + X' * (bohrEvalWord H O bs - bohrEvalWord H' O' bs)‖
        ≤ ‖(X - X') * bohrEvalWord H O bs‖ + ‖X' * (bohrEvalWord H O bs - bohrEvalWord H' O' bs)‖ :=
          norm_add_le _ _
      _ ≤ M ^ bs.length * δ + (bs.length : ℝ) * M ^ bs.length * δ := add_le_add ht1 ht2
      _ = (((b :: bs).length : ℝ)) * M ^ ((b :: bs).length - 1) * δ := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring

private theorem entry_norm_le_l2_opNorm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ I := EuclideanSpace.basisFun I ℂ j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun I ℂ).orthonormal.norm_eq_one j
  have hmul := Matrix.l2_opNorm_mulVec A e
  rw [he, mul_one] at hmul
  have hfun : (e : I → ℂ) = Pi.single j 1 := by
    ext k; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]
  have hcoord : ‖(WithLp.toLp 2 (A *ᵥ e.ofLp)).ofLp i‖ ≤ ‖WithLp.toLp 2 (A *ᵥ e.ofLp)‖ :=
    PiLp.norm_apply_le _ i
  have hval : (WithLp.toLp 2 (A *ᵥ e.ofLp)).ofLp i = A i j := by
    simp [hfun]
  rw [hval] at hcoord
  exact hcoord.trans hmul

private theorem trace_norm_le_card_mul_norm {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖A.trace‖ ≤ (D : ℝ) * ‖A‖ := by
  rw [Matrix.trace]
  calc ‖∑ i : Fin D, A i i‖
      ≤ ∑ i : Fin D, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin D, ‖A‖ := Finset.sum_le_sum fun i _ => entry_norm_le_l2_opNorm A i i
    _ = (D : ℝ) * ‖A‖ := by simp

private theorem trace_darkProj_mul_norm_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖(darkProj D * A).trace‖ ≤ 2 * ‖A‖ := by
  let S : Finset (Fin D) := univ.filter (fun i : Fin D => i.val < 2)
  have hScard : S.card ≤ 2 := by
    have hsub : S.image Fin.val ⊆ Finset.range 2 := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have h1 : S.card = (S.image Fin.val).card :=
      (Finset.card_image_of_injective S Fin.val_injective).symm
    rw [h1]
    exact (Finset.card_le_card hsub).trans (by simp)
  have htr : (darkProj D * A).trace = ∑ i ∈ S, A i i := by
    rw [Matrix.trace, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [darkProj, Matrix.diagonal_mul]
  rw [htr]
  calc ‖∑ i ∈ S, A i i‖
      ≤ ∑ i ∈ S, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, ‖A‖ := Finset.sum_le_sum fun i _ => entry_norm_le_l2_opNorm A i i
    _ = (S.card : ℝ) * ‖A‖ := by simp
    _ ≤ 2 * ‖A‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (norm_nonneg _)

private theorem darkCompress_sub_eq {D : ℕ} (X : Matrix (Fin D) (Fin D) ℂ) :
    darkCompProj D * X * darkCompProj D - X =
      -(darkProj D * X + darkCompProj D * X * darkProj D) := by
  have h1 : darkProj D * X + darkCompProj D * X = X := by
    rw [← add_mul, darkProj_add_darkCompProj, Matrix.one_mul]
  have h2 : darkCompProj D * X * darkProj D + darkCompProj D * X * darkCompProj D =
      darkCompProj D * X := by
    rw [← mul_add, darkProj_add_darkCompProj, Matrix.mul_one]
  calc darkCompProj D * X * darkCompProj D - X
      = (darkCompProj D * X - darkCompProj D * X * darkProj D) -
          (darkProj D * X + darkCompProj D * X) := by
        rw [eq_sub_of_add_eq' h2, h1]
    _ = -(darkProj D * X + darkCompProj D * X * darkProj D) := by abel

private theorem trace_sandwich_darkDiff_norm_le {D : ℕ}
    (L X R : Matrix (Fin D) (Fin D) ℂ) :
    ‖(L * (darkCompProj D * X * darkCompProj D - X) * R).trace‖ ≤ 4 * ‖L‖ * ‖X‖ * ‖R‖ := by
  rw [darkCompress_sub_eq]
  have hrew : L * -(darkProj D * X + darkCompProj D * X * darkProj D) * R =
      -(L * darkProj D * X * R + L * darkCompProj D * X * darkProj D * R) := by
    simp [mul_neg, neg_mul, mul_add, add_mul, Matrix.mul_assoc]
  rw [hrew, Matrix.trace_neg, norm_neg, Matrix.trace_add]
  have ht1 : ‖(L * darkProj D * X * R).trace‖ ≤ 2 * (‖L‖ * ‖X‖ * ‖R‖) := by
    have hcyc : (L * darkProj D * X * R).trace = (darkProj D * (X * R * L)).trace := by
      calc (L * darkProj D * X * R).trace
          = (L * (darkProj D * (X * R))).trace := by simp [Matrix.mul_assoc]
        _ = (darkProj D * (X * R) * L).trace := Matrix.trace_mul_comm _ _
        _ = (darkProj D * (X * R * L)).trace := by simp [Matrix.mul_assoc]
    rw [hcyc]
    calc ‖(darkProj D * (X * R * L)).trace‖
        ≤ 2 * ‖X * R * L‖ := trace_darkProj_mul_norm_le _
      _ ≤ 2 * (‖X * R‖ * ‖L‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
      _ ≤ 2 * ((‖X‖ * ‖R‖) * ‖L‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            (by norm_num)
      _ = 2 * (‖L‖ * ‖X‖ * ‖R‖) := by ring
  have ht2 : ‖(L * darkCompProj D * X * darkProj D * R).trace‖ ≤ 2 * (‖L‖ * ‖X‖ * ‖R‖) := by
    have hcyc : (L * darkCompProj D * X * darkProj D * R).trace =
        (darkProj D * (R * L * darkCompProj D * X)).trace := by
      calc (L * darkCompProj D * X * darkProj D * R).trace
          = ((L * darkCompProj D * X) * (darkProj D * R)).trace := by simp [Matrix.mul_assoc]
        _ = ((darkProj D * R) * (L * darkCompProj D * X)).trace := Matrix.trace_mul_comm _ _
        _ = (darkProj D * (R * L * darkCompProj D * X)).trace := by simp [Matrix.mul_assoc]
    rw [hcyc]
    have hQ := darkCompProj_norm_le_one D
    calc ‖(darkProj D * (R * L * darkCompProj D * X)).trace‖
        ≤ 2 * ‖R * L * darkCompProj D * X‖ := trace_darkProj_mul_norm_le _
      _ ≤ 2 * (‖R * L * darkCompProj D‖ * ‖X‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
      _ ≤ 2 * ((‖R * L‖ * ‖darkCompProj D‖) * ‖X‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            (by norm_num)
      _ ≤ 2 * ((‖R * L‖ * 1) * ‖X‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ (norm_nonneg _)) (norm_nonneg _)) (by norm_num)
      _ ≤ 2 * (((‖R‖ * ‖L‖) * 1) * ‖X‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) zero_le_one) (norm_nonneg _))
            (by norm_num)
      _ = 2 * (‖L‖ * ‖X‖ * ‖R‖) := by ring
  calc ‖(L * darkProj D * X * R).trace + (L * darkCompProj D * X * darkProj D * R).trace‖
      ≤ ‖(L * darkProj D * X * R).trace‖ + ‖(L * darkCompProj D * X * darkProj D * R).trace‖ :=
        norm_add_le _ _
    _ ≤ 2 * (‖L‖ * ‖X‖ * ‖R‖) + 2 * (‖L‖ * ‖X‖ * ‖R‖) := add_le_add ht1 ht2
    _ = 4 * ‖L‖ * ‖X‖ * ‖R‖ := by ring

/-- Exact telescoping identity for any DARK-compressed trace word difference. -/
private theorem bohrEvalWord_dark_telescope {D : ℕ} (H O : Matrix (Fin D) (Fin D) ℂ)
    (w : List Bool) :
    bohrEvalWord (darkCompProj D * H * darkCompProj D) (darkCompProj D * O * darkCompProj D) w -
        bohrEvalWord H O w =
      ∑ j : Fin w.length,
        bohrEvalWord H O (w.take j.val) *
          (darkCompProj D * (if w.get j then O else H) * darkCompProj D -
            (if w.get j then O else H)) *
          bohrEvalWord (darkCompProj D * H * darkCompProj D)
            (darkCompProj D * O * darkCompProj D) (w.drop (j.val + 1)) := by
  induction w with
  | nil => simp [bohrEvalWord]
  | cons b bs ih =>
    let Q := darkCompProj D
    let H' := Q * H * Q
    let O' := Q * O * Q
    let X := if b then O else H
    let X' := if b then O' else H'
    have hX' : X' = Q * X * Q := by cases b <;> rfl
    have hstep : bohrEvalWord H' O' (b :: bs) - bohrEvalWord H O (b :: bs) =
        (X' - X) * bohrEvalWord H' O' bs + X * (bohrEvalWord H' O' bs - bohrEvalWord H O bs) := by
      simp [bohrEvalWord, X, X', sub_mul, mul_sub]
    rw [hstep, ih, Finset.mul_sum]
    symm
    change ∑ j : Fin (bs.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    congr 1
    · simp only [bohrEvalWord, List.take_zero, Matrix.one_mul, Fin.val_zero, List.get_eq_getElem,
        List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, hX', X, Q, H', O']
    · apply Finset.sum_congr rfl
      intro j _
      simp [bohrEvalWord, X, Matrix.mul_assoc]

/-- Dimension-free deterministic DARK trace-word bias bound (`app_g.tex:365-368`):
for any word `w` of length `m` and norm bound `M ≥ 1`,
`‖Tr(W(H_dark, O_dark)) - Tr(W(H, O))‖ ≤ 4 m M^m` (independent of `D`). -/
theorem dark_trace_word_bias_bound {D : ℕ}
    (H O : Matrix (Fin D) (Fin D) ℂ) {M : ℝ} (hM : 1 ≤ M)
    (hH : ‖H‖ ≤ M) (hO : ‖O‖ ≤ M) (w : List Bool) :
    ‖(bohrEvalWord (darkCompProj D * H * darkCompProj D)
        (darkCompProj D * O * darkCompProj D) w - bohrEvalWord H O w).trace‖ ≤
      4 * (w.length : ℝ) * M ^ w.length := by
  let Q := darkCompProj D
  have hQ := darkCompProj_norm_le_one D
  have hH' : ‖Q * H * Q‖ ≤ M := by
    rw [← darkBohrCoupling_eq_mul]; exact (darkBohrCoupling_norm_le H).trans hH
  have hO' : ‖Q * O * Q‖ ≤ M := by
    rw [← darkBohrCoupling_eq_mul]; exact (darkBohrCoupling_norm_le O).trans hO
  rw [bohrEvalWord_dark_telescope, Matrix.trace_sum]
  calc ‖∑ j : Fin w.length, _‖
      ≤ ∑ j : Fin w.length, ‖(_ : Matrix (Fin D) (Fin D) ℂ).trace‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin w.length, 4 * M ^ w.length := by
        apply Finset.sum_le_sum
        intro j _
        have ht := trace_sandwich_darkDiff_norm_le
          (bohrEvalWord H O (w.take j.val))
          (if w.get j then O else H)
          (bohrEvalWord (Q * H * Q) (Q * O * Q) (w.drop (j.val + 1)))
        have hL : ‖bohrEvalWord H O (w.take j.val)‖ ≤ M ^ j.val := by
          have h := bohrEvalWord_norm_le H O hM hH hO (w.take j.val)
          rwa [List.length_take, Nat.min_eq_left j.isLt.le] at h
        have hX : ‖if w.get j then O else H‖ ≤ M := by
          cases w.get j
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hH
          · simp only [↓reduceIte]; exact hO
        have hR : ‖bohrEvalWord (Q * H * Q) (Q * O * Q) (w.drop (j.val + 1))‖ ≤
            M ^ (w.length - (j.val + 1)) := by
          have h := bohrEvalWord_norm_le (Q * H * Q) (Q * O * Q) hM hH' hO' (w.drop (j.val + 1))
          rwa [List.length_drop] at h
        have hM0 : 0 ≤ M := zero_le_one.trans hM
        have hexp : M ^ j.val * M * M ^ (w.length - (j.val + 1)) = M ^ w.length := by
          rw [← pow_succ, ← pow_add]
          congr 1; omega
        calc ‖_‖
            ≤ 4 * ‖bohrEvalWord H O (w.take j.val)‖ * ‖if w.get j then O else H‖ *
                ‖bohrEvalWord (Q * H * Q) (Q * O * Q) (w.drop (j.val + 1))‖ := ht
          _ ≤ 4 * M ^ j.val * M * M ^ (w.length - (j.val + 1)) := by
              have h1 := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 4)
              have h2 := mul_le_mul h1 hX (norm_nonneg _) (by positivity)
              exact mul_le_mul h2 hR (norm_nonneg _) (by positivity)
          _ = 4 * M ^ w.length := by rw [mul_assoc, mul_assoc, ← mul_assoc (M ^ j.val), hexp]
    _ = 4 * (w.length : ℝ) * M ^ w.length := by simp; ring

/-- Dimension-free DARK random trace-word fluctuation bound (`app_g.tex:365-368`):
subtracting the deterministic reference bias `F(R)` leaves a random residual
`≤ 4 m² M^(m-1) δ_op` with NO dimension factor `D`. -/
theorem dark_trace_word_fluctuation_bound {D : ℕ}
    (H O Href Oref : Matrix (Fin D) (Fin D) ℂ) {M δ : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hH : ‖H‖ ≤ M) (hO : ‖O‖ ≤ M) (hHr : ‖Href‖ ≤ M) (hOr : ‖Oref‖ ≤ M)
    (hdH : ‖H - Href‖ ≤ δ) (hdO : ‖O - Oref‖ ≤ δ) (w : List Bool) :
    let Q := darkCompProj D
    let F (A B : Matrix (Fin D) (Fin D) ℂ) :=
      (bohrEvalWord (Q * A * Q) (Q * B * Q) w - bohrEvalWord A B w).trace
    ‖F H O - F Href Oref‖ ≤ 4 * (w.length : ℝ) ^ 2 * M ^ (w.length - 1) * δ := by
  dsimp only
  let Q := darkCompProj D
  have hH' : ‖Q * H * Q‖ ≤ M := by
    rw [← darkBohrCoupling_eq_mul]; exact (darkBohrCoupling_norm_le H).trans hH
  have hO' : ‖Q * O * Q‖ ≤ M := by
    rw [← darkBohrCoupling_eq_mul]; exact (darkBohrCoupling_norm_le O).trans hO
  have hHr' : ‖Q * Href * Q‖ ≤ M := by
    rw [← darkBohrCoupling_eq_mul]; exact (darkBohrCoupling_norm_le Href).trans hHr
  have hOr' : ‖Q * Oref * Q‖ ≤ M := by
    rw [← darkBohrCoupling_eq_mul]; exact (darkBohrCoupling_norm_le Oref).trans hOr
  have hdH' : ‖Q * H * Q - Q * Href * Q‖ ≤ δ := by
    have heq : Q * H * Q - Q * Href * Q = darkBohrCoupling (H - Href) := by
      rw [darkBohrCoupling_eq_mul]; dsimp only [Q]; simp [mul_sub, sub_mul]
    rw [heq]; exact (darkBohrCoupling_norm_le (H - Href)).trans hdH
  have hdO' : ‖Q * O * Q - Q * Oref * Q‖ ≤ δ := by
    have heq : Q * O * Q - Q * Oref * Q = darkBohrCoupling (O - Oref) := by
      rw [darkBohrCoupling_eq_mul]; dsimp only [Q]; simp [mul_sub, sub_mul]
    rw [heq]; exact (darkBohrCoupling_norm_le (O - Oref)).trans hdO
  rw [bohrEvalWord_dark_telescope H O w, bohrEvalWord_dark_telescope Href Oref w,
    Matrix.trace_sum, Matrix.trace_sum, ← Finset.sum_sub_distrib]
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  calc ‖∑ j : Fin w.length, _‖
      ≤ ∑ j : Fin w.length, ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin w.length, 4 * (w.length : ℝ) * M ^ (w.length - 1) * δ := by
        apply Finset.sum_le_sum
        intro j _
        let L := bohrEvalWord H O (w.take j.val)
        let Lr := bohrEvalWord Href Oref (w.take j.val)
        let X := if w.get j then O else H
        let Xr := if w.get j then Oref else Href
        let R := bohrEvalWord (Q * H * Q) (Q * O * Q) (w.drop (j.val + 1))
        let Rr := bohrEvalWord (Q * Href * Q) (Q * Oref * Q) (w.drop (j.val + 1))
        have hdecomp :
            L * (Q * X * Q - X) * R - Lr * (Q * Xr * Q - Xr) * Rr =
              (L - Lr) * (Q * X * Q - X) * R +
              Lr * (Q * (X - Xr) * Q - (X - Xr)) * R +
              Lr * (Q * Xr * Q - Xr) * (R - Rr) := by
          simp only [sub_mul, mul_sub]; abel
        rw [← Matrix.trace_sub, hdecomp, Matrix.trace_add, Matrix.trace_add]
        have hlenL : (w.take j.val).length = j.val := by
          rw [List.length_take, Nat.min_eq_left j.isLt.le]
        have hlenR : (w.drop (j.val + 1)).length = w.length - (j.val + 1) := List.length_drop
        have hX : ‖X‖ ≤ M := by
          dsimp only [X]; cases w.get j
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hH
          · simp only [↓reduceIte]; exact hO
        have hXr : ‖Xr‖ ≤ M := by
          dsimp only [Xr]; cases w.get j
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hHr
          · simp only [↓reduceIte]; exact hOr
        have hdX : ‖X - Xr‖ ≤ δ := by
          dsimp only [X, Xr]; cases w.get j
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hdH
          · simp only [↓reduceIte]; exact hdO
        have hLr : ‖Lr‖ ≤ M ^ j.val := by
          simpa [hlenL] using bohrEvalWord_norm_le Href Oref hM hHr hOr (w.take j.val)
        have hR : ‖R‖ ≤ M ^ (w.length - (j.val + 1)) := by
          simpa [hlenR] using bohrEvalWord_norm_le (Q * H * Q) (Q * O * Q) hM hH' hO' (w.drop (j.val + 1))
        have hdL : ‖L - Lr‖ ≤ (j.val : ℝ) * M ^ (j.val - 1) * δ := by
          simpa [hlenL] using bohrEvalWord_diff_norm_le H O Href Oref hM hδ hH hO hHr hOr hdH hdO (w.take j.val)
        have hdR : ‖R - Rr‖ ≤ ((w.length - (j.val + 1) : ℕ) : ℝ) *
            M ^ (w.length - (j.val + 1) - 1) * δ := by
          simpa [hlenR] using bohrEvalWord_diff_norm_le (Q * H * Q) (Q * O * Q)
            (Q * Href * Q) (Q * Oref * Q) hM hδ hH' hO' hHr' hOr' hdH' hdO' (w.drop (j.val + 1))
        -- Bound each of the three trace terms
        have hT1 : ‖((L - Lr) * (Q * X * Q - X) * R).trace‖ ≤
            4 * (j.val : ℝ) * M ^ (w.length - 1) * δ := by
          by_cases hj0 : j.val = 0
          · have hzero : L - Lr = 0 := by simp [L, Lr, hj0, bohrEvalWord]
            simp [hzero, hj0]
          · have hexp : M ^ (j.val - 1) * M * M ^ (w.length - (j.val + 1)) = M ^ (w.length - 1) := by
              rw [← pow_succ, ← pow_add]; congr 1; omega
            calc ‖((L - Lr) * (Q * X * Q - X) * R).trace‖
                ≤ 4 * ‖L - Lr‖ * ‖X‖ * ‖R‖ := trace_sandwich_darkDiff_norm_le _ _ _
              _ ≤ 4 * ((j.val : ℝ) * M ^ (j.val - 1) * δ) * M * M ^ (w.length - (j.val + 1)) := by
                  have h1 := mul_le_mul_of_nonneg_left hdL (by norm_num : (0 : ℝ) ≤ 4)
                  have h2 := mul_le_mul h1 hX (norm_nonneg _) (by positivity)
                  exact mul_le_mul h2 hR (norm_nonneg _) (by positivity)
              _ = 4 * (j.val : ℝ) * (M ^ (j.val - 1) * M * M ^ (w.length - (j.val + 1))) * δ := by ring
              _ = 4 * (j.val : ℝ) * M ^ (w.length - 1) * δ := by rw [hexp]
        have hT2 : ‖(Lr * (Q * (X - Xr) * Q - (X - Xr)) * R).trace‖ ≤
            4 * M ^ (w.length - 1) * δ := by
          have hexp : M ^ j.val * M ^ (w.length - (j.val + 1)) = M ^ (w.length - 1) := by
            rw [← pow_add]; congr 1; omega
          calc ‖(Lr * (Q * (X - Xr) * Q - (X - Xr)) * R).trace‖
              ≤ 4 * ‖Lr‖ * ‖X - Xr‖ * ‖R‖ := trace_sandwich_darkDiff_norm_le _ _ _
            _ ≤ 4 * M ^ j.val * δ * M ^ (w.length - (j.val + 1)) := by
                have h1 := mul_le_mul_of_nonneg_left hLr (by norm_num : (0 : ℝ) ≤ 4)
                have h2 := mul_le_mul h1 hdX (norm_nonneg _) (by positivity)
                exact mul_le_mul h2 hR (norm_nonneg _) (by positivity)
            _ = 4 * (M ^ j.val * M ^ (w.length - (j.val + 1))) * δ := by ring
            _ = 4 * M ^ (w.length - 1) * δ := by rw [hexp]
        have hT3 : ‖(Lr * (Q * Xr * Q - Xr) * (R - Rr)).trace‖ ≤
            4 * ((w.length - (j.val + 1) : ℕ) : ℝ) * M ^ (w.length - 1) * δ := by
          by_cases hrem : w.length - (j.val + 1) = 0
          · have hdrop : w.drop (j.val + 1) = [] := by
              rw [← List.length_eq_zero_iff, List.length_drop, hrem]
            have hzero : R - Rr = 0 := by simp [R, Rr, hdrop, bohrEvalWord]
            simp [hzero, hrem]
          · have hexp : M ^ j.val * M * M ^ (w.length - (j.val + 1) - 1) = M ^ (w.length - 1) := by
              rw [← pow_succ, ← pow_add]; congr 1; omega
            calc ‖(Lr * (Q * Xr * Q - Xr) * (R - Rr)).trace‖
                ≤ 4 * ‖Lr‖ * ‖Xr‖ * ‖R - Rr‖ := trace_sandwich_darkDiff_norm_le _ _ _
              _ ≤ 4 * M ^ j.val * M * (((w.length - (j.val + 1) : ℕ) : ℝ) *
                    M ^ (w.length - (j.val + 1) - 1) * δ) := by
                  have h1 := mul_le_mul_of_nonneg_left hLr (by norm_num : (0 : ℝ) ≤ 4)
                  have h2 := mul_le_mul h1 hXr (norm_nonneg _) (by positivity)
                  exact mul_le_mul h2 hdR (norm_nonneg _) (by positivity)
              _ = 4 * ((w.length - (j.val + 1) : ℕ) : ℝ) *
                    (M ^ j.val * M * M ^ (w.length - (j.val + 1) - 1)) * δ := by ring
              _ = 4 * ((w.length - (j.val + 1) : ℕ) : ℝ) * M ^ (w.length - 1) * δ := by rw [hexp]
        have hsum_idx : (j.val : ℝ) + 1 + ((w.length - (j.val + 1) : ℕ) : ℝ) = (w.length : ℝ) := by
          have hnat : j.val + 1 + (w.length - (j.val + 1)) = w.length := by omega
          exact_mod_cast hnat
        calc ‖_ + _ + _‖
            ≤ ‖((L - Lr) * (Q * X * Q - X) * R).trace‖ +
              ‖(Lr * (Q * (X - Xr) * Q - (X - Xr)) * R).trace‖ +
              ‖(Lr * (Q * Xr * Q - Xr) * (R - Rr)).trace‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ 4 * (j.val : ℝ) * M ^ (w.length - 1) * δ +
              4 * M ^ (w.length - 1) * δ +
              4 * ((w.length - (j.val + 1) : ℕ) : ℝ) * M ^ (w.length - 1) * δ :=
              add_le_add (add_le_add hT1 hT2) hT3
          _ = 4 * ((j.val : ℝ) + 1 + ((w.length - (j.val + 1) : ℕ) : ℝ)) * M ^ (w.length - 1) * δ := by ring
          _ = 4 * (w.length : ℝ) * M ^ (w.length - 1) * δ := by rw [hsum_idx]
    _ = 4 * (w.length : ℝ) ^ 2 * M ^ (w.length - 1) * δ := by simp [sq]; ring

/-- Unnormalized trace-word error for PLUS vs DARK (`app_g.tex:375-376`):
bounded by `D * m * M^(m-1) * max(1/(2Φ), α_q) * D⁻³ = O(D⁻²) → 0`. -/
theorem plus_trace_word_diff_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ ξ M : ℝ} (hΦ : 0 < Φ) (hξ : ξ ∈ Set.Icc 1 2) (hM : 1 ≤ M)
    (hHd : ‖diagonal (fun i => (darkBohrEnergy E i : ℂ))‖ ≤ M)
    (hHp : ‖diagonal (fun i => (plusBohrEnergy E Φ ξ i : ℂ))‖ ≤ M)
    (hOd : ‖selectedBohrCoupling q (darkBohrCoupling B)‖ ≤ M)
    (hOp : ‖selectedBohrCoupling q (plusBohrCoupling B)‖ ≤ M)
    (w : List Bool) :
    let δ := max (1 / (2 * Φ)) |selectedBohrCouplingScale q| * plusBohrEpsilon D
    ‖(bohrEvalWord (diagonal fun i => (plusBohrEnergy E Φ ξ i : ℂ))
          (selectedBohrCoupling q (plusBohrCoupling B)) w -
        bohrEvalWord (diagonal fun i => (darkBohrEnergy E i : ℂ))
          (selectedBohrCoupling q (darkBohrCoupling B)) w).trace‖ ≤
      (D : ℝ) * (w.length : ℝ) * M ^ (w.length - 1) * δ := by
  dsimp only
  let α := selectedBohrCouplingScale q
  let δ := max (1 / (2 * Φ)) |α| * plusBohrEpsilon D
  have heps : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hδ : 0 ≤ δ := mul_nonneg (le_max_of_le_right (abs_nonneg _)) heps
  have hdH : ‖diagonal (fun i => (plusBohrEnergy E Φ ξ i : ℂ)) -
      diagonal (fun i => (darkBohrEnergy E i : ℂ))‖ ≤ δ :=
    (plusBohrEnergy_diag_diff_norm_le (by omega) E hΦ hξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) heps)
  have hdO : ‖selectedBohrCoupling q (plusBohrCoupling B) -
      selectedBohrCoupling q (darkBohrCoupling B)‖ ≤ δ := by
    have hsub : selectedBohrCoupling q (plusBohrCoupling B) -
        selectedBohrCoupling q (darkBohrCoupling B) =
        (α : ℂ) • (plusBohrCoupling B - darkBohrCoupling B) := by
      simp [selectedBohrCoupling, α, smul_sub]
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |α| * ‖plusBohrCoupling B - darkBohrCoupling B‖
        ≤ |α| * plusBohrEpsilon D :=
          mul_le_mul_of_nonneg_left (plusBohrCoupling_diff_norm_le hD B) (abs_nonneg _)
      _ ≤ δ := mul_le_mul_of_nonneg_right (le_max_right _ _) heps
  calc ‖(_ : Matrix (Fin D) (Fin D) ℂ).trace‖
      ≤ (D : ℝ) * ‖bohrEvalWord (diagonal fun i => (plusBohrEnergy E Φ ξ i : ℂ))
          (selectedBohrCoupling q (plusBohrCoupling B)) w -
        bohrEvalWord (diagonal fun i => (darkBohrEnergy E i : ℂ))
          (selectedBohrCoupling q (darkBohrCoupling B)) w‖ := trace_norm_le_card_mul_norm _
    _ ≤ (D : ℝ) * ((w.length : ℝ) * M ^ (w.length - 1) * δ) :=
        mul_le_mul_of_nonneg_left
          (bohrEvalWord_diff_norm_le _ _ _ _ hM hδ hHp hOp hHd hOd hdH hdO w) (Nat.cast_nonneg D)
    _ = (D : ℝ) * (w.length : ℝ) * M ^ (w.length - 1) * δ := by ring

/-- Exact-mean centered covariance of two real random variables on a probability space. -/
def exactCenteredCov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂μ) * (Y ω - ∫ ω', Y ω' ∂μ) ∂μ

/-- Exact-mean centering annihilates any deterministic bias `(c₁, c₂)` and bounds the
covariance difference strictly by the `L²` norms of the random perturbations `(r₁, r₂)`
(`app_g.tex:368-369`). -/
theorem exactCenteredCov_bias_invariance_and_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y r₁ r₂ : Ω → ℝ) (c₁ c₂ : ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hr₁ : MemLp r₁ 2 μ) (hr₂ : MemLp r₂ 2 μ) :
    |exactCenteredCov μ (fun ω => X ω + c₁ + r₁ ω) (fun ω => Y ω + c₂ + r₂ ω) -
        exactCenteredCov μ X Y| ≤
      Real.sqrt (∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ) * Real.sqrt (∫ ω, r₂ ω ^ 2 ∂μ) +
      Real.sqrt (∫ ω, r₁ ω ^ 2 ∂μ) * Real.sqrt (∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ) +
      Real.sqrt (∫ ω, r₁ ω ^ 2 ∂μ) * Real.sqrt (∫ ω, r₂ ω ^ 2 ∂μ) := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hr₁1 : Integrable r₁ μ := hr₁.integrable one_le_two
  have hr₂1 : Integrable r₂ μ := hr₂.integrable one_le_two
  let μX := ∫ ω', X ω' ∂μ
  let μY := ∫ ω', Y ω' ∂μ
  let μr₁ := ∫ ω', r₁ ω' ∂μ
  let μr₂ := ∫ ω', r₂ ω' ∂μ
  let Xc : Ω → ℝ := fun ω => X ω - μX
  let Yc : Ω → ℝ := fun ω => Y ω - μY
  let r₁c : Ω → ℝ := fun ω => r₁ ω - μr₁
  let r₂c : Ω → ℝ := fun ω => r₂ ω - μr₂
  have hXc : MemLp Xc 2 μ := hX.sub (memLp_const μX)
  have hYc : MemLp Yc 2 μ := hY.sub (memLp_const μY)
  have hr₁c : MemLp r₁c 2 μ := hr₁.sub (memLp_const μr₁)
  have hr₂c : MemLp r₂c 2 μ := hr₂.sub (memLp_const μr₂)
  have hmean₁ : ∫ ω', (X ω' + c₁ + r₁ ω') ∂μ = μX + c₁ + μr₁ := by
    have hXc1 : Integrable (fun ω' => X ω' + c₁) μ := hX1.add (integrable_const c₁)
    rw [integral_add hXc1 hr₁1, integral_add hX1 (integrable_const c₁), integral_const]
    simp [μX, μr₁]
  have hmean₂ : ∫ ω', (Y ω' + c₂ + r₂ ω') ∂μ = μY + c₂ + μr₂ := by
    have hYc2 : Integrable (fun ω' => Y ω' + c₂) μ := hY1.add (integrable_const c₂)
    rw [integral_add hYc2 hr₂1, integral_add hY1 (integrable_const c₂), integral_const]
    simp [μY, μr₂]
  have hpt (ω : Ω) :
      ((X ω + c₁ + r₁ ω) - ∫ ω', (X ω' + c₁ + r₁ ω') ∂μ) *
        ((Y ω + c₂ + r₂ ω) - ∫ ω', (Y ω' + c₂ + r₂ ω') ∂μ) - Xc ω * Yc ω =
      Xc ω * r₂c ω + r₁c ω * Yc ω + r₁c ω * r₂c ω := by
    rw [hmean₁, hmean₂]
    dsimp [Xc, Yc, r₁c, r₂c]
    ring
  have hcs (A B : Ω → ℝ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
      |∫ ω, A ω * B ω ∂μ| ≤
        Real.sqrt (∫ ω, A ω ^ 2 ∂μ) * Real.sqrt (∫ ω, B ω ^ 2 ∂μ) := by
    have hAB : Integrable (fun ω => A ω * B ω) μ := hA.integrable_mul hB
    have hA2 : Integrable (fun ω => A ω ^ 2) μ := hA.integrable_sq
    have hB2 : Integrable (fun ω => B ω ^ 2) μ := hB.integrable_sq
    have hI_A : 0 ≤ ∫ ω, A ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hI_B : 0 ≤ ∫ ω, B ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hquad (t : ℝ) : 0 ≤ (∫ ω, A ω ^ 2 ∂μ) * t ^ 2 + 2 * (∫ ω, A ω * B ω ∂μ) * t +
        (∫ ω, B ω ^ 2 ∂μ) := by
      have hnn : 0 ≤ ∫ ω, (A ω * t + B ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun ω => (A ω * t + B ω) ^ 2) =
          (fun ω => t ^ 2 * A ω ^ 2 + (2 * t) * (A ω * B ω) + B ω ^ 2) := by
        funext ω; ring
      have h12 : Integrable (fun ω => t ^ 2 * A ω ^ 2 + (2 * t) * (A ω * B ω)) μ :=
        (hA2.const_mul (t ^ 2)).add (hAB.const_mul (2 * t))
      rw [hexp, integral_add h12 hB2, integral_add (hA2.const_mul (t ^ 2)) (hAB.const_mul (2 * t)),
        integral_const_mul, integral_const_mul] at hnn
      linarith
    have hdisc : (∫ ω, A ω * B ω ∂μ) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ) := by
      by_cases hA0 : ∫ ω, A ω ^ 2 ∂μ = 0
      · rw [hA0, zero_mul]
        have hlin (t : ℝ) : 0 ≤ 2 * (∫ ω, A ω * B ω ∂μ) * t + (∫ ω, B ω ^ 2 ∂μ) := by
          simpa [hA0] using hquad t
        have hzero : ∫ ω, A ω * B ω ∂μ = 0 := by
          by_contra hne
          have h1 := hlin (-((∫ ω, B ω ^ 2 ∂μ) + 1) / (2 * ∫ ω, A ω * B ω ∂μ))
          have h2 : 2 * (∫ ω, A ω * B ω ∂μ) *
              (-((∫ ω, B ω ^ 2 ∂μ) + 1) / (2 * ∫ ω, A ω * B ω ∂μ)) = -((∫ ω, B ω ^ 2 ∂μ) + 1) :=
            mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)
          linarith
        rw [hzero]; norm_num
      · have hApos : 0 < ∫ ω, A ω ^ 2 ∂μ := lt_of_le_of_ne hI_A (Ne.symm hA0)
        have hmin := hquad (-(∫ ω, A ω * B ω ∂μ) / (∫ ω, A ω ^ 2 ∂μ))
        have halg : (∫ ω, A ω ^ 2 ∂μ) * (-(∫ ω, A ω * B ω ∂μ) / (∫ ω, A ω ^ 2 ∂μ)) ^ 2 +
            2 * (∫ ω, A ω * B ω ∂μ) * (-(∫ ω, A ω * B ω ∂μ) / (∫ ω, A ω ^ 2 ∂μ)) +
            (∫ ω, B ω ^ 2 ∂μ) =
            ((∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ) - (∫ ω, A ω * B ω ∂μ) ^ 2) /
              (∫ ω, A ω ^ 2 ∂μ) := by
          field_simp [hApos.ne']; ring
        rw [halg, div_nonneg_iff] at hmin
        rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    have hsq_rhs : (Real.sqrt (∫ ω, A ω ^ 2 ∂μ) * Real.sqrt (∫ ω, B ω ^ 2 ∂μ)) ^ 2 =
        (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ) := by
      rw [mul_pow, Real.sq_sqrt hI_A, Real.sq_sqrt hI_B]
    have hrhs_nn : 0 ≤ Real.sqrt (∫ ω, A ω ^ 2 ∂μ) * Real.sqrt (∫ ω, B ω ^ 2 ∂μ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_abs (∫ ω, A ω * B ω ∂μ), abs_nonneg (∫ ω, A ω * B ω ∂μ)]
  have hvar_le (r : Ω → ℝ) (hr : MemLp r 2 μ) :
      Real.sqrt (∫ ω, (r ω - ∫ ω', r ω' ∂μ) ^ 2 ∂μ) ≤ Real.sqrt (∫ ω, r ω ^ 2 ∂μ) := by
    apply Real.sqrt_le_sqrt
    have hr1 : Integrable r μ := hr.integrable one_le_two
    have hr2 : Integrable (fun ω => r ω ^ 2) μ := hr.integrable_sq
    let m := ∫ ω', r ω' ∂μ
    have hexp : (fun ω => (r ω - m) ^ 2) = fun ω => r ω ^ 2 - (2 * m) * r ω + m ^ 2 := by
      funext ω; ring
    have hsub1 : Integrable (fun ω => r ω ^ 2 - (2 * m) * r ω) μ :=
      hr2.sub (hr1.const_mul (2 * m))
    rw [hexp, integral_add hsub1 (integrable_const (m ^ 2)),
      integral_sub hr2 (hr1.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ ω, r ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 ≤ ∫ ω, r ω ^ 2 ∂μ
    nlinarith [sq_nonneg m]
  have hdiff : exactCenteredCov μ (fun ω => X ω + c₁ + r₁ ω) (fun ω => Y ω + c₂ + r₂ ω) -
      exactCenteredCov μ X Y =
      (∫ ω, Xc ω * r₂c ω ∂μ) + (∫ ω, r₁c ω * Yc ω ∂μ) + (∫ ω, r₁c ω * r₂c ω ∂μ) := by
    unfold exactCenteredCov
    have hint1 : Integrable (fun ω => ((X ω + c₁ + r₁ ω) - ∫ ω', (X ω' + c₁ + r₁ ω') ∂μ) *
        ((Y ω + c₂ + r₂ ω) - ∫ ω', (Y ω' + c₂ + r₂ ω') ∂μ)) μ :=
      ((hX.add (memLp_const c₁)).add hr₁ |>.sub (memLp_const _)).integrable_mul
        ((hY.add (memLp_const c₂)).add hr₂ |>.sub (memLp_const _))
    have hint2 : Integrable (fun ω => Xc ω * Yc ω) μ := hXc.integrable_mul hYc
    rw [← integral_sub hint1 hint2]
    simp_rw [hpt]
    have hXr2 : Integrable (fun ω => Xc ω * r₂c ω) μ := hXc.integrable_mul hr₂c
    have hr1Y : Integrable (fun ω => r₁c ω * Yc ω) μ := hr₁c.integrable_mul hYc
    have hr12 : Integrable (fun ω => r₁c ω * r₂c ω) μ := hr₁c.integrable_mul hr₂c
    have h12 : Integrable (fun ω => Xc ω * r₂c ω + r₁c ω * Yc ω) μ := hXr2.add hr1Y
    rw [integral_add h12 hr12, integral_add hXr2 hr1Y]
  rw [hdiff]
  calc |(∫ ω, Xc ω * r₂c ω ∂μ) + (∫ ω, r₁c ω * Yc ω ∂μ) + (∫ ω, r₁c ω * r₂c ω ∂μ)|
      ≤ |∫ ω, Xc ω * r₂c ω ∂μ| + |∫ ω, r₁c ω * Yc ω ∂μ| + |∫ ω, r₁c ω * r₂c ω ∂μ| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Real.sqrt (∫ ω, Xc ω ^ 2 ∂μ) * Real.sqrt (∫ ω, r₂c ω ^ 2 ∂μ) +
        Real.sqrt (∫ ω, r₁c ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Yc ω ^ 2 ∂μ) +
        Real.sqrt (∫ ω, r₁c ω ^ 2 ∂μ) * Real.sqrt (∫ ω, r₂c ω ^ 2 ∂μ) :=
        add_le_add (add_le_add (hcs Xc r₂c hXc hr₂c) (hcs r₁c Yc hr₁c hYc)) (hcs r₁c r₂c hr₁c hr₂c)
    _ ≤ Real.sqrt (∫ ω, Xc ω ^ 2 ∂μ) * Real.sqrt (∫ ω, r₂ ω ^ 2 ∂μ) +
        Real.sqrt (∫ ω, r₁ ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Yc ω ^ 2 ∂μ) +
        Real.sqrt (∫ ω, r₁ ω ^ 2 ∂μ) * Real.sqrt (∫ ω, r₂ ω ^ 2 ∂μ) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_left (hvar_le r₂ hr₂) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right (hvar_le r₁ hr₁) (Real.sqrt_nonneg _)))
          (mul_le_mul (hvar_le r₁ hr₁) (hvar_le r₂ hr₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end TraceWordsAndCovariances

section DarkKineticAndPopulation

/-- Continuous-time Markov generator matrix of `bohrSimpleTransitionRate`. -/
def bohrGeneratorMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) : Matrix I I ℝ :=
  fun i j =>
    (if i = j then -(∑ k : I, if k = i then 0 else bohrSimpleTransitionRate E O g Ω i k)
      else bohrSimpleTransitionRate E O g Ω i j)

/-- Action `(L f)(i) = ∑_j R(i, j) (f(j) - f(i))` of the Markov generator on an energy test `f`. -/
def bohrGeneratorAction {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (f : I → ℝ) (i : I) : ℝ :=
  ∑ j : I, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)

private theorem bohrGeneratorMatrix_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω : ℝ) (f : I → ℝ) (i : I) :
    (bohrGeneratorMatrix E O g Ω *ᵥ f) i = bohrGeneratorAction E O g Ω f i := by
  rw [Matrix.mulVec, dotProduct, bohrGeneratorAction]
  have h1 : (∑ j : I, bohrGeneratorMatrix E O g Ω i j * f j) =
      (∑ j : I, if j = i then 0 else bohrSimpleTransitionRate E O g Ω i j * f j) -
      (∑ k : I, if k = i then 0 else bohrSimpleTransitionRate E O g Ω i k * f i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : bohrGeneratorMatrix E O g Ω i i * f i =
        -(∑ k : I, if k = i then 0 else bohrSimpleTransitionRate E O g Ω i k * f i) := by
      simp only [bohrGeneratorMatrix, if_true, neg_mul, Finset.sum_mul, ite_mul, zero_mul]
    rw [hdiag]
    have hoff : ∑ j ∈ univ.erase i, bohrGeneratorMatrix E O g Ω i j * f j =
        ∑ j : I, if j = i then 0 else bohrSimpleTransitionRate E O g Ω i j * f j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [bohrGeneratorMatrix, hne, Ne.symm hne]
    rw [hoff]; ring
  rw [h1, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, mul_sub]

private theorem dark_transition_rate_eq_outside {D : ℕ} (E : Fin D → ℝ)
    (O : Matrix (Fin D) (Fin D) ℂ) (g Ω : ℝ) {i j : Fin D}
    (hi : ¬i.val < 2) (hj : ¬j.val < 2) :
    bohrSimpleTransitionRate (darkBohrEnergy E) (darkBohrCoupling O) g Ω i j =
      bohrSimpleTransitionRate E O g Ω i j := by
  simp [bohrSimpleTransitionRate, darkBohrEnergy, darkBohrCoupling, hi, hj]

private theorem dark_transition_rate_zero_on_P {D : ℕ} (E : Fin D → ℝ)
    (O : Matrix (Fin D) (Fin D) ℂ) (g Ω : ℝ) {i j : Fin D}
    (h : i.val < 2 ∨ j.val < 2) :
    bohrSimpleTransitionRate (darkBohrEnergy E) (darkBohrCoupling O) g Ω i j = 0 := by
  have h1 : j.val < 2 ∨ i.val < 2 := h.symm
  simp [bohrSimpleTransitionRate, darkBohrCoupling, h1]

private theorem bohr_transition_nonneg' {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) (i j : I) :
    0 ≤ bohrSimpleTransitionRate E O g Ω i j := by
  unfold bohrSimpleTransitionRate emissionBath
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (le_max_right _ _)
    (add_nonneg hΩ (le_max_right _ _)))) (Complex.normSq_nonneg _)

/-- Exact manuscript row-averaged squared generator change for DARK (`app_g.tex:370-372`):
for any bounded energy test `|f(k)| ≤ F` and rate row/column bound `C`,
`(1/D) ∑_{i≥2} |(L_dark f - L f)(i)|² ≤ 4 F² C² (2 / D)` and the `P`-rows cost at most
another `4 F² C² (2 / D)`. -/
theorem dark_generator_row_sq_change_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (g : ℝ)
    {Ω C F : ℝ} (hΩ : 0 < Ω) (hC₀ : 0 ≤ C) (hF₀ : 0 ≤ F)
    (hrow : ∀ i, (∑ j, bohrSimpleTransitionRate E O g Ω i j) ≤ C)
    (hcol : ∀ j, (∑ i, bohrSimpleTransitionRate E O g Ω i j) ≤ C)
    (f : Fin D → ℝ) (hf : ∀ k, |f k| ≤ F) :
    let Pset : Finset (Fin D) := univ.filter (fun i : Fin D => i.val < 2)
    (1 / (D : ℝ)) * ∑ i ∈ univ.filter (fun i : Fin D => ¬i.val < 2),
        (bohrGeneratorAction (darkBohrEnergy E) (darkBohrCoupling O) g Ω f i -
          bohrGeneratorAction E O g Ω f i) ^ 2 ≤
      4 * F ^ 2 * C ^ 2 * ((Pset.card : ℝ) / D) ∧
    (1 / (D : ℝ)) * ∑ i ∈ Pset,
        (bohrGeneratorAction (darkBohrEnergy E) (darkBohrCoupling O) g Ω f i -
          bohrGeneratorAction E O g Ω f i) ^ 2 ≤
      4 * F ^ 2 * C ^ 2 * ((Pset.card : ℝ) / D) ∧
    Pset.card = 2 := by
  let Pset : Finset (Fin D) := univ.filter (fun i : Fin D => i.val < 2)
  have hPcard : Pset.card = 2 := by
    have hbi : Pset = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i; simp [Pset, Fin.ext_iff]; omega
    rw [hbi, Finset.card_pair]
    intro h; have := congrArg Fin.val h; norm_num at this
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  refine ⟨?_, ?_, hPcard⟩
  · -- Outside P: only transitions into P change
    have hpt (i : Fin D) (hi : i ∈ univ.filter (fun i : Fin D => ¬i.val < 2)) :
        (bohrGeneratorAction (darkBohrEnergy E) (darkBohrCoupling O) g Ω f i -
          bohrGeneratorAction E O g Ω f i) ^ 2 ≤
        4 * F ^ 2 * C * ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j := by
      have hi2 : ¬i.val < 2 := (Finset.mem_filter.mp hi).2
      have hdiff : bohrGeneratorAction (darkBohrEnergy E) (darkBohrCoupling O) g Ω f i -
          bohrGeneratorAction E O g Ω f i =
          -(∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)) := by
        unfold bohrGeneratorAction
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val < 2
        · rw [if_pos hj, dark_transition_rate_zero_on_P E O g Ω (Or.inr hj)]; ring
        · rw [if_neg hj, dark_transition_rate_eq_outside E O g Ω hi2 hj]; ring
      rw [hdiff, neg_sq]
      have habs : |∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)| ≤
          (2 * F) * ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j := by
        rw [Finset.mul_sum]
        calc |∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)|
            ≤ ∑ j ∈ Pset, |bohrSimpleTransitionRate E O g Ω i j * (f j - f i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Pset, (2 * F) * bohrSimpleTransitionRate E O g Ω i j := by
              apply Finset.sum_le_sum
              intro j _
              have hr := bohr_transition_nonneg' E O g hΩ.le i j
              rw [abs_mul, abs_of_nonneg hr, mul_comm]
              have hfd : |f j - f i| ≤ 2 * F := by
                calc |f j - f i| ≤ |f j| + |f i| := abs_sub _ _
                  _ ≤ F + F := add_le_add (hf j) (hf i)
                  _ = 2 * F := by ring
              exact mul_le_mul_of_nonneg_right hfd hr
      have hsum_le_C : (∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j) ≤ C :=
        (Finset.sum_le_univ_sum_of_nonneg fun j => bohr_transition_nonneg' E O g hΩ.le i j).trans (hrow i)
      have hsum_nn : 0 ≤ ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j :=
        Finset.sum_nonneg fun j _ => bohr_transition_nonneg' E O g hΩ.le i j
      calc (∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)) ^ 2
          = |∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)| ^ 2 := (sq_abs _).symm
        _ ≤ ((2 * F) * ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 4 * F ^ 2 * (∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j) *
            (∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j) := by ring
        _ ≤ 4 * F ^ 2 * C * ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_le_C (by positivity)) hsum_nn
    calc (1 / (D : ℝ)) * ∑ i ∈ univ.filter (fun i : Fin D => ¬i.val < 2), _
        ≤ (1 / (D : ℝ)) * ∑ i ∈ univ.filter (fun i : Fin D => ¬i.val < 2),
            (4 * F ^ 2 * C * ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ ≤ (1 / (D : ℝ)) * ∑ i : Fin D,
            (4 * F ^ 2 * C * ∑ j ∈ Pset, bohrSimpleTransitionRate E O g Ω i j) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun i =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
                bohr_transition_nonneg' E O g hΩ.le i j))
            (by positivity)
      _ = (1 / (D : ℝ)) * (4 * F ^ 2 * C * ∑ j ∈ Pset, ∑ i : Fin D,
            bohrSimpleTransitionRate E O g Ω i j) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / (D : ℝ)) * (4 * F ^ 2 * C * ∑ _j ∈ Pset, C) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hcol j) (by positivity))
            (by positivity)
      _ = 4 * F ^ 2 * C ^ 2 * ((Pset.card : ℝ) / D) := by simp; ring
  · -- Inside P: L_dark f = 0 and |L f| ≤ 2 F C
    have hpt (i : Fin D) (hi : i ∈ Pset) :
        (bohrGeneratorAction (darkBohrEnergy E) (darkBohrCoupling O) g Ω f i -
          bohrGeneratorAction E O g Ω f i) ^ 2 ≤ 4 * F ^ 2 * C ^ 2 := by
      have hi2 : i.val < 2 := (Finset.mem_filter.mp hi).2
      have hdark0 : bohrGeneratorAction (darkBohrEnergy E) (darkBohrCoupling O) g Ω f i = 0 := by
        unfold bohrGeneratorAction
        apply Finset.sum_eq_zero
        intro j _
        rw [dark_transition_rate_zero_on_P E O g Ω (Or.inl hi2), zero_mul]
      rw [hdark0, zero_sub, neg_sq]
      have habs : |bohrGeneratorAction E O g Ω f i| ≤ 2 * F * C := by
        unfold bohrGeneratorAction
        calc |∑ j : Fin D, bohrSimpleTransitionRate E O g Ω i j * (f j - f i)|
            ≤ ∑ j : Fin D, |bohrSimpleTransitionRate E O g Ω i j * (f j - f i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin D, (2 * F) * bohrSimpleTransitionRate E O g Ω i j := by
              apply Finset.sum_le_sum
              intro j _
              have hr := bohr_transition_nonneg' E O g hΩ.le i j
              rw [abs_mul, abs_of_nonneg hr, mul_comm]
              have hfd : |f j - f i| ≤ 2 * F := by
                calc |f j - f i| ≤ |f j| + |f i| := abs_sub _ _
                  _ ≤ F + F := add_le_add (hf j) (hf i)
                  _ = 2 * F := by ring
              exact mul_le_mul_of_nonneg_right hfd hr
          _ = (2 * F) * ∑ j : Fin D, bohrSimpleTransitionRate E O g Ω i j :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * F) * C := mul_le_mul_of_nonneg_left (hrow i) (by positivity)
      calc bohrGeneratorAction E O g Ω f i ^ 2
          = |bohrGeneratorAction E O g Ω f i| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * F * C) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 4 * F ^ 2 * C ^ 2 := by ring
    calc (1 / (D : ℝ)) * ∑ i ∈ Pset, _
        ≤ (1 / (D : ℝ)) * ∑ _i ∈ Pset, (4 * F ^ 2 * C ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = 4 * F ^ 2 * C ^ 2 * ((Pset.card : ℝ) / D) := by simp; ring

/-- Exact integral representation `emissionTickFactor δ r = ∫ s in 0..δ, exp(-s r)`. -/
private theorem emissionTickFactor_eq_integral {δ r : ℝ} (hr : 0 ≤ r) :
    emissionTickFactor δ r = ∫ s in (0 : ℝ)..δ, Real.exp (-(r * s)) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [emissionTickFactor]
  · rw [emissionTickFactor, if_pos hpos]
    have hderiv (s : ℝ) :
        HasDerivAt (fun x : ℝ => -Real.exp (-(r * x)) / r) (Real.exp (-(r * s))) s := by
      have h1 : HasDerivAt (fun x : ℝ => -(r * x)) (-r) s := by
        simpa using (hasDerivAt_id s).const_mul r |>.neg
      have h2 := h1.exp.neg.div_const r
      convert h2 using 1
      field_simp [hpos.ne']
    have hcont : Continuous (fun s : ℝ => Real.exp (-(r * s))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    rw [mul_comm r δ]
    ring

private theorem emissionTickFactor_antitone {δ r₁ r₂ : ℝ} (hδ : 0 ≤ δ)
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    emissionTickFactor δ r₂ ≤ emissionTickFactor δ r₁ := by
  rw [emissionTickFactor_eq_integral hr₁, emissionTickFactor_eq_integral (hr₁.trans h12)]
  apply intervalIntegral.integral_mono_on hδ
    ((by fun_prop : Continuous fun s => Real.exp (-(r₂ * s))).intervalIntegrable 0 δ)
    ((by fun_prop : Continuous fun s => Real.exp (-(r₁ * s))).intervalIntegrable 0 δ)
  intro s hs
  exact Real.exp_le_exp.mpr (by nlinarith [hs.1])

theorem bohrTickPopulation_row_sum {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (δ : ℝ) (i : I) :
    ∑ j : I, bohrTickPopulation E O g Ω δ i j = 1 := by
  unfold bohrTickPopulation
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← bohr_simple_rate_eq_transition_sum E O hΩ]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let r := bohrSimpleRate E O g Ω i
  by_cases hr : 0 < r
  · rw [emissionTickFactor, if_pos hr, div_mul_cancel₀ _ hr.ne']; ring
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    rw [show bohrSimpleRate E O g Ω i = 0 from hr0]; simp [emissionTickFactor]

/-- Discrete-tick population evolution under `bohrTickPopulation`. -/
def bohrTickLaw {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g Ω δ : ℝ) (prior : I → ℝ) : ℕ → I → ℝ
  | 0, j => prior j
  | n + 1, j => ∑ i, bohrTickLaw E O g Ω δ prior n i * bohrTickPopulation E O g Ω δ i j

theorem bohrTickLaw_sum {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (δ : ℝ)
    (prior : I → ℝ) (n : ℕ) :
    ∑ j, bohrTickLaw E O g Ω δ prior n j = ∑ j, prior j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bohrTickLaw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, bohrTickPopulation_row_sum E O g hΩ δ, mul_one]
    exact ih

theorem bohr_before_first_visit_conservation {I : Type*} [Fintype I] [DecidableEq I]
    (E : I → ℝ) (O : Matrix I I ℂ) (g : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (δ : ℝ)
    (bad : Finset I) (prior : I → ℝ) (n : ℕ) :
    (∑ j, bohrBeforeFirstVisit E O g Ω δ bad prior n j) +
      bohrFirstVisitWeight E O g Ω δ bad prior n = ∑ j, prior j := by
  have hpart (f : I → ℝ) :
      (∑ j, if j ∈ bad then 0 else f j) + (∑ j ∈ bad, f j) = ∑ j, f j := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ bad) f]
    rw [add_comm (∑ j ∈ univ.filter (fun j => j ∈ bad), f j)]
    congr 1
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _; by_cases hj : j ∈ bad <;> simp [hj]
    · simp [Finset.filter_mem_eq_inter]
  induction n with
  | zero =>
    simp only [bohrBeforeFirstVisit, bohrFirstVisitWeight, Finset.range_zero, Finset.sum_empty,
      add_zero]
    exact hpart prior
  | succ n ih =>
    unfold bohrFirstVisitWeight at ih ⊢
    rw [Finset.sum_range_succ, ← add_assoc]
    have hstep : (∑ j, bohrBeforeFirstVisit E O g Ω δ bad prior (n + 1) j) +
        (∑ j ∈ bad, ∑ i, bohrBeforeFirstVisit E O g Ω δ bad prior n i *
          bohrTickPopulation E O g Ω δ i j) =
        ∑ j, bohrBeforeFirstVisit E O g Ω δ bad prior n j := by
      let W := bohrBeforeFirstVisit E O g Ω δ bad prior n
      have h1 : (∑ j, bohrBeforeFirstVisit E O g Ω δ bad prior (n + 1) j) +
          (∑ j ∈ bad, ∑ i, W i * bohrTickPopulation E O g Ω δ i j) =
          ∑ j : I, ∑ i : I, W i * bohrTickPopulation E O g Ω δ i j :=
        hpart (fun j => ∑ i, W i * bohrTickPopulation E O g Ω δ i j)
      rw [h1, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, bohrTickPopulation_row_sum E O g hΩ δ, mul_one]
      rfl
    linarith

/-- Exact fixed-horizon `L¹` population agreement between DARK and the original source
(`app_g.tex:372-374`), proved via entrywise domination outside `P = {0, 1}` and
`bohr_first_visit_bound`: bounded by `4 P (1 + C T e^{TC})` (`O(1/D)` for `P = O(1/D)`). -/
theorem dark_tick_population_l1_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (g : ℝ)
    {Ω δ P T : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T) :
    let C := g ^ 2 * ‖O‖ ^ 2
    ∑ j : Fin D, |bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N j -
        bohrTickLaw E O g Ω δ prior N j| ≤
      4 * P * (1 + C * T * Real.exp (T * C)) := by
  dsimp only
  let Pset : Finset (Fin D) := univ.filter (fun i : Fin D => i.val < 2)
  have hPcard : Pset.card = 2 := by
    have hbi : Pset = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i; simp [Pset, Fin.ext_iff]; omega
    rw [hbi, Finset.card_pair]
    intro h; have := congrArg Fin.val h; norm_num at this
  have hdom_step (i j : Fin D) (hi : i ∉ Pset) (hj : j ∉ Pset) :
      bohrTickPopulation E O g Ω δ i j ≤
        bohrTickPopulation (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ i j := by
    have hi2 : ¬i.val < 2 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hj2 : ¬j.val < 2 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hrate_le : bohrSimpleRate (darkBohrEnergy E) (darkBohrCoupling O) g Ω i ≤
        bohrSimpleRate E O g Ω i := by
      rw [bohr_simple_rate_eq_transition_sum _ _ hΩ, bohr_simple_rate_eq_transition_sum _ _ hΩ]
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k.val < 2
      · rw [dark_transition_rate_zero_on_P E O g Ω (Or.inr hk)]
        exact bohr_transition_nonneg' E O g hΩ.le i k
      · rw [dark_transition_rate_eq_outside E O g Ω hi2 hk]
    have hr_nn : 0 ≤ bohrSimpleRate (darkBohrEnergy E) (darkBohrCoupling O) g Ω i :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    unfold bohrTickPopulation
    apply add_le_add
    · split_ifs
      · exact Real.exp_le_exp.mpr (by nlinarith)
      · exact le_rfl
    · rw [dark_transition_rate_eq_outside E O g Ω hi2 hj2]
      exact mul_le_mul_of_nonneg_right
        (emissionTickFactor_antitone hδ hr_nn hrate_le)
        (bohr_transition_nonneg' E O g hΩ.le i j)
  have htick_nn (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
      0 ≤ bohrTickPopulation E' O' g Ω δ i j := by
    unfold bohrTickPopulation
    have hr : 0 ≤ bohrSimpleRate E' O' g Ω i :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hF : 0 ≤ emissionTickFactor δ (bohrSimpleRate E' O' g Ω i) :=
      (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hr).1
    have htr := bohr_transition_nonneg' E' O' g hΩ.le i j
    split_ifs <;> positivity
  have hlaw_nn (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) (j : Fin D) :
      0 ≤ bohrTickLaw E' O' g Ω δ prior n j := by
    induction n generalizing j with
    | zero => exact (hprior j).1
    | succ n ih =>
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (htick_nn E' O' i j)
  -- Killed chain W n j is bounded above by BOTH bohrTickLaw orig and bohrTickLaw dark
  have hW_le (n : ℕ) (j : Fin D) :
      0 ≤ bohrBeforeFirstVisit E O g Ω δ Pset prior n j ∧
      bohrBeforeFirstVisit E O g Ω δ Pset prior n j ≤ bohrTickLaw E O g Ω δ prior n j ∧
      bohrBeforeFirstVisit E O g Ω δ Pset prior n j ≤
        bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior n j := by
    induction n generalizing j with
    | zero =>
      simp only [bohrBeforeFirstVisit, bohrTickLaw]
      split_ifs
      · exact ⟨le_rfl, (hprior j).1, (hprior j).1⟩
      · exact ⟨(hprior j).1, le_rfl, le_rfl⟩
    | succ n ih =>
      rw [bohrBeforeFirstVisit]
      split_ifs with hj
      · exact ⟨le_rfl, hlaw_nn E O (n + 1) j, hlaw_nn _ _ (n + 1) j⟩
      · refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (ih i).1 (htick_nn E O i j), ?_, ?_⟩
        · exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (ih i).2.1 (htick_nn E O i j)
        · apply Finset.sum_le_sum
          intro i _
          by_cases hi : i ∈ Pset
          · have hzero : bohrBeforeFirstVisit E O g Ω δ Pset prior n i = 0 := by
              cases n <;> simp [bohrBeforeFirstVisit, hi]
            rw [hzero, zero_mul]
            exact mul_nonneg (hlaw_nn _ _ n i) (htick_nn _ _ i j)
          · exact mul_le_mul (ih i).2.2 (hdom_step i j hi hj) (htick_nn E O i j)
              (hlaw_nn _ _ n i)
  have hl1_le : ∑ j : Fin D, |bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N j -
        bohrTickLaw E O g Ω δ prior N j| ≤
      2 * bohrFirstVisitWeight E O g Ω δ Pset prior N := by
    have hpt (j : Fin D) :
        |bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N j -
          bohrTickLaw E O g Ω δ prior N j| ≤
        (bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N j -
          bohrBeforeFirstVisit E O g Ω δ Pset prior N j) +
        (bohrTickLaw E O g Ω δ prior N j -
          bohrBeforeFirstVisit E O g Ω δ Pset prior N j) := by
      have h1 := (hW_le N j).2.1
      have h2 := (hW_le N j).2.2
      rw [abs_le]; constructor <;> linarith
    calc ∑ j : Fin D, _
        ≤ ∑ j : Fin D, ((bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N j -
              bohrBeforeFirstVisit E O g Ω δ Pset prior N j) +
            (bohrTickLaw E O g Ω δ prior N j -
              bohrBeforeFirstVisit E O g Ω δ Pset prior N j)) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j, bohrTickLaw (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ prior N j) +
          (∑ j, bohrTickLaw E O g Ω δ prior N j) -
          2 * (∑ j, bohrBeforeFirstVisit E O g Ω δ Pset prior N j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      _ = 2 * bohrFirstVisitWeight E O g Ω δ Pset prior N := by
          rw [bohrTickLaw_sum _ _ g hΩ δ prior N, bohrTickLaw_sum E O g hΩ δ prior N]
          have hcons := bohr_before_first_visit_conservation E O g hΩ δ Pset prior N
          linarith
  have hfv := bohr_first_visit_bound E O g hΩ.le hδ (by positivity : 0 ≤ g ^ 2 * ‖O‖ ^ 2) hP
    Pset prior hprior (bohr_rate_column_operator_bound E O g hΩ) N hT
  calc ∑ j : Fin D, _
      ≤ 2 * bohrFirstVisitWeight E O g Ω δ Pset prior N := hl1_le
    _ ≤ 2 * ((Pset.card : ℝ) * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hfv (by norm_num)
    _ = 4 * P * (1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2))) := by
        rw [hPcard]; norm_num; ring

/-- Enlarging any bad sector `bad` (containing any zero-energy level) to `bad ∪ {0, 1}` for
DARK increases its cardinality by at most `2` and preserves the exact quantum first-visit
bound (`app_g.tex:372-374`). -/
theorem dark_quantum_first_visit_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ)
    {g Ω δ P T : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (bad : Finset (Fin D)) (hs : ∀ i ∉ bad, ∀ j, E j = E i → j = i)
    (hE_ne0 : ∀ i ∉ bad, E i ≠ 0)
    (prior : Fin D → ℝ) (hprior : ∀ i, 0 ≤ prior i ∧ prior i ≤ P)
    (N : ℕ) (hT : (N : ℝ) * δ ≤ T) :
    let Pset : Finset (Fin D) := univ.filter (fun i : Fin D => i.val < 2)
    let bad' := bad ∪ Pset
    let C := g ^ 2 * ‖O‖ ^ 2
    bad'.card ≤ bad.card + 2 ∧
    bohrQuantumFirstVisitWeight (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ bad' prior N ≤
      ((bad.card + 2 : ℕ) : ℝ) * P * (1 + C * T * Real.exp (T * C)) := by
  let Pset : Finset (Fin D) := univ.filter (fun i : Fin D => i.val < 2)
  let bad' := bad ∪ Pset
  have hPcard : Pset.card = 2 := by
    have hbi : Pset = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i; simp [Pset, Fin.ext_iff]; omega
    rw [hbi, Finset.card_pair]
    intro h; have := congrArg Fin.val h; norm_num at this
  have hcard : bad'.card ≤ bad.card + 2 :=
    (Finset.card_union_le bad Pset).trans (by omega)
  have hs' : ∀ i ∉ bad', ∀ j, darkBohrEnergy E j = darkBohrEnergy E i → j = i := by
    intro i hi j heq
    have hi_bad : i ∉ bad := fun h => hi (Finset.mem_union_left _ h)
    have hi_P : ¬i.val < 2 := fun h => hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    by_cases hj_P : j.val < 2
    · simp only [darkBohrEnergy, if_pos hj_P, if_neg hi_P] at heq
      exact False.elim (hE_ne0 i hi_bad heq.symm)
    · simp only [darkBohrEnergy, if_neg hj_P, if_neg hi_P] at heq
      exact hs i hi_bad j heq
  refine ⟨hcard, ?_⟩
  have hq := bohr_quantum_first_visit_bound (darkBohrEnergy E) (darkBohrCoupling O) (g := g) hΩ hδ hP
    bad' hs' prior hprior N hT
  have hC_le : g ^ 2 * ‖darkBohrCoupling O‖ ^ 2 ≤ g ^ 2 * ‖O‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (darkBohrCoupling_norm_le O) 2) (sq_nonneg g)
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg N) hδ).trans hT
  have hmono : 1 + g ^ 2 * ‖darkBohrCoupling O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖darkBohrCoupling O‖ ^ 2)) ≤
      1 + g ^ 2 * ‖O‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O‖ ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hC_le hT_nn
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC_le hT_nn)
    have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by positivity) hT_nn)
    linarith
  calc bohrQuantumFirstVisitWeight (darkBohrEnergy E) (darkBohrCoupling O) g Ω δ bad' prior N
      ≤ (bad'.card : ℝ) * P * _ := hq
    _ ≤ ((bad.card + 2 : ℕ) : ℝ) * P * _ := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hP
        · exact hmono
        · positivity
        · positivity

end DarkKineticAndPopulation

section PlusKineticAndDuhamel

private theorem emissionBath_lipschitz {Ω : ℝ} (hΩ : 0 < Ω) (x y : ℝ) :
    |emissionBath Ω x - emissionBath Ω y| ≤ |x - y| / Ω := by
  let a := max x 0
  let b := max y 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hden_a : 0 < Ω + a := by linarith
  have hden_b : 0 < Ω + b := by linarith
  have hsub : emissionBath Ω x - emissionBath Ω y = Ω * (a - b) / ((Ω + a) * (Ω + b)) := by
    unfold emissionBath
    change a / (Ω + a) - b / (Ω + b) = _
    field_simp [hden_a.ne', hden_b.ne']; ring
  rw [hsub, abs_div, abs_mul, abs_of_pos hΩ, abs_of_pos (mul_pos hden_a hden_b)]
  have hab : |a - b| ≤ |x - y| := by
    dsimp [a, b]
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · simp only [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      rw [abs_of_nonpos (by linarith)]; linarith
    · simp only [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp [max_eq_left hx, max_eq_left hy]
  have hden_ge : Ω * Ω ≤ (Ω + a) * (Ω + b) := by nlinarith
  calc Ω * |a - b| / ((Ω + a) * (Ω + b))
      ≤ Ω * |x - y| / (Ω * Ω) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hab hΩ.le) (by positivity) hden_ge
    _ = |x - y| / Ω := by field_simp [hΩ.ne']

/-- Exact `O(D⁻³)` row-sum and column-sum transition-rate perturbation bound for PLUS vs DARK
(`app_g.tex:376-377`). -/
theorem plus_transition_rate_row_col_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω ξ : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2) :
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Rd := bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω
    let Rp := bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    (∀ i, ∑ j, |Rp i j - Rd i j| ≤ err) ∧ (∀ j, ∑ i, |Rp i j - Rd i j| ≤ err) := by
  dsimp only
  let α := selectedBohrCouplingScale q
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  let Rd := bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω
  let Rp := bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω
  let c := plusBohrEpsilon D / Real.sqrt ((D : ℝ) - 1)
  have hD' : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have heps : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hEdiff (i j : Fin D) :
      |(plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) -
          (darkBohrEnergy E i - darkBohrEnergy E j)| ≤
        (1 / (2 * Φ)) * plusBohrEpsilon D := by
    have hsub : (plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) -
        (darkBohrEnergy E i - darkBohrEnergy E j) =
        (1 / (4 * Φ)) * plusBohrEpsilon D * ξ * (((i.val : ℝ) - (j.val : ℝ)) / D) := by
      simp [plusBohrEnergy]; ring
    rw [hsub, abs_mul, abs_mul, abs_mul]
    have h1 : |1 / (4 * Φ)| = 1 / (4 * Φ) := abs_of_pos (by positivity)
    have h2 : |plusBohrEpsilon D| = plusBohrEpsilon D := abs_of_nonneg heps
    have h3 : |ξ| ≤ 2 := by rw [abs_of_nonneg (zero_le_one.trans hξ.1)]; exact hξ.2
    have h4 : |((i.val : ℝ) - (j.val : ℝ)) / D| ≤ 1 := by
      rw [abs_div, abs_of_pos hD', div_le_one hD', abs_le]
      have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      have hiD : (i.val : ℝ) ≤ D := by exact_mod_cast i.isLt.le
      have hjD : (j.val : ℝ) ≤ D := by exact_mod_cast j.isLt.le
      constructor <;> linarith
    rw [h1, h2]
    calc 1 / (4 * Φ) * plusBohrEpsilon D * |ξ| * |((i.val : ℝ) - (j.val : ℝ)) / D|
        ≤ 1 / (4 * Φ) * plusBohrEpsilon D * 2 * 1 := by
          have ha := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (4 * Φ) * plusBohrEpsilon D)
          exact mul_le_mul ha h4 (abs_nonneg _) (by positivity)
      _ = (1 / (2 * Φ)) * plusBohrEpsilon D := by ring
  have hbath_le (x : ℝ) : emissionBath Ω x ≤ 1 := by
    unfold emissionBath
    exact (div_le_one (add_pos_of_pos_of_nonneg hΩ (le_max_right _ _))).mpr (by linarith)
  have hbath_nn (x : ℝ) : 0 ≤ emissionBath Ω x := by
    unfold emissionBath
    exact div_nonneg (le_max_right _ _) (add_nonneg hΩ.le (le_max_right _ _))
  -- Entrywise bound on |Rp i j - Rd i j|
  have hentry (i j : Fin D) :
      |Rp i j - Rd i j| ≤
        g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * Complex.normSq (Od j i) +
        (if (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0) then
          g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)) else 0) := by
    by_cases h0 : (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0)
    · -- On the star support of ΔO: Od j i = 0, so Rd i j = 0
      have hOd0 : Od j i = 0 := by
        have hlt : j.val < 2 ∨ i.val < 2 := by omega
        simp [Od, selectedBohrCoupling, darkBohrCoupling, hlt]
      have hRd0 : Rd i j = 0 := by simp [Rd, bohrSimpleTransitionRate, hOd0]
      have hOp_val : Op j i = ((α * c : ℝ) : ℂ) := by
        have hlt : j.val < 2 ∨ i.val < 2 := by omega
        simp [Op, selectedBohrCoupling, plusBohrCoupling, darkBohrCoupling, hlt, h0, α, c]
      have hRp_nn : 0 ≤ Rp i j := bohr_transition_nonneg' _ _ g hΩ.le i j
      rw [hRd0, sub_zero, abs_of_nonneg hRp_nn, hOd0, Complex.normSq_zero, mul_zero, zero_add,
        if_pos h0]
      unfold Rp bohrSimpleTransitionRate
      rw [hOp_val, Complex.normSq_ofReal, ← pow_two, mul_pow]
      have hc2 : c ^ 2 = plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1) := by
        dsimp [c]; rw [div_pow, Real.sq_sqrt hD1.le]
      rw [hc2]
      calc g ^ 2 * emissionBath Ω (plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) *
            (α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)))
          ≤ g ^ 2 * 1 * (α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbath_le _) (sq_nonneg g)) (by positivity)
        _ = g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)) := by ring
    · -- Off the star support: Op j i = Od j i!
      have hOp_eq : Op j i = Od j i := by
        simp [Op, Od, selectedBohrCoupling, plusBohrCoupling, h0]
      rw [if_neg h0, add_zero]
      unfold Rp Rd bohrSimpleTransitionRate
      rw [hOp_eq]
      have hfac : g ^ 2 * emissionBath Ω (plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) *
            Complex.normSq (Od j i) -
          g ^ 2 * emissionBath Ω (darkBohrEnergy E i - darkBohrEnergy E j) *
            Complex.normSq (Od j i) =
          g ^ 2 * (emissionBath Ω (plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) -
            emissionBath Ω (darkBohrEnergy E i - darkBohrEnergy E j)) *
            Complex.normSq (Od j i) := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g),
        abs_of_nonneg (Complex.normSq_nonneg _)]
      have hlip : |emissionBath Ω (plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) -
          emissionBath Ω (darkBohrEnergy E i - darkBohrEnergy E j)| ≤
          (1 / (2 * Φ * Ω)) * plusBohrEpsilon D := by
        calc _ ≤ |(plusBohrEnergy E Φ ξ i - plusBohrEnergy E Φ ξ j) -
              (darkBohrEnergy E i - darkBohrEnergy E j)| / Ω := emissionBath_lipschitz hΩ _ _
          _ ≤ ((1 / (2 * Φ)) * plusBohrEpsilon D) / Ω :=
              div_le_div_of_nonneg_right (hEdiff i j) hΩ.le
          _ = (1 / (2 * Φ * Ω)) * plusBohrEpsilon D := by ring
      calc g ^ 2 * _ * Complex.normSq (Od j i)
          ≤ g ^ 2 * ((1 / (2 * Φ * Ω)) * plusBohrEpsilon D) * Complex.normSq (Od j i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlip (sq_nonneg g))
              (Complex.normSq_nonneg _)
        _ = g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * Complex.normSq (Od j i) := by ring
  -- Helper: row and column L² normSq bounds from ‖Od‖²
  have hcol_normSq (i : Fin D) : (∑ j : Fin D, Complex.normSq (Od j i)) ≤ ‖Od‖ ^ 2 := by
    let b : EuclideanSpace ℂ (Fin D) := EuclideanSpace.basisFun (Fin D) ℂ i
    have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun (Fin D) ℂ).orthonormal.norm_eq_one i
    have hmul := Matrix.l2_opNorm_mulVec Od b
    have hfun : (b : Fin D → ℂ) = Pi.single i 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]
    rw [hb, mul_one, hfun, Matrix.mulVec_single_one] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [EuclideanSpace.equiv, Complex.normSq_eq_norm_sq] using hsq
  have hrow_normSq (j : Fin D) : (∑ i : Fin D, Complex.normSq (Od j i)) ≤ ‖Od‖ ^ 2 := by
    let b : EuclideanSpace ℂ (Fin D) := EuclideanSpace.basisFun (Fin D) ℂ j
    have hb : ‖b‖ = 1 := (EuclideanSpace.basisFun (Fin D) ℂ).orthonormal.norm_eq_one j
    have hmul := Matrix.l2_opNorm_mulVec Odᴴ b
    have hfun : (b : Fin D → ℂ) = Pi.single j 1 := by
      ext k; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, Pi.single_apply]
    rw [hb, mul_one, Matrix.l2_opNorm_conjTranspose, hfun, Matrix.mulVec_single_one] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [EuclideanSpace.equiv, Matrix.conjTranspose_apply, norm_star, Complex.normSq_eq_norm_sq]
      using hsq
  have hstar_sum (k : Fin D) :
      (∑ m : Fin D, if (m.val = 0 ∧ k.val ≠ 0) ∨ (k.val = 0 ∧ m.val ≠ 0) then
        g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)) else 0) ≤
      g ^ 2 * α ^ 2 * plusBohrEpsilon D ^ 2 := by
    let val := g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1))
    have hval_nn : 0 ≤ val := by dsimp [val]; positivity
    have hcount : ((univ.filter fun m : Fin D =>
        (m.val = 0 ∧ k.val ≠ 0) ∨ (k.val = 0 ∧ m.val ≠ 0)).card : ℝ) ≤ (D : ℝ) - 1 := by
      by_cases hk : k.val = 0
      · have hfilt : univ.filter (fun m : Fin D =>
            (m.val = 0 ∧ k.val ≠ 0) ∨ (k.val = 0 ∧ m.val ≠ 0)) = univ.erase ⟨0, by omega⟩ := by
          ext m; simp [hk, Fin.ext_iff]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have : 1 ≤ D := by omega
        simpa using (Nat.cast_sub this : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - ((1 : ℕ) : ℝ)).le
      · have hfilt : univ.filter (fun m : Fin D =>
            (m.val = 0 ∧ k.val ≠ 0) ∨ (k.val = 0 ∧ m.val ≠ 0)) = {⟨0, by omega⟩} := by
          ext m; simp [hk, Fin.ext_iff]
        rw [hfilt, Finset.card_singleton]; norm_num
        have : (2 : ℝ) ≤ D := by exact_mod_cast hD
        linarith
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc ((univ.filter _).card : ℝ) * val
        ≤ ((D : ℝ) - 1) * val := mul_le_mul_of_nonneg_right hcount hval_nn
      _ = g ^ 2 * α ^ 2 * plusBohrEpsilon D ^ 2 := by
          dsimp [val]; field_simp [hD1.ne']
  constructor
  · intro i
    calc ∑ j, |Rp i j - Rd i j|
        ≤ ∑ j, (g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * Complex.normSq (Od j i) +
            (if (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0) then
              g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)) else 0)) :=
          Finset.sum_le_sum fun j _ => hentry i j
      _ = g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * (∑ j, Complex.normSq (Od j i)) + _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * ‖Od‖ ^ 2 +
            g ^ 2 * α ^ 2 * plusBohrEpsilon D ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hcol_normSq i) (by positivity)) (hstar_sum i)
      _ = _ := by ring
  · intro j
    calc ∑ i, |Rp i j - Rd i j|
        ≤ ∑ i, (g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * Complex.normSq (Od j i) +
            (if (j.val = 0 ∧ i.val ≠ 0) ∨ (i.val = 0 ∧ j.val ≠ 0) then
              g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)) else 0)) :=
          Finset.sum_le_sum fun i _ => hentry i j
      _ = g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * (∑ i : Fin D, Complex.normSq (Od j i)) +
            ∑ i : Fin D, (if (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) then
              g ^ 2 * α ^ 2 * (plusBohrEpsilon D ^ 2 / ((D : ℝ) - 1)) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro i _
          exact if_congr or_comm rfl rfl
      _ ≤ g ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D * ‖Od‖ ^ 2 +
            g ^ 2 * α ^ 2 * plusBohrEpsilon D ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hrow_normSq j) (by positivity)) (hstar_sum j)
      _ = _ := by ring

/-- Exact stochasticity of the continuous-time Markov semigroup `exp (t • L)` for any
Markov generator `L` (nonnegative off-diagonals and zero row sums) and `t ≥ 0`. -/
theorem markov_semigroup_stochastic {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (hoff : ∀ i j, i ≠ j → 0 ≤ L i j)
    (hrow : ∀ i, ∑ j, L i j = 0) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i j, 0 ≤ exp (t • L) i j) ∧ (∀ i, ∑ j, exp (t • L) i j = 1) := by
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let c : ℝ := ∑ i, ∑ j, |L i j|
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M : Matrix I I ℝ := L + c • 1
  have hM_nn (i j : I) : 0 ≤ M i j := by
    by_cases hij : i = j
    · subst hij
      simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hle : |L i i| ≤ c := by
        dsimp [c]
        have h1 : |L i i| ≤ ∑ j, |L i j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (L i j)) (Finset.mem_univ i)
        have h2 : (∑ j, |L i j|) ≤ ∑ k, ∑ j, |L k j| :=
          Finset.single_le_sum (f := fun k => ∑ j, |L k j|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      linarith [neg_abs_le (L i i)]
    · simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, add_zero]
      exact hoff i j hij
  have hpow_nn (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : I) :
      0 ≤ (A ^ k) i j := by
    induction k generalizing i j with
    | zero => by_cases h : i = j <;> simp [h]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  have htM_nn (i j : I) : 0 ≤ (t • M) i j := mul_nonneg ht (hM_nn i j)
  have hexpM_nn (i j : I) : 0 ≤ exp (t • M) i j := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (t • M) ^ k) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • M)
    have htsum : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (t • M) ^ k) i j =
        ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (t • M) ^ k) i j := by
      let evLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun A => A i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ev : Matrix I I ℝ →L[ℝ] ℝ :=
        { toLinearMap := evLin
          cont := LinearMap.continuous_of_finiteDimensional evLin }
      exact ev.map_tsum hsum
    rw [htsum]
    apply tsum_nonneg
    intro k
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hpow_nn _ htM_nn k i j)
  have hL_eq : t • L = t • M + (-(t * c)) • (1 : Matrix I I ℝ) := by
    ext i j; simp [M, smul_add]; ring
  have hcomm : Commute (t • M) ((-(t * c)) • (1 : Matrix I I ℝ)) :=
    Commute.smul_right (Commute.one_right _) _
  have hexp_split : exp (t • L) = Real.exp (-(t * c)) • exp (t • M) := by
    rw [hL_eq, NormedSpace.exp_add_of_commute hcomm]
    have h1 : exp ((-(t * c)) • (1 : Matrix I I ℝ)) = Real.exp (-(t * c)) • (1 : Matrix I I ℝ) := by
      let f : ℝ →ₐ[ℝ] Matrix I I ℝ := Algebra.ofId ℝ (Matrix I I ℝ)
      have hf_cont : Continuous f := LinearMap.continuous_of_finiteDimensional f.toLinearMap
      have hm := NormedSpace.map_exp f hf_cont (-(t * c))
      rw [← Real.exp_eq_exp_ℝ] at hm
      simpa [f, Algebra.algebraMap_eq_smul_one] using hm.symm
    rw [h1, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · intro i j
    rw [hexp_split, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le (hexpM_nn i j)
  · intro i
    have hpow_row (k : ℕ) (i : I) : ∑ j, ((t • L) ^ k) i j = if k = 0 then 1 else 0 := by
      induction k generalizing i with
      | zero => simp [Matrix.one_apply]
      | succ k ih =>
        simp_rw [pow_succ', Matrix.mul_apply]
        simp only [Nat.succ_ne_zero, if_false]
        rw [Finset.sum_comm]
        have hstep (l : I) : ∑ j, (t • L) i l * ((t • L) ^ k) l j =
            (t • L) i l * (if k = 0 then 1 else 0) := by
          rw [← Finset.mul_sum, ih l]
        simp_rw [hstep, ← Finset.sum_mul]
        have hrowL : ∑ l, (t • L) i l = 0 := by
          simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hrow i, mul_zero]
        rw [hrowL, zero_mul]
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (t • L) ^ k) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • L)
    let rowSumLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => ∑ j, A i j
        map_add' := fun _ _ => Finset.sum_add_distrib
        map_smul' := fun r A => by simp [Finset.mul_sum] }
    let rowSumCLM : Matrix I I ℝ →L[ℝ] ℝ :=
      { toLinearMap := rowSumLin
        cont := LinearMap.continuous_of_finiteDimensional rowSumLin }
    change rowSumCLM (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (t • L) ^ k) = 1
    rw [rowSumCLM.map_tsum hsum]
    have hterm (k : ℕ) : rowSumCLM ((k.factorial : ℝ)⁻¹ • (t • L) ^ k) = if k = 0 then 1 else 0 := by
      change ∑ j, ((k.factorial : ℝ)⁻¹ • (t • L) ^ k) i j = _
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hpow_row k i]
      cases k <;> simp
    simp_rw [hterm, tsum_ite_eq]

/-- Duhamel's semigroup perturbation bound for any two Markov generators `L₁, L₂` on `Fin D`
(`app_g.tex:377`): for `t ≥ 0` and row-sum norm `Δ ≥ ∑_j |L₁ i j - L₂ i j|`,
`∑_j |(exp (t • L₁) - exp (t • L₂)) i j| ≤ t * Δ`. -/
theorem markov_semigroup_duhamel_bound {I : Type*} [Fintype I] [DecidableEq I]
    (L₁ L₂ : Matrix I I ℝ)
    (hoff₁ : ∀ i j, i ≠ j → 0 ≤ L₁ i j) (hrow₁ : ∀ i, ∑ j, L₁ i j = 0)
    (hoff₂ : ∀ i j, i ≠ j → 0 ≤ L₂ i j) (hrow₂ : ∀ i, ∑ j, L₂ i j = 0)
    {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : ∀ i, ∑ j, |L₁ i j - L₂ i j| ≤ Δ) (i : I) :
    ∑ j, |exp (t • L₁) i j - exp (t • L₂) i j| ≤ t * Δ := by
  letI : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let φ : ℝ → Matrix I I ℝ := fun s => exp ((t - s) • L₂) * exp (s • L₁)
  have hφ_deriv (s : ℝ) :
      HasDerivAt φ (exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) s := by
    have h1 : HasDerivAt (fun x : ℝ => exp (x • L₁)) (L₁ * exp (s • L₁)) s := by
      have hcomm : exp (s • L₁) * L₁ = L₁ * exp (s • L₁) :=
        (Commute.exp_right (Commute.smul_right (Commute.refl L₁) s)).symm
      convert hasDerivAt_exp_smul_const L₁ s using 1
      exact hcomm.symm
    have h2 : HasDerivAt (fun x : ℝ => exp ((t - x) • L₂)) (-(exp ((t - s) • L₂) * L₂)) s := by
      have hlin : HasDerivAt (fun x : ℝ => t - x) (-1) s := by
        simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
      have hexp := HasDerivAt.scomp s (hasDerivAt_exp_smul_const L₂ (t - s)) hlin
      convert hexp using 1
      simp [neg_smul]
    have hprod := h2.mul h1
    convert hprod using 1
    simp [mul_sub, sub_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous (fun s : ℝ => exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) :=
    ((NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)).mul
      continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hftc : ∫ s in (0 : ℝ)..t, exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁) =
      exp (t • L₁) - exp (t • L₂) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
      (hcont.intervalIntegrable _ _)]
    simp [φ]
  -- Extract entrywise integral and sum absolute values
  have hev_cont (j : I) : Continuous (fun A : Matrix I I ℝ => A i j) := by
    let evLin : Matrix I I ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact LinearMap.continuous_of_finiteDimensional evLin
  have hentry (j : I) :
      exp (t • L₁) i j - exp (t • L₂) i j =
        ∫ s in (0 : ℝ)..t, (exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) i j := by
    let ev : Matrix I I ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun A => A i j
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        cont := hev_cont j }
    have h1 := ContinuousLinearMap.intervalIntegral_comp_comm ev
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    change ev (exp (t • L₁) - exp (t • L₂)) = _
    rw [← hftc, ← h1]
    rfl
  have hstep (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :
      ∑ j, |(exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) i j| ≤ Δ := by
    obtain ⟨hA_nn, hA_sum⟩ := markov_semigroup_stochastic L₂ hoff₂ hrow₂ (t := t - s) (by linarith [hs.2])
    obtain ⟨hB_nn, hB_sum⟩ := markov_semigroup_stochastic L₁ hoff₁ hrow₁ (t := s) hs.1
    let A := exp ((t - s) • L₂)
    let B := exp (s • L₁)
    calc ∑ j, |(A * (L₁ - L₂) * B) i j|
        = ∑ j, |∑ k, ∑ l, A i k * (L₁ k l - L₂ k l) * B l j| := by
          apply Finset.sum_congr rfl; intro j _
          congr 1; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ ≤ ∑ j, ∑ k, ∑ l, |A i k * (L₁ k l - L₂ k l) * B l j| :=
          Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
              Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ k, A i k * (∑ l, |L₁ k l - L₂ k l| * (∑ j, B l j)) := by
          have habs_entry (j k l : I) :
              |A i k * (L₁ k l - L₂ k l) * B l j| = A i k * (|L₁ k l - L₂ k l| * B l j) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hA_nn i k), abs_of_nonneg (hB_nn l j), mul_assoc]
          simp_rw [habs_entry]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
      _ = ∑ k, A i k * (∑ l, |L₁ k l - L₂ k l|) := by
          apply Finset.sum_congr rfl; intro k _
          congr 1; apply Finset.sum_congr rfl; intro l _; rw [hB_sum l, mul_one]
      _ ≤ ∑ k, A i k * Δ :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hΔ k) (hA_nn i k)
      _ = Δ := by rw [← Finset.sum_mul, hA_sum i, one_mul]
  calc ∑ j, |exp (t • L₁) i j - exp (t • L₂) i j|
      = ∑ j, |∫ s in (0 : ℝ)..t, (exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) i j| := by
        simp_rw [hentry]
    _ ≤ ∑ j, ∫ s in (0 : ℝ)..t, |(exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) i j| := by
        apply Finset.sum_le_sum; intro j _
        exact intervalIntegral.abs_integral_le_integral_abs ht
    _ = ∫ s in (0 : ℝ)..t, ∑ j, |(exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) i j| := by
        rw [intervalIntegral.integral_finset_sum]
        intro j _
        have hc : Continuous (fun s => |(exp ((t - s) • L₂) * (L₁ - L₂) * exp (s • L₁)) i j|) :=
          continuous_abs.comp ((hev_cont j).comp hcont)
        exact hc.intervalIntegrable 0 t
    _ ≤ ∫ _s in (0 : ℝ)..t, Δ := by
        apply intervalIntegral.integral_mono_on ht
        · exact (continuous_finset_sum _ fun j _ =>
            continuous_abs.comp ((hev_cont j).comp hcont)).intervalIntegrable 0 t
        · exact intervalIntegrable_const
        · exact hstep
    _ = t * Δ := by simp

/-- Fixed-horizon continuous-time Markov semigroup agreement between PLUS and DARK
(`app_g.tex:377`): `∑_j |(exp (t • L_plus) - exp (t • L_dark)) i j| ≤ 2 t · rate_err = O(t D⁻³)`. -/
theorem plus_dark_semigroup_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω ξ t : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2) (ht : 0 ≤ t) :
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Ld := bohrGeneratorMatrix (darkBohrEnergy E) Od g Ω
    let Lp := bohrGeneratorMatrix (plusBohrEnergy E Φ ξ) Op g Ω
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    ∀ i, ∑ j, |exp (t • Lp) i j - exp (t • Ld) i j| ≤ 2 * t * err := by
  dsimp only
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  let Ld := bohrGeneratorMatrix (darkBohrEnergy E) Od g Ω
  let Lp := bohrGeneratorMatrix (plusBohrEnergy E Φ ξ) Op g Ω
  let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
  have hgen_off (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) (hij : i ≠ j) :
      0 ≤ bohrGeneratorMatrix E' O' g Ω i j := by
    simp only [bohrGeneratorMatrix, if_neg hij]
    exact bohr_transition_nonneg' E' O' g hΩ.le i j
  have hgen_row (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
      ∑ j, bohrGeneratorMatrix E' O' g Ω i j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hoff : ∑ j ∈ univ.erase i, bohrGeneratorMatrix E' O' g Ω i j =
        ∑ k : Fin D, if k = i then 0 else bohrSimpleTransitionRate E' O' g Ω i k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [if_true, zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [bohrGeneratorMatrix, hne, Ne.symm hne]
    rw [hoff]
    simp [bohrGeneratorMatrix]
  have hrate_row := (plus_transition_rate_row_col_bound hD E B (q := q) (g := g) hΦ hΩ hξ).1
  have hLdiff (i : Fin D) : ∑ j, |Lp i j - Ld i j| ≤ 2 * err := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : |Lp i i - Ld i i| ≤ ∑ k ∈ univ.erase i,
        |bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω i k -
          bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω i k| := by
      simp only [Lp, Ld, bohrGeneratorMatrix, if_true]
      have hsub : -(∑ k : Fin D, if k = i then 0 else bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω i k) -
          -(∑ k : Fin D, if k = i then 0 else bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω i k) =
          -(∑ k ∈ univ.erase i, (bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω i k -
            bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω i k)) := by
        rw [Finset.sum_sub_distrib]
        have heq (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) :
            (∑ k : Fin D, if k = i then 0 else bohrSimpleTransitionRate E' O' g Ω i k) =
            ∑ k ∈ univ.erase i, bohrSimpleTransitionRate E' O' g Ω i k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [if_true, zero_add]
          apply Finset.sum_congr rfl; intro k hk; simp [(Finset.mem_erase.mp hk).1]
        rw [heq, heq]; ring
      rw [hsub, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hoff_eq : ∑ j ∈ univ.erase i, |Lp i j - Ld i j| =
        ∑ k ∈ univ.erase i,
          |bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω i k -
            bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω i k| := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [Lp, Ld, bohrGeneratorMatrix, hne]
    have hle_full : ∑ k ∈ univ.erase i,
        |bohrSimpleTransitionRate (plusBohrEnergy E Φ ξ) Op g Ω i k -
          bohrSimpleTransitionRate (darkBohrEnergy E) Od g Ω i k| ≤ err :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _).trans
        (hrate_row i)
    linarith
  intro i
  calc ∑ j, |exp (t • Lp) i j - exp (t • Ld) i j|
      ≤ t * (2 * err) :=
        markov_semigroup_duhamel_bound Lp Ld (hgen_off _ _) (hgen_row _ _)
          (hgen_off _ _) (hgen_row _ _) ht hLdiff i
    _ = 2 * t * err := by ring

/-- Fixed-horizon discrete-tick population stability between PLUS and DARK (`app_g.tex:376-377`):
for any `N` ticks with `N * δ ≤ T`, `∑_j |p_plus(N, j) - p_dark(N, j)| ≤ N · (2δ + δ² C_plus / 2) · err`. -/
theorem plus_dark_tick_population_l1_bound {D : ℕ} (hD : 2 ≤ D)
    (E : Fin D → ℝ) (B : Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω ξ δ : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hξ : ξ ∈ Set.Icc 1 2) (hδ : 0 ≤ δ)
    (prior : Fin D → ℝ) (hprior_nn : ∀ i, 0 ≤ prior i) (hprior_sum : ∑ i, prior i = 1) (N : ℕ) :
    let Od := selectedBohrCoupling q (darkBohrCoupling B)
    let Op := selectedBohrCoupling q (plusBohrCoupling B)
    let Cplus := g ^ 2 * ‖Op‖ ^ 2
    let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
    ∑ j : Fin D, |bohrTickLaw (plusBohrEnergy E Φ ξ) Op g Ω δ prior N j -
        bohrTickLaw (darkBohrEnergy E) Od g Ω δ prior N j| ≤
      (N : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err := by
  dsimp only
  let Od := selectedBohrCoupling q (darkBohrCoupling B)
  let Op := selectedBohrCoupling q (plusBohrCoupling B)
  let Ep := plusBohrEnergy E Φ ξ
  let Ed := darkBohrEnergy E
  let Cplus := g ^ 2 * ‖Op‖ ^ 2
  let err := g ^ 2 * ‖Od‖ ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2
  have herr_nn : 0 ≤ err := by dsimp [err, plusBohrEpsilon]; positivity
  -- Lipschitzness of exp(-u r) and emissionTickFactor δ r on r ≥ 0
  have hexp_lip_gen (u : ℝ) (hu : 0 ≤ u) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
      |Real.exp (-u * r₁) - Real.exp (-u * r₂)| ≤ u * |r₁ - r₂| := by
    wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
    · rw [abs_sub_comm, abs_sub_comm r₁ r₂]
      exact this hr₂ hr₁ (le_of_not_ge hle)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
      abs_of_nonpos (sub_nonpos.mpr hle)]
    have h1 : Real.exp (-u * r₁) - Real.exp (-u * r₂) =
        Real.exp (-u * r₁) * (1 - Real.exp (-(u * (r₂ - r₁)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [h1]
    have hex1 : Real.exp (-u * r₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hex2 : 1 - Real.exp (-(u * (r₂ - r₁))) ≤ u * (r₂ - r₁) := by
      linarith [Real.add_one_le_exp (-(u * (r₂ - r₁)))]
    have hnn : 0 ≤ 1 - Real.exp (-(u * (r₂ - r₁))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    calc Real.exp (-u * r₁) * (1 - Real.exp (-(u * (r₂ - r₁))))
        ≤ 1 * (u * (r₂ - r₁)) := mul_le_mul hex1 hex2 hnn zero_le_one
      _ = u * -(r₁ - r₂) := by ring
  have hexp_lip {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
      |Real.exp (-δ * r₁) - Real.exp (-δ * r₂)| ≤ δ * |r₁ - r₂| :=
    hexp_lip_gen δ hδ hr₁ hr₂
  have hF_lip {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
      |emissionTickFactor δ r₁ - emissionTickFactor δ r₂| ≤ (δ ^ 2 / 2) * |r₁ - r₂| := by
    rw [emissionTickFactor_eq_integral hr₁, emissionTickFactor_eq_integral hr₂,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun s => Real.exp (-(r₁ * s))).intervalIntegrable 0 δ)
        ((by fun_prop : Continuous fun s => Real.exp (-(r₂ * s))).intervalIntegrable 0 δ)]
    have h1 : |∫ s in (0 : ℝ)..δ, (Real.exp (-(r₁ * s)) - Real.exp (-(r₂ * s)))| ≤
        ∫ s in (0 : ℝ)..δ, |Real.exp (-(r₁ * s)) - Real.exp (-(r₂ * s))| :=
      intervalIntegral.abs_integral_le_integral_abs hδ
    have h2 : ∫ s in (0 : ℝ)..δ, |Real.exp (-(r₁ * s)) - Real.exp (-(r₂ * s))| ≤
        ∫ s in (0 : ℝ)..δ, s * |r₁ - r₂| := by
      apply intervalIntegral.integral_mono_on hδ
      · exact (continuous_abs.comp (by fun_prop)).intervalIntegrable 0 δ
      · exact (by fun_prop : Continuous fun s => s * |r₁ - r₂|).intervalIntegrable 0 δ
      · intro s hs
        simpa [mul_comm, neg_mul] using hexp_lip_gen s hs.1 hr₁ hr₂
    have h3 : ∫ s in (0 : ℝ)..δ, s * |r₁ - r₂| = (δ ^ 2 / 2) * |r₁ - r₂| := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    linarith
  have hrate_row := (plus_transition_rate_row_col_bound hD E B (q := q) (g := g) hΦ hΩ hξ).1
  -- One-step row-sum bound
  have hstep_row (i : Fin D) :
      ∑ j, |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j| ≤
        (2 * δ + δ ^ 2 * Cplus / 2) * err := by
    let rp := bohrSimpleRate Ep Op g Ω i
    let rd := bohrSimpleRate Ed Od g Ω i
    have hrp_nn : 0 ≤ rp := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hrd_nn : 0 ≤ rd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hrp_le : rp ≤ Cplus := bohr_total_rate_operator_bound Ep Op hΩ i
    have hr_diff : |rp - rd| ≤ err := by
      dsimp [rp, rd]
      rw [bohr_simple_rate_eq_transition_sum Ep Op hΩ, bohr_simple_rate_eq_transition_sum Ed Od hΩ,
        ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (hrate_row i)
    have hpt (j : Fin D) :
        |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j| ≤
        (if j = i then |Real.exp (-δ * rp) - Real.exp (-δ * rd)| else 0) +
        |emissionTickFactor δ rp - emissionTickFactor δ rd| * bohrSimpleTransitionRate Ep Op g Ω i j +
        emissionTickFactor δ rd * |bohrSimpleTransitionRate Ep Op g Ω i j -
          bohrSimpleTransitionRate Ed Od g Ω i j| := by
      unfold bohrTickPopulation
      have hdecomp :
          ((if j = i then Real.exp (-δ * rp) else 0) +
            emissionTickFactor δ rp * bohrSimpleTransitionRate Ep Op g Ω i j) -
          ((if j = i then Real.exp (-δ * rd) else 0) +
            emissionTickFactor δ rd * bohrSimpleTransitionRate Ed Od g Ω i j) =
          (if j = i then Real.exp (-δ * rp) - Real.exp (-δ * rd) else 0) +
          (emissionTickFactor δ rp - emissionTickFactor δ rd) * bohrSimpleTransitionRate Ep Op g Ω i j +
          emissionTickFactor δ rd * (bohrSimpleTransitionRate Ep Op g Ω i j -
            bohrSimpleTransitionRate Ed Od g Ω i j) := by
        split_ifs <;> ring
      rw [hdecomp]
      have hF_nn : 0 ≤ emissionTickFactor δ rd :=
        (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hrd_nn).1
      have htr_nn := bohr_transition_nonneg' Ep Op g hΩ.le i j
      calc |_ + _ + _|
          ≤ |if j = i then Real.exp (-δ * rp) - Real.exp (-δ * rd) else 0| +
            |(emissionTickFactor δ rp - emissionTickFactor δ rd) * bohrSimpleTransitionRate Ep Op g Ω i j| +
            |emissionTickFactor δ rd * (bohrSimpleTransitionRate Ep Op g Ω i j -
              bohrSimpleTransitionRate Ed Od g Ω i j)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = _ := by
            rw [abs_mul, abs_mul, abs_of_nonneg htr_nn, abs_of_nonneg hF_nn]
            split_ifs <;> simp
    calc ∑ j, |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j|
        ≤ (∑ j, if j = i then |Real.exp (-δ * rp) - Real.exp (-δ * rd)| else 0) +
          (∑ j, |emissionTickFactor δ rp - emissionTickFactor δ rd| *
            bohrSimpleTransitionRate Ep Op g Ω i j) +
          (∑ j, emissionTickFactor δ rd * |bohrSimpleTransitionRate Ep Op g Ω i j -
            bohrSimpleTransitionRate Ed Od g Ω i j|) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => hpt j
      _ = |Real.exp (-δ * rp) - Real.exp (-δ * rd)| +
          |emissionTickFactor δ rp - emissionTickFactor δ rd| * rp +
          emissionTickFactor δ rd * ∑ j, |bohrSimpleTransitionRate Ep Op g Ω i j -
            bohrSimpleTransitionRate Ed Od g Ω i j| := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [← Finset.mul_sum, ← Finset.mul_sum,
            ← bohr_simple_rate_eq_transition_sum Ep Op hΩ]
      _ ≤ δ * err + ((δ ^ 2 / 2) * err) * Cplus + δ * err := by
          have h1 : |Real.exp (-δ * rp) - Real.exp (-δ * rd)| ≤ δ * err :=
            (hexp_lip hrp_nn hrd_nn).trans (mul_le_mul_of_nonneg_left hr_diff hδ)
          have h2 : |emissionTickFactor δ rp - emissionTickFactor δ rd| * rp ≤
              ((δ ^ 2 / 2) * err) * Cplus :=
            mul_le_mul ((hF_lip hrp_nn hrd_nn).trans (mul_le_mul_of_nonneg_left hr_diff (by positivity)))
              hrp_le hrp_nn (by positivity)
          have h3 : emissionTickFactor δ rd * ∑ j, |bohrSimpleTransitionRate Ep Op g Ω i j -
              bohrSimpleTransitionRate Ed Od g Ω i j| ≤ δ * err :=
            mul_le_mul (bohr_tick_factor_bounds hδ hrd_nn).2 (hrate_row i)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) hδ
          linarith
      _ = (2 * δ + δ ^ 2 * Cplus / 2) * err := by ring
  -- Induction over N ticks
  have htick_nn (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
      0 ≤ bohrTickPopulation E' O' g Ω δ i j := by
    unfold bohrTickPopulation
    have hr : 0 ≤ bohrSimpleRate E' O' g Ω i :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hF : 0 ≤ emissionTickFactor δ (bohrSimpleRate E' O' g Ω i) :=
      (div_nonneg hδ (by positivity)).trans (bohr_tick_factor_bounds hδ hr).1
    have htr := bohr_transition_nonneg' E' O' g hΩ.le i j
    split_ifs <;> positivity
  have hlaw_nn (E' : Fin D → ℝ) (O' : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) (j : Fin D) :
      0 ≤ bohrTickLaw E' O' g Ω δ prior n j := by
    induction n generalizing j with
    | zero => exact hprior_nn j
    | succ n ih => exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (htick_nn E' O' i j)
  induction N with
  | zero => simp [bohrTickLaw]
  | succ k ih =>
    have hstep : ∑ j, |bohrTickLaw Ep Op g Ω δ prior (k + 1) j -
          bohrTickLaw Ed Od g Ω δ prior (k + 1) j| ≤
        (∑ i, |bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i|) +
        (2 * δ + δ ^ 2 * Cplus / 2) * err := by
      have hpt (j : Fin D) :
          |bohrTickLaw Ep Op g Ω δ prior (k + 1) j - bohrTickLaw Ed Od g Ω δ prior (k + 1) j| ≤
          (∑ i, |bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i| *
            bohrTickPopulation Ep Op g Ω δ i j) +
          (∑ i, bohrTickLaw Ed Od g Ω δ prior k i *
            |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j|) := by
        simp only [bohrTickLaw, ← Finset.sum_sub_distrib]
        have hdecomp (i : Fin D) :
            bohrTickLaw Ep Op g Ω δ prior k i * bohrTickPopulation Ep Op g Ω δ i j -
              bohrTickLaw Ed Od g Ω δ prior k i * bohrTickPopulation Ed Od g Ω δ i j =
            (bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i) *
              bohrTickPopulation Ep Op g Ω δ i j +
            bohrTickLaw Ed Od g Ω δ prior k i *
              (bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j) := by ring
        simp_rw [hdecomp]
        rw [Finset.sum_add_distrib]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (htick_nn Ep Op i j)]
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (hlaw_nn Ed Od k i)]
      calc ∑ j, _
          ≤ (∑ j, ∑ i, |bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i| *
              bohrTickPopulation Ep Op g Ω δ i j) +
            (∑ j, ∑ i, bohrTickLaw Ed Od g Ω δ prior k i *
              |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun j _ => hpt j
        _ = (∑ i, |bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i|) +
            (∑ i, bohrTickLaw Ed Od g Ω δ prior k i *
              ∑ j, |bohrTickPopulation Ep Op g Ω δ i j - bohrTickPopulation Ed Od g Ω δ i j|) := by
            congr 1
            · rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, bohrTickPopulation_row_sum Ep Op g hΩ δ, mul_one]
            · rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
        _ ≤ (∑ i, |bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i|) +
            (∑ i, bohrTickLaw Ed Od g Ω δ prior k i * ((2 * δ + δ ^ 2 * Cplus / 2) * err)) :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hstep_row i) (hlaw_nn Ed Od k i))
        _ = (∑ i, |bohrTickLaw Ep Op g Ω δ prior k i - bohrTickLaw Ed Od g Ω δ prior k i|) +
            (2 * δ + δ ^ 2 * Cplus / 2) * err := by
            rw [← Finset.sum_mul, bohrTickLaw_sum Ed Od g hΩ δ prior k, hprior_sum, one_mul]
    calc ∑ j, _
        ≤ (k : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err + (2 * δ + δ ^ 2 * Cplus / 2) * err :=
          hstep.trans (add_le_add ih le_rfl)
      _ = ((k + 1 : ℕ) : ℝ) * (2 * δ + δ ^ 2 * Cplus / 2) * err := by push_cast; ring

end PlusKineticAndDuhamel

section AsymptoticPreservationReturn
open Filter Topology

theorem plusBohrEpsilon_tendsto_zero :
    Tendsto (fun D : ℕ => plusBohrEpsilon D) atTop (𝓝 0) := by
  have h1 : Tendsto (fun D : ℕ => ((D : ℝ) ^ 3)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun D : ℕ => (D : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hpow
  simpa [plusBohrEpsilon] using h1

/-- Asymptotic exact-mean centered covariance agreement (`prop:cooling` (vi)):
for any sequence of probability spaces `(Ω_D, μ_D)` where the original variances stay bounded
and the random perturbations `r₁, r₂` vanish in `L²`, adding arbitrary deterministic biases
`(c₁, c₂)` plus `(r₁, r₂)` leaves the asymptotic centered covariance unchanged. -/
theorem exactCenteredCov_tendsto_zero
    {Ω : ℕ → Type*} [∀ D, MeasurableSpace (Ω D)]
    (μ : ∀ D, Measure (Ω D)) [∀ D, IsProbabilityMeasure (μ D)]
    (X Y r₁ r₂ : ∀ D, Ω D → ℝ) (c₁ c₂ : ℕ → ℝ)
    (hX : ∀ D, MemLp (X D) 2 (μ D)) (hY : ∀ D, MemLp (Y D) 2 (μ D))
    (hr₁ : ∀ D, MemLp (r₁ D) 2 (μ D)) (hr₂ : ∀ D, MemLp (r₂ D) 2 (μ D))
    {V : ℝ} (_hV : 0 ≤ V)
    (hVX : ∀ D, ∫ ω, (X D ω - ∫ ω', X D ω' ∂μ D) ^ 2 ∂μ D ≤ V)
    (hVY : ∀ D, ∫ ω, (Y D ω - ∫ ω', Y D ω' ∂μ D) ^ 2 ∂μ D ≤ V)
    (hr₁_lim : Tendsto (fun D => ∫ ω, r₁ D ω ^ 2 ∂μ D) atTop (𝓝 0))
    (hr₂_lim : Tendsto (fun D => ∫ ω, r₂ D ω ^ 2 ∂μ D) atTop (𝓝 0)) :
    Tendsto (fun D =>
      exactCenteredCov (μ D) (fun ω => X D ω + c₁ D + r₁ D ω)
        (fun ω => Y D ω + c₂ D + r₂ D ω) - exactCenteredCov (μ D) (X D) (Y D))
      atTop (𝓝 0) := by
  have hsr₁ : Tendsto (fun D => Real.sqrt (∫ ω, r₁ D ω ^ 2 ∂μ D)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr₁_lim
  have hsr₂ : Tendsto (fun D => Real.sqrt (∫ ω, r₂ D ω ^ 2 ∂μ D)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr₂_lim
  have hub_lim : Tendsto (fun D =>
      Real.sqrt V * Real.sqrt (∫ ω, r₂ D ω ^ 2 ∂μ D) +
      Real.sqrt (∫ ω, r₁ D ω ^ 2 ∂μ D) * Real.sqrt V +
      Real.sqrt (∫ ω, r₁ D ω ^ 2 ∂μ D) * Real.sqrt (∫ ω, r₂ D ω ^ 2 ∂μ D))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := Real.sqrt V)).mul hsr₂
    have h2 := hsr₁.mul (tendsto_const_nhds (x := Real.sqrt V))
    have h3 := hsr₁.mul hsr₂
    simpa using (h1.add h2).add h3
  refine squeeze_zero_norm (fun D => ?_) hub_lim
  rw [Real.norm_eq_abs]
  have hb := exactCenteredCov_bias_invariance_and_bound (μ D) (X D) (Y D) (r₁ D) (r₂ D)
    (c₁ D) (c₂ D) (hX D) (hY D) (hr₁ D) (hr₂ D)
  have hsX : Real.sqrt (∫ ω, (X D ω - ∫ ω', X D ω' ∂μ D) ^ 2 ∂μ D) ≤ Real.sqrt V :=
    Real.sqrt_le_sqrt (hVX D)
  have hsY : Real.sqrt (∫ ω, (Y D ω - ∫ ω', Y D ω' ∂μ D) ^ 2 ∂μ D) ≤ Real.sqrt V :=
    Real.sqrt_le_sqrt (hVY D)
  exact hb.trans (add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_right hsX (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hsY (Real.sqrt_nonneg _)))
    le_rfl)

/-- Asymptotic fixed-horizon semigroup agreement between PLUS and DARK (`app_g.tex:377`):
for any uniformly norm-bounded sequence of couplings, the worst-row `ℓ¹` semigroup
distance vanishes as `D → ∞`. -/
theorem plus_dark_semigroup_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (B : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {q Φ g Ω t M : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (ht : 0 ≤ t) (_hM : 0 ≤ M)
    (ξ : ℕ → ℝ) (hξ : ∀ D, ξ D ∈ Set.Icc 1 2)
    (hB : ∀ D, ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ≤ M)
    (row : ∀ D, 2 ≤ D → Fin D) :
    Tendsto (fun D =>
      if hD : 2 ≤ D then
        ∑ j, |exp (t • bohrGeneratorMatrix (plusBohrEnergy (E D) Φ (ξ D))
                (selectedBohrCoupling q (plusBohrCoupling (B D))) g Ω) (row D hD) j -
              exp (t • bohrGeneratorMatrix (darkBohrEnergy (E D))
                (selectedBohrCoupling q (darkBohrCoupling (B D))) g Ω) (row D hD) j|
      else 0) atTop (𝓝 0) := by
  let errM (D : ℕ) : ℝ :=
    2 * t * (g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
      g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2)
  have herr_lim : Tendsto errM atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)))).mul plusBohrEpsilon_tendsto_zero
    have h2 := (tendsto_const_nhds (x := g ^ 2 * selectedBohrCouplingScale q ^ 2)).mul
      (plusBohrEpsilon_tendsto_zero.pow 2)
    simpa [errM] using (tendsto_const_nhds (x := 2 * t)).mul (h1.add h2)
  refine squeeze_zero (fun D => by split_ifs; exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl)
    (fun D => ?_) herr_lim
  split_ifs with hD
  · have hb := plus_dark_semigroup_bound hD (E D) (B D) (q := q) (g := g) hΦ hΩ (hξ D) ht (row D hD)
    have hOd_sq : ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hB D) 2
    have hle : g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 *
          (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 ≤
        g ^ 2 * M ^ 2 * (1 / (2 * Φ * Ω)) * plusBohrEpsilon D +
        g ^ 2 * selectedBohrCouplingScale q ^ 2 * plusBohrEpsilon D ^ 2 := by
      have heps : 0 ≤ plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
      have h1 : g ^ 2 * ‖selectedBohrCoupling q (darkBohrCoupling (B D))‖ ^ 2 ≤ g ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_left hOd_sq (sq_nonneg g)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (2 * Φ * Ω))
      have h3 := mul_le_mul_of_nonneg_right h2 heps
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_left hle (by positivity))
  · dsimp [errM, plusBohrEpsilon]; positivity

/-- Asymptotic fixed-horizon discrete-tick population agreement between DARK and the
original source (`app_g.tex:372-374`): whenever `‖O_D‖ ≤ M` and the maximum initial
per-level prior weight `P_D → 0`, the `L¹` population difference vanishes as `D → ∞`. -/
theorem dark_tick_population_tendsto_zero
    (E : ∀ D, Fin D → ℝ) (O : ∀ D, Matrix (Fin D) (Fin D) ℂ)
    {g Ω δ T M : ℝ} (hΩ : 0 < Ω) (hδ : 0 ≤ δ) (_hM : 0 ≤ M)
    (P : ℕ → ℝ) (hP_nn : ∀ D, 0 ≤ P D) (hP_lim : Tendsto P atTop (𝓝 0))
    (prior : ∀ D, Fin D → ℝ) (hprior : ∀ D i, 0 ≤ prior D i ∧ prior D i ≤ P D)
    (hO : ∀ D, ‖O D‖ ≤ M)
    (N : ℕ → ℕ) (hT : ∀ D, (N D : ℝ) * δ ≤ T) :
    Tendsto (fun D =>
      if 2 ≤ D then
        ∑ j : Fin D, |bohrTickLaw (darkBohrEnergy (E D)) (darkBohrCoupling (O D)) g Ω δ (prior D) (N D) j -
            bohrTickLaw (E D) (O D) g Ω δ (prior D) (N D) j|
      else 0) atTop (𝓝 0) := by
  let C := g ^ 2 * M ^ 2
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg (N 0)) hδ).trans (hT 0)
  have hub_lim : Tendsto (fun D => 4 * P D * (1 + C * T * Real.exp (T * C))) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (4 : ℝ))).mul hP_lim
    simpa using h1.mul (tendsto_const_nhds (x := 1 + C * T * Real.exp (T * C)))
  refine squeeze_zero
    (fun D => by split_ifs; exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl)
    (fun D => ?_) hub_lim
  split_ifs with hD
  · have hb := dark_tick_population_l1_bound hD (E D) (O D) g hΩ hδ (hP_nn D)
      (prior D) (hprior D) (N D) (hT D)
    have hC_le : g ^ 2 * ‖O D‖ ^ 2 ≤ C :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hO D) 2) (sq_nonneg g)
    have hmono : 1 + g ^ 2 * ‖O D‖ ^ 2 * T * Real.exp (T * (g ^ 2 * ‖O D‖ ^ 2)) ≤
        1 + C * T * Real.exp (T * C) := by
      have h1 := mul_le_mul_of_nonneg_right hC_le hT_nn
      have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hC_le hT_nn)
      have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (by positivity) hT_nn)
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_left hmono (by linarith [hP_nn D]))
  · have hP0 := hP_nn D
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    positivity

end AsymptoticPreservationReturn

#print axioms darkBohrCoupling_norm_le
#print axioms plusBohrEnergy_diag_diff_norm_le
#print axioms plusBohrCoupling_diff_norm_le
#print axioms dark_trace_word_bias_bound
#print axioms dark_trace_word_fluctuation_bound
#print axioms plus_trace_word_diff_bound
#print axioms exactCenteredCov_bias_invariance_and_bound
#print axioms dark_generator_row_sq_change_bound
#print axioms dark_tick_population_l1_bound
#print axioms dark_quantum_first_visit_bound
#print axioms plus_transition_rate_row_col_bound
#print axioms markov_semigroup_stochastic
#print axioms markov_semigroup_duhamel_bound
#print axioms plus_dark_semigroup_bound
#print axioms plus_dark_tick_population_l1_bound
#print axioms exactCenteredCov_tendsto_zero
#print axioms plus_dark_semigroup_tendsto_zero
#print axioms dark_tick_population_tendsto_zero

end SixBirdsBH.Replica.Gravitational
