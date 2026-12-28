import SixBirdsBH.Replica.Gravitational.BohrGaussianPrices
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-! Projective Schur bound for the actual pair-source increment. The
uncut Gaussian coefficient field multiplies the same base off-diagonal
matrix in every coordinate. -/
noncomputable section
open Matrix Finset Polynomial Polynomial.Chebyshev MeasureTheory
open scoped Matrix ENNReal NNReal Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

def bohrChebyshevDiag {D : ℕ} (a : ℝ) (z : Fin D → ℝ) (m : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun i => Complex.ofReal ((T ℝ (m : ℤ)).eval (z i/a))

private theorem bohr_chebyshev_diag_norm {D : ℕ} (a : ℝ) (z : Fin D → ℝ)
    (hz : ∀ i, |z i/a| ≤ 1) (m : ℕ) : ‖bohrChebyshevDiag a z m‖ ≤ 1 := by
  rw [bohrChebyshevDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_eval_T_real_le_one (m : ℤ) (hz i)

def bohrPairSchurIncrement {D : ℕ} (a : ℝ) (z : Fin D → ℝ)
    (B : Matrix (Fin D) (Fin D) ℂ) (Y : ℕ × ℕ → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Complex.ofReal ((D : ℝ)⁻¹) • ∑' p, (Y p : ℂ) • (bohrChebyshevDiag a z p.1 * B * bohrChebyshevDiag a z p.2)

private theorem bohr_pair_schur_term_norm {D : ℕ} (a : ℝ) (z : Fin D → ℝ)
    (hz : ∀ i, |z i/a| ≤ 1) (B : Matrix (Fin D) (Fin D) ℂ) (Y : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    ‖(Y p : ℂ) • (bohrChebyshevDiag a z p.1 * B * bohrChebyshevDiag a z p.2)‖ ≤ |Y p| * ‖B‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (bohr_chebyshev_diag_norm a z hz p.2)).trans ?_)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (bohr_chebyshev_diag_norm a z hz p.1))

/-- The spectral wall makes every Chebyshev diagonal a contraction.
Consequently the actual Schur increment pays the projective coefficient
price instead of a dimension-dependent entrywise estimate. -/
theorem bohr_pair_schur_projective_bound {D : ℕ} (a : ℝ) (z : Fin D → ℝ)
    (hz : ∀ i, |z i/a| ≤ 1) (B : Matrix (Fin D) (Fin D) ℂ)
    (Y : ℕ × ℕ → ℝ) (hY : Summable fun p => |Y p|) :
    ‖bohrPairSchurIncrement a z B Y‖ ≤ ‖B‖*(∑' p, |Y p|)/(D : ℝ) := by
  let term (p : ℕ × ℕ) := (Y p : ℂ) • (bohrChebyshevDiag a z p.1 * B * bohrChebyshevDiag a z p.2)
  have hterm : Summable (fun p => ‖term p‖) := (hY.mul_right ‖B‖).of_nonneg_of_le
    (fun p => norm_nonneg _) (bohr_pair_schur_term_norm a z hz B Y)
  have hs : ‖∑' p, term p‖ ≤ (∑' p, |Y p|)*‖B‖ := by
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hterm).trans
      (hterm.tsum_le_tsum (bohr_pair_schur_term_norm a z hz B Y) (hY.mul_right _))
  unfold bohrPairSchurIncrement
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (D : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)

/-- The projective series is entrywise the advertised Gaussian field on
the physical energy pair multiplied by the original base coefficient. -/
theorem bohr_pair_schur_entries {D : ℕ} (a : ℝ) (z : Fin D → ℝ)
    (hz : ∀ i, |z i/a| ≤ 1) (B : Matrix (Fin D) (Fin D) ℂ)
    (Y : ℕ × ℕ → ℝ) (hY : Summable fun p => |Y p|) (i j : Fin D) :
    bohrPairSchurIncrement a z B Y i j = Complex.ofReal ((D : ℝ)⁻¹) *
      (∑' p : ℕ × ℕ, (Y p : ℂ) * Complex.ofReal ((T ℝ (p.1 : ℤ)).eval (z i/a)) *
        Complex.ofReal ((T ℝ (p.2 : ℤ)).eval (z j/a))) * B i j := by
  let term (p : ℕ × ℕ) := (Y p : ℂ) • (bohrChebyshevDiag a z p.1 * B * bohrChebyshevDiag a z p.2)
  have ht : Summable term := Summable.of_norm_bounded (hY.mul_right ‖B‖)
    (bohr_pair_schur_term_norm a z hz B Y)
  let E : Matrix (Fin D) (Fin D) ℂ →L[ℂ] ℂ := by
    refine LinearMap.toContinuousLinearMap ?_
    exact ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hE (M : Matrix (Fin D) (Fin D) ℂ) : E M = M i j := rfl
  have hsum : (∑' p, term p) i j = ∑' p, term p i j := by
    simpa only [hE] using E.map_tsum ht
  unfold bohrPairSchurIncrement
  rw [Matrix.smul_apply, smul_eq_mul, hsum, mul_assoc, ← tsum_mul_right]
  congr 1
  apply tsum_congr
  intro p
  simp [term, bohrChebyshevDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

#print axioms bohr_pair_schur_projective_bound
#print axioms bohr_pair_schur_entries

def bohrPairDiagonal {D : ℕ} (η ratio : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.diagonal fun i => Complex.ofReal (η i * ratio i / Real.sqrt (D : ℝ))

private theorem bohr_pair_diagonal_bound {Ω : Type*} {D : ℕ} (η : Fin D → Ω → ℝ)
    (x : Ω) (ratio : Fin D → ℝ) (R : ℝ) (hR : 0 ≤ R) (h : ∀ i, |ratio i| ≤ R) :
    ‖bohrPairDiagonal (fun i => η i x) ratio‖ ≤ R * bohrGaussianDiagonalPrice η x := by
  have hprice : 0 ≤ bohrGaussianDiagonalPrice η x := by unfold bohrGaussianDiagonalPrice; positivity
  rw [bohrPairDiagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (mul_nonneg hR hprice)]
  intro i
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  change |η i x| * |ratio i| / Real.sqrt (D : ℝ) ≤ R * (‖(fun j => η j x)‖ / Real.sqrt (D : ℝ))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_comm R]
  exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (fun j : Fin D => η j x) i)
    (h i) (abs_nonneg _) (norm_nonneg _)

private theorem bohr_scale_square_price {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (s b : ℝ)
    (h : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) ≤ ENNReal.ofReal (b^2)) :
    (∫⁻ x, ENNReal.ofReal ((s*f x)^2) ∂μ) ≤ ENNReal.ofReal ((s*b)^2) := by
  have hm : Measurable fun x => ENNReal.ofReal ((f x)^2) := ENNReal.measurable_ofReal.comp (hf.pow_const 2)
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg s)]
  rw [lintegral_const_mul _ hm]
  exact mul_le_mul' le_rfl h

def bohrPairCoupling {D : ℕ} (a : ℝ) (z : Fin D → ℝ)
    (base winding : Matrix (Fin D) (Fin D) ℂ) (η ratio : Fin D → ℝ)
    (Y : ℕ × ℕ → ℝ) : Matrix (Fin D) (Fin D) ℂ :=
  base + winding + bohrPairDiagonal η ratio + bohrPairSchurIncrement a z base Y

set_option maxHeartbeats 1500000 in
/-- The old source's deterministic Schur prices and marginal covariance
prices bound the second moment of the same matrix used at the late clock.
The pair term uses the base matrix, and no independence is required in
this moment comparison. -/
theorem bohr_pair_source_norm_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D : ℕ} (hD : 0 < D)
    (a : ℝ) (z : Ω → Fin D → ℝ) (base winding : Ω → Matrix (Fin D) (Fin D) ℂ)
    (η : Fin D → Ω → ℝ) (ratio : Ω → Fin D → ℝ) (Y : ℕ × ℕ → Ω → ℝ)
    (hη : ∀ i, Measurable (η i)) (hY : ∀ i, Measurable (Y i))
    (Λ V : ℝ≥0) (vη : Fin D → ℝ≥0) (vY : ℕ × ℕ → ℝ≥0)
    (hmapη : ∀ i, μ.map (η i) = ProbabilityTheory.gaussianReal 0 (vη i))
    (hmapY : ∀ i, μ.map (Y i) = ProbabilityTheory.gaussianReal 0 (vY i))
    (hΛ : ∀ i, vη i ≤ Λ) {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    (hV : ∀ i, (vY i : ℝ) ≤ (V : ℝ)*t^(2*i.1+2*i.2))
    (B A R : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hsource : ∀ᵐ x ∂μ, ‖base x‖ ≤ B ∧ ‖winding x‖ ≤ B*A ∧
      (∀ i, |ratio x i| ≤ R) ∧ (∀ i, |z x i/a| ≤ 1)) :
    let M := B*(1+A) + R*Real.sqrt (Λ : ℝ) + (B/D)*(Real.sqrt (V : ℝ)/(1-t)^2)
    (∫⁻ x, ENNReal.ofReal (‖bohrPairCoupling a (z x) (base x) (winding x)
      (fun i => η i x) (ratio x) (fun p => Y p x)‖^2) ∂μ) ≤ ENNReal.ofReal (M^2) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  let Z := bohrGaussianDiagonalPrice η
  let P (x : Ω) : ℝ := ∑' i, |Y i x|
  have hZ : Measurable Z := by
    change Measurable (fun x => ‖(fun i => η i x)‖ / Real.sqrt (D : ℝ))
    exact ((measurable_pi_lambda _ hη).norm).div_const _
  have hP : Measurable P := by
    have h := Measurable.nnreal_tsum (fun i => (hY i).nnnorm)
    simpa only [P, NNReal.coe_tsum, coe_nnnorm, Real.norm_eq_abs] using h.coe_nnreal_real
  have hzprice := bohr_gaussian_diagonal_max_moment μ hD η hη vη Λ hΛ hmapη
  obtain ⟨hPsum, hPprice⟩ := bohr_gaussian_pair_field_price μ Y hY vY V ht ht₁ hmapY hV
  have hz₂ : (∫⁻ x, ENNReal.ofReal ((Z x)^2) ∂μ) ≤ ENNReal.ofReal ((Real.sqrt (Λ : ℝ))^2) := by
    rw [Real.sq_sqrt Λ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hzprice
  have hp₂ : (∫⁻ x, ENNReal.ofReal ((P x)^2) ∂μ) ≤
      ENNReal.ofReal ((Real.sqrt (V : ℝ)/(1-t)^2)^2) := by
    rw [div_pow, Real.sq_sqrt V.coe_nonneg, ← pow_mul]
    exact hPprice
  have hBR : 0 ≤ B/(D : ℝ) := div_nonneg hB hD'.le
  refine bohr_joint_norm_price μ _ (fun x => R * Z x) (fun x => (B/D) * P x)
    (measurable_const.mul hZ) (measurable_const.mul hP) _ _ _
    (by positivity) (by positivity) (by positivity) ?_
    (bohr_scale_square_price μ Z hZ R _ hz₂) (bohr_scale_square_price μ P hP _ _ hp₂)
  filter_upwards [hsource, hPsum] with x hx hsum
  obtain ⟨hxB, hxW, hxR, hxz⟩ := hx
  refine ⟨norm_nonneg _, ?_⟩
  have hg := bohr_pair_schur_projective_bound a (z x) hxz (base x) (fun p => Y p x) hsum
  have hPx : 0 ≤ P x := tsum_nonneg fun _ => abs_nonneg _
  have hg' := hg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hPx) hD'.le)
  have hf := bohr_pair_diagonal_bound η x (ratio x) R hR hxR
  have hs : ‖base x + winding x + bohrPairDiagonal (fun i => η i x) (ratio x)‖ ≤ B+B*A+R*Z x :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hxB hxW)) hf)
  unfold bohrPairCoupling
  exact ((norm_add_le _ _).trans (add_le_add hs hg')).trans_eq (by ring)

#print axioms bohr_pair_source_norm_moment

end SixBirdsBH.Replica.Gravitational
