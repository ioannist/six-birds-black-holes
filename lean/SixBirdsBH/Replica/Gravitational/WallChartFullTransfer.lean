import SixBirdsBH.Replica.Gravitational.WallChartFullSource
import SixBirdsBH.Replica.Gravitational.WallWidthReturn

/-!
# Four-Linear Physical Dressing Transfer, Centered Sensitivity, and Full Response Package

Transfers `m4b3b_physical_response_package` from the raw-core observable `g_D^core` to the
complete conditional physical observable `g_D^full` on the full ensemble
`(X, U₀, perm, V, Z_pair, Z_diag, ζ)` without reopening the connected degree-12 Hessian:
- Section 1: Uncut polynomial bounds on `[-b, b]`, Frobenius/row-norm/two-diagonal/four-diagonal
  four-cycle bounds on `[-wall lam, wall lam]`, quantile-clamped `polyFourCycleObs4 - rawFourCycleObs4`
  bridge, and crude `D³` chamber ceiling on `[-chamber lam, chamber lam]`.
- Section 2: Gaussian 2nd/4th moments, exact odd-moment vanishing (`Z_pair ↦ -Z_pair`,
  `Z_diag ↦ -Z_diag`), and `O(D^{-1+o(1)})` elimination of `E_conn`, `Z_mat`, and `D_mat`.
- Section 3: Pointwise `O(D^{-1+δ})` Lipschitz bounds for `wind` and `shiftField`, centered
  conditional sensitivity, and uncentered `R_D = g_D^full - g_D^core` four-linear comparison.
- Section 4: Master theorem `m4b3br_full_physical_response_package` under `D⁻² ‖c_target i‖ → 0`
  with uniform `(r_phys, C_phys, I_s, C_B)` and raw-dependent Fubini/measurability.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.WallChart

open Classical Matrix Filter MeasureTheory MeasureTheory.Measure Set Real ProbabilityTheory
open Polynomial Polynomial.Chebyshev
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.WallFactory
open SixBirdsBH.Replica.Gravitational.WallCoarse
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn
open scoped BigOperators ENNReal NNReal Topology ComplexConjugate Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000

/-! ### Section 1: Polynomial, Frobenius, Diagonal, and Separated Four-Cycle Bounds -/

section PolyAndCycleBounds

/-- Uniform value and Lipschitz bounds for `orthoQHermitePoly lam n` on ANY interval `[-b, b]`
with `bohrRawRadius lam ≤ b` (covering both `b = wall lam` and `b = chamber lam`). -/
theorem orthoQHermitePoly_box_bounds {lam b : ℝ} (hl : 0 < lam) (hb : bohrRawRadius lam ≤ b) (n : ℕ) :
    let R := Real.exp (Real.arcosh (b / bohrRawRadius lam))
    (∀ {x : ℝ}, |x| ≤ b →
      |orthoQHermitePoly lam n x| ≤
        (canonicalHeatPochhammer lam ^ 3)⁻¹ * ((n : ℝ) + 1) * R ^ n) ∧
    (∀ {x y : ℝ}, |x| ≤ b → |y| ≤ b →
      |orthoQHermitePoly lam n x - orthoQHermitePoly lam n y| ≤
        ((canonicalHeatPochhammer lam ^ 3)⁻¹ * (bohrRawRadius lam)⁻¹) *
          ((n : ℝ) + 1) ^ 3 * R ^ n * |x - y|) := by
  intro R
  let q := canonicalHeatQ lam
  let B := canonicalHeatPochhammer lam
  have ha := WallInverse.radius_pos hl
  have hB : 0 < B := (canonical_heat_pochhammer_range lam hl).1
  have hP := canonical_q_pochhammer_prefix_bounds lam hl n
  have hPpos : 0 < canonicalQPochhammerPrefix q n := hB.trans_le hP.1
  have hb1 : 1 ≤ b / bohrRawRadius lam := (one_le_div ha).mpr hb
  have hac_nn : 0 ≤ Real.arcosh (b / bohrRawRadius lam) := Real.arcosh_nonneg hb1
  have hR1 : 1 ≤ R := Real.one_le_exp hac_nn
  let s := Real.sqrt (canonicalQPochhammerPrefix q n) * (canonicalQPochhammerPrefix q n)⁻¹
  have hs_nn : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr hPpos.le)
  have hs_le : s ≤ B⁻¹ := by
    have hsq1 : Real.sqrt (canonicalQPochhammerPrefix q n) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP.2
    exact ((mul_le_mul_of_nonneg_right hsq1 (inv_nonneg.mpr hPpos.le)).trans_eq (one_mul _)).trans
      (inv_anti₀ hB hP.1)
  have hqc_le : ∀ j ∈ Finset.range (n + 1),
      0 ≤ canonicalQChoose q n j ∧ canonicalQChoose q n j ≤ (B ^ 2)⁻¹ := fun j hj => by
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 := canonical_q_pochhammer_prefix_bounds lam hl j
    have h2 := canonical_q_pochhammer_prefix_bounds lam hl (n - j)
    unfold canonicalQChoose; rw [if_pos hjn]
    refine ⟨div_nonneg hPpos.le (mul_nonneg (hB.trans_le h1.1).le (hB.trans_le h2.1).le), ?_⟩
    rw [div_le_iff₀ (mul_pos (hB.trans_le h1.1) (hB.trans_le h2.1))]
    have hmul : B ^ 2 ≤ canonicalQPochhammerPrefix q j * canonicalQPochhammerPrefix q (n - j) := by
      rw [sq]; exact mul_le_mul h1.1 h2.1 hB.le (hB.trans_le h1.1).le
    calc canonicalQPochhammerPrefix q n ≤ 1 := hP.2
      _ = (B ^ 2)⁻¹ * B ^ 2 := (inv_mul_cancel₀ (pow_pos hB 2).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  have hch_abs : ∀ {x : ℝ}, |x| ≤ b →
      |x / bohrRawRadius lam| ≤ Real.cosh (Real.arcosh (b / bohrRawRadius lam)) := fun hx => by
    rw [Real.cosh_arcosh hb1, abs_div, abs_of_pos ha]; exact div_le_div_of_nonneg_right hx ha.le
  constructor
  · intro x hx; unfold orthoQHermitePoly
    have hsum_le : ∑ j ∈ Finset.range (n + 1),
          |s * canonicalQChoose q n j * (T ℝ (Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) : ℤ)).eval (x / bohrRawRadius lam)| ≤
        ∑ _j ∈ Finset.range (n + 1), (B ^ 3)⁻¹ * R ^ n := Finset.sum_le_sum fun j hj => by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set m₀ : ℕ := Int.natAbs ((n : ℤ) - 2 * (j : ℤ))
      have hm₀ : m₀ ≤ n := by dsimp only [m₀]; omega
      have hT : |(T ℝ (m₀ : ℤ)).eval (x / bohrRawRadius lam)| ≤ R ^ m₀ := by
        simpa [R] using (chebT_cosh_bound_and_lipschitz m₀ hac_nn).1 _ (hch_abs hx)
      rw [abs_mul, abs_mul, abs_of_nonneg hs_nn, abs_of_nonneg (hqc_le j hj).1]
      have hq0 := (hqc_le j hj).1; have hq2 := (hqc_le j hj).2
      calc s * canonicalQChoose q n j * |(T ℝ (m₀ : ℤ)).eval (x / bohrRawRadius lam)|
          ≤ B⁻¹ * (B ^ 2)⁻¹ * R ^ m₀ := mul_le_mul (mul_le_mul hs_le hq2 hq0 (inv_nonneg.mpr hB.le)) hT (abs_nonneg _) (by positivity)
        _ ≤ B⁻¹ * (B ^ 2)⁻¹ * R ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 hm₀) (by positivity)
        _ = (B ^ 3)⁻¹ * R ^ n := by field_simp [hB.ne']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  · intro x y hx hy; unfold orthoQHermitePoly; rw [← Finset.sum_sub_distrib]
    have hsum_le : ∑ j ∈ Finset.range (n + 1),
          |s * canonicalQChoose q n j * (T ℝ (Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) : ℤ)).eval (x / bohrRawRadius lam) -
           s * canonicalQChoose q n j * (T ℝ (Int.natAbs ((n : ℤ) - 2 * (j : ℤ)) : ℤ)).eval (y / bohrRawRadius lam)| ≤
        ∑ _j ∈ Finset.range (n + 1), ((B ^ 3)⁻¹ * (bohrRawRadius lam)⁻¹) * ((n : ℝ) + 1) ^ 2 * R ^ n * |x - y| :=
      Finset.sum_le_sum fun j hj => by
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      set m₀ : ℕ := Int.natAbs ((n : ℤ) - 2 * (j : ℤ))
      have hm₀ : m₀ ≤ n := by dsimp only [m₀]; omega
      have hL := (chebT_cosh_bound_and_lipschitz m₀ hac_nn).2 _ _ (hch_abs hx) (hch_abs hy)
      rw [← sub_div, abs_div, abs_of_pos ha] at hL
      have hL' : |(T ℝ (m₀ : ℤ)).eval (x / bohrRawRadius lam) -
            (T ℝ (m₀ : ℤ)).eval (y / bohrRawRadius lam)| ≤
          ((m₀ : ℝ) ^ 2 * R ^ m₀) * (|x - y| / bohrRawRadius lam) := by simpa [R] using hL
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hs_nn, abs_of_nonneg (hqc_le j hj).1]
      have hq0 := (hqc_le j hj).1; have hq2 := (hqc_le j hj).2
      have hm_le : (m₀ : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hm₀.trans (Nat.le_succ n))) 2
      calc s * canonicalQChoose q n j * _
          ≤ B⁻¹ * (B ^ 2)⁻¹ * (((m₀ : ℝ) ^ 2 * R ^ m₀) * (|x - y| / bohrRawRadius lam)) :=
            mul_le_mul (mul_le_mul hs_le hq2 hq0 (inv_nonneg.mpr hB.le)) hL' (abs_nonneg _) (by positivity)
        _ ≤ B⁻¹ * (B ^ 2)⁻¹ * ((((n : ℝ) + 1) ^ 2 * R ^ n) * (|x - y| / bohrRawRadius lam)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul hm_le (pow_le_pow_right₀ hR1 hm₀) (by positivity) (by positivity)) (by positivity)) (by positivity)
        _ = ((B ^ 3)⁻¹ * (bohrRawRadius lam)⁻¹) * ((n : ℝ) + 1) ^ 2 * R ^ n * |x - y| := by field_simp [hB.ne', ha.ne']
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Squared Frobenius norm of a complex matrix. -/
def frobSq {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  ∑ i : Fin D, ∑ j : Fin D, ‖M i j‖ ^ 2

theorem frobSq_nonneg {D : ℕ} (M : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem col_sq_sum_le_opNorm_sq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (j : Fin D) :
    ∑ i : Fin D, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  let ej : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    have hsq : ‖ej‖ ^ 2 = 1 := by simp [ej]
    nlinarith [norm_nonneg ej]
  have hle : ‖A.toEuclideanLin ej‖ ≤ ‖A‖ := by
    let T : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D) :=
      (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
    have h1 := T.le_opNorm ej
    rw [hej, mul_one] at h1
    rw [Matrix.l2_opNorm_def]; exact h1
  have hsq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg A) |>.mpr hle
  rw [EuclideanSpace.norm_sq_eq] at hsq
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le hsq
  simp [ej]

theorem row_sq_sum_le_opNorm_sq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (i : Fin D) :
    ∑ j : Fin D, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := col_sq_sum_le_opNorm_sq Aᴴ i
  have hcn : ‖Aᴴ‖ ≤ ‖A‖ := by
    have h := Matrix.l2_opNorm_conjTranspose A
    linarith
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (h.trans (pow_le_pow_left₀ (norm_nonneg _) hcn 2))
  simp [Matrix.conjTranspose_apply]

theorem frobSq_le_dim_mul_opNorm_sq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    frobSq A ≤ (D : ℝ) * ‖A‖ ^ 2 := by
  calc frobSq A ≤ ∑ _i : Fin D, ‖A‖ ^ 2 := Finset.sum_le_sum fun i _ => row_sq_sum_le_opNorm_sq A i
    _ = (D : ℝ) * ‖A‖ ^ 2 := by simp [Finset.sum_const]

theorem opNorm_sq_le_frobSq {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    ‖A‖ ^ 2 ≤ frobSq A := by
  have hf := frobSq_nonneg A
  refine (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mpr ?_ |>.trans_eq (Real.sq_sqrt hf)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
  rw [mul_pow, Real.sq_sqrt hf, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖∑ j : Fin D, A i j * x.ofLp j‖ ≤ ∑ j : Fin D, ‖A i j‖ * ‖x.ofLp j‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D)) (fun j => ‖A i j‖) (fun j => ‖x.ofLp j‖)
  calc ‖(((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x).ofLp i‖ ^ 2
      = ‖∑ j : Fin D, A i j * x.ofLp j‖ ^ 2 := by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    _ ≤ (∑ j : Fin D, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := hcs

theorem frobSq_hadamard_le {D : ℕ} (F : Fin D → Fin D → ℝ) {C : ℝ}
    (hF : ∀ i j, |F i j| ≤ C) (B : Matrix (Fin D) (Fin D) ℂ) :
    frobSq (fun i j => ((F i j : ℝ) : ℂ) * B i j) ≤ C ^ 2 * ((D : ℝ) * ‖B‖ ^ 2) := by
  calc frobSq (fun i j => ((F i j : ℝ) : ℂ) * B i j)
      ≤ ∑ i, ∑ j, C ^ 2 * ‖B i j‖ ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hF i j) 2) (sq_nonneg _)
    _ = C ^ 2 * frobSq B := by simp [frobSq, Finset.mul_sum]
    _ ≤ C ^ 2 * ((D : ℝ) * ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left (frobSq_le_dim_mul_opNorm_sq B) (sq_nonneg C)

/-- Rank-1 four-cycle Frobenius-slot bound (slot 0 in Frobenius, slots 1–3 in operator norm). -/
theorem norm_rankOne_fourCycle_frob0 {D : ℕ} (hD : 0 < D)
    (f₀ f₁ f₂ f₃ : Fin D → ℂ) {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₀ : ∀ i, ‖f₀ i‖ ≤ B₀) (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
      B₀ * B₁ * B₂ * B₃ * Real.sqrt ((D : ℝ)⁻¹ * frobSq M₁) * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let P : Matrix (Fin D) (Fin D) ℂ :=
    Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁
  have hsum : (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
        f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
      ∑ a : Fin D, ∑ b : Fin D, M₁ b a * P a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
  have hP : ‖P‖ ≤ B₀ * B₁ * B₂ * B₃ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
    have hd0 := opNorm_diagonal_le f₀ hB₀ hf₀; have hd1 := opNorm_diagonal_le f₁ hB₁ hf₁
    have hd2 := opNorm_diagonal_le f₂ hB₂ hf₂; have hd3 := opNorm_diagonal_le f₃ hB₃ hf₃
    calc ‖P‖ ≤ ‖Matrix.diagonal f₀‖ * ‖M₄‖ * ‖Matrix.diagonal f₃‖ * ‖M₃‖ * ‖Matrix.diagonal f₂‖ * ‖M₂‖ * ‖Matrix.diagonal f₁‖ := by
          dsimp only [P]
          repeat (refine (Matrix.l2_opNorm_mul _ _).trans ?_; gcongr)
      _ ≤ B₀ * ‖M₄‖ * B₃ * ‖M₃‖ * B₂ * ‖M₂‖ * B₁ := by gcongr
      _ = _ := by ring
  have hcs : ‖∑ a : Fin D, ∑ b : Fin D, M₁ b a * P a b‖ ≤ Real.sqrt (frobSq M₁) * Real.sqrt (frobSq P) := by
    refine Real.le_sqrt_of_sq_le ?_ |>.trans_eq (Real.sqrt_mul (frobSq_nonneg M₁) _)
    rw [← Fintype.sum_prod_type']
    have h1 : ‖∑ p : Fin D × Fin D, M₁ p.2 p.1 * P p.1 p.2‖ ≤ ∑ p : Fin D × Fin D, ‖M₁ p.2 p.1‖ * ‖P p.1 p.2‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => norm_mul (M₁ p.2 p.1) (P p.1 p.2))
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D × Fin D))
      (fun p => ‖M₁ p.2 p.1‖) (fun p => ‖P p.1 p.2‖)
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans_eq ?_)
    rw [frobSq, frobSq, Fintype.sum_prod_type (fun p : Fin D × Fin D => ‖M₁ p.2 p.1‖ ^ 2),
      Fintype.sum_prod_type (fun p : Fin D × Fin D => ‖P p.1 p.2‖ ^ 2)]
    congr 1; exact Finset.sum_comm
  have hPf : Real.sqrt (frobSq P) ≤ Real.sqrt (D : ℝ) * ‖P‖ := by
    rw [← Real.sqrt_sq (norm_nonneg P), ← Real.sqrt_mul hDpos.le]; exact Real.sqrt_le_sqrt (frobSq_le_dim_mul_opNorm_sq P)
  rw [hsum, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
  have hinv : (D : ℝ)⁻¹ * Real.sqrt (frobSq M₁) * Real.sqrt (D : ℝ) = Real.sqrt ((D : ℝ)⁻¹ * frobSq M₁) := by
    rw [Real.sqrt_mul (inv_nonneg.mpr hDpos.le), Real.sqrt_inv]
    have hne : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
    have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hDpos.le
    calc (D : ℝ)⁻¹ * Real.sqrt (frobSq M₁) * Real.sqrt (D : ℝ)
        = ((D : ℝ)⁻¹ * Real.sqrt (D : ℝ)) * Real.sqrt (frobSq M₁) := by ring
      _ = (Real.sqrt (D : ℝ))⁻¹ * Real.sqrt (frobSq M₁) := by congr 1; field_simp [hne]; exact hsq
  calc (D : ℝ)⁻¹ * ‖∑ a, ∑ b, M₁ b a * P a b‖
      ≤ (D : ℝ)⁻¹ * (Real.sqrt (frobSq M₁) * (Real.sqrt (D : ℝ) * ‖P‖)) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hPf (Real.sqrt_nonneg _))) (inv_nonneg.mpr hDpos.le)
    _ = Real.sqrt ((D : ℝ)⁻¹ * frobSq M₁) * ‖P‖ := by rw [← hinv]; ring
    _ ≤ Real.sqrt ((D : ℝ)⁻¹ * frobSq M₁) * (B₀ * B₁ * B₂ * B₃ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) :=
        mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem frobSq_mul_le {D : ℕ} (H A : Matrix (Fin D) (Fin D) ℂ) :
    frobSq (H * A) ≤ frobSq H * ‖A‖ ^ 2 := by
  have hcn : ‖Aᴴ‖ ≤ ‖A‖ := by have := Matrix.l2_opNorm_conjTranspose A; linarith
  have hrow (i : Fin D) : ∑ j : Fin D, ‖(H * A) i j‖ ^ 2 ≤ (∑ k : Fin D, ‖H i k‖ ^ 2) * ‖A‖ ^ 2 := by
    let v : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 (fun k => star (H i k))
    let T : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D) :=
      (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) Aᴴ
    have hle := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg v)) |>.mpr (T.le_opNorm v)
    rw [mul_pow, ← Matrix.l2_opNorm_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hle
    have h1 : ∑ j : Fin D, ‖(H * A) i j‖ ^ 2 = ∑ j : Fin D, ‖(T v).ofLp j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        have hc : (T v).ofLp j = star ((H * A) i j) := by
          simp only [T, v, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul']; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hc, norm_star]
    have h2 : ∑ k : Fin D, ‖v.ofLp k‖ ^ 2 = ∑ k : Fin D, ‖H i k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by simp [v]
    rw [h1, ← h2]
    exact hle.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcn 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (mul_comm _ _))
  rw [frobSq, frobSq, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hrow i

theorem abs_trace_mul_le_frobSq {D : ℕ} (X Y : Matrix (Fin D) (Fin D) ℂ) :
    ‖∑ a : Fin D, ∑ b : Fin D, X b a * Y a b‖ ≤ Real.sqrt (frobSq X) * Real.sqrt (frobSq Y) := by
  refine Real.le_sqrt_of_sq_le ?_ |>.trans_eq (Real.sqrt_mul (frobSq_nonneg X) _)
  rw [← Fintype.sum_prod_type']
  have h1 : ‖∑ p : Fin D × Fin D, X p.2 p.1 * Y p.1 p.2‖ ≤ ∑ p : Fin D × Fin D, ‖X p.2 p.1‖ * ‖Y p.1 p.2‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ => norm_mul (X p.2 p.1) (Y p.1 p.2))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin D × Fin D => ‖X p.2 p.1‖)
      (fun p : Fin D × Fin D => ‖Y p.1 p.2‖)).trans_eq ?_)
  rw [frobSq, frobSq, Fintype.sum_prod_type (fun p : Fin D × Fin D => ‖X p.2 p.1‖ ^ 2),
    Fintype.sum_prod_type (fun p : Fin D × Fin D => ‖Y p.1 p.2‖ ^ 2)]
  congr 1; exact Finset.sum_comm

private theorem trace_fourCycle_eq {D : ℕ} (f₀ f₁ f₂ f₃ : Fin D → ℂ) (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    (∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
    Matrix.trace (Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁ * M₁) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring

private theorem frobSq_chain_le {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (f : Fin D → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖f i‖ ≤ B) : Real.sqrt (frobSq (H * Matrix.diagonal f)) ≤ Real.sqrt (frobSq H) * B := by
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (frobSq_nonneg H)]
  exact Real.sqrt_le_sqrt ((frobSq_mul_le H _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (opNorm_diagonal_le f hB hf) 2) (frobSq_nonneg H)))

/-- Rank-1 four-cycle two-Frobenius adjacent (`M₁, M₂` in Frobenius, `M₃, M₄` in op-norm). -/
theorem norm_rankOne_fourCycle_frob01 {D : ℕ} (hD : 0 < D) (f₀ f₁ f₂ f₃ : Fin D → ℂ)
    {B₀ B₁ B₂ B₃ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₀ : ∀ i, ‖f₀ i‖ ≤ B₀) (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
      B₀ * B₁ * B₂ * B₃ * ((D : ℝ)⁻¹ * Real.sqrt (frobSq M₁) * Real.sqrt (frobSq M₂) * ‖M₃‖ * ‖M₄‖) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let X := M₁ * Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂
  let Y := M₂ * Matrix.diagonal f₁
  have htr : Matrix.trace (Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁ * M₁) =
      ∑ a, ∑ b, X b a * Y a b := by
    rw [Matrix.trace_mul_comm]
    have hXY : M₁ * (Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁) = X * Y := by
      simp only [X, Y, Matrix.mul_assoc]
    rw [hXY, Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_comm
  have hmul : ∀ (U V : Matrix (Fin D) (Fin D) ℂ), Real.sqrt (frobSq (U * V)) ≤ Real.sqrt (frobSq U) * ‖V‖ := fun U V => by
    rw [← Real.sqrt_sq (norm_nonneg V), ← Real.sqrt_mul (frobSq_nonneg U)]; exact Real.sqrt_le_sqrt (frobSq_mul_le U V)
  have hX : Real.sqrt (frobSq X) ≤ Real.sqrt (frobSq M₁) * B₀ * ‖M₄‖ * B₃ * ‖M₃‖ * B₂ :=
    calc Real.sqrt (frobSq X) ≤ Real.sqrt (frobSq (M₁ * Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃)) * B₂ := frobSq_chain_le _ f₂ hB₂ hf₂
      _ ≤ Real.sqrt (frobSq (M₁ * Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃)) * ‖M₃‖ * B₂ := by gcongr; exact hmul _ _
      _ ≤ Real.sqrt (frobSq (M₁ * Matrix.diagonal f₀ * M₄)) * B₃ * ‖M₃‖ * B₂ := by gcongr; exact frobSq_chain_le _ f₃ hB₃ hf₃
      _ ≤ Real.sqrt (frobSq (M₁ * Matrix.diagonal f₀)) * ‖M₄‖ * B₃ * ‖M₃‖ * B₂ := by gcongr; exact hmul _ _
      _ ≤ _ := by gcongr; exact frobSq_chain_le _ f₀ hB₀ hf₀
  have hY : Real.sqrt (frobSq Y) ≤ Real.sqrt (frobSq M₂) * B₁ := frobSq_chain_le _ f₁ hB₁ hf₁
  rw [trace_fourCycle_eq, htr, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
  calc (D : ℝ)⁻¹ * ‖∑ a, ∑ b, X b a * Y a b‖
      ≤ (D : ℝ)⁻¹ * (Real.sqrt (frobSq X) * Real.sqrt (frobSq Y)) := mul_le_mul_of_nonneg_left (abs_trace_mul_le_frobSq X Y) (by positivity)
    _ ≤ (D : ℝ)⁻¹ * ((Real.sqrt (frobSq M₁) * B₀ * ‖M₄‖ * B₃ * ‖M₃‖ * B₂) * (Real.sqrt (frobSq M₂) * B₁)) := by gcongr
    _ = _ := by ring

/-- Rank-1 four-cycle two-Frobenius opposite (`M₁, M₃` in Frobenius, `M₂, M₄` in op-norm). -/
theorem norm_rankOne_fourCycle_frob02 {D : ℕ} (hD : 0 < D) (f₀ f₁ f₂ f₃ : Fin D → ℂ)
    {B₀ B₁ B₂ B₃ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₀ : ∀ i, ‖f₀ i‖ ≤ B₀) (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
      B₀ * B₁ * B₂ * B₃ * ((D : ℝ)⁻¹ * Real.sqrt (frobSq M₁) * ‖M₂‖ * Real.sqrt (frobSq M₃) * ‖M₄‖) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let X := M₁ * Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃
  let Y := M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁
  have htr : Matrix.trace (Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁ * M₁) =
      ∑ a, ∑ b, X b a * Y a b := by
    rw [Matrix.trace_mul_comm]
    have hXY : M₁ * (Matrix.diagonal f₀ * M₄ * Matrix.diagonal f₃ * M₃ * Matrix.diagonal f₂ * M₂ * Matrix.diagonal f₁) = X * Y := by
      simp only [X, Y, Matrix.mul_assoc]
    rw [hXY, Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_comm
  have hmul : ∀ (U V : Matrix (Fin D) (Fin D) ℂ), Real.sqrt (frobSq (U * V)) ≤ Real.sqrt (frobSq U) * ‖V‖ := fun U V => by
    rw [← Real.sqrt_sq (norm_nonneg V), ← Real.sqrt_mul (frobSq_nonneg U)]; exact Real.sqrt_le_sqrt (frobSq_mul_le U V)
  have hX : Real.sqrt (frobSq X) ≤ Real.sqrt (frobSq M₁) * B₀ * ‖M₄‖ * B₃ :=
    calc Real.sqrt (frobSq X) ≤ Real.sqrt (frobSq (M₁ * Matrix.diagonal f₀ * M₄)) * B₃ := frobSq_chain_le _ f₃ hB₃ hf₃
      _ ≤ Real.sqrt (frobSq (M₁ * Matrix.diagonal f₀)) * ‖M₄‖ * B₃ := by gcongr; exact hmul _ _
      _ ≤ _ := by gcongr; exact frobSq_chain_le _ f₀ hB₀ hf₀
  have hY : Real.sqrt (frobSq Y) ≤ Real.sqrt (frobSq M₃) * B₂ * ‖M₂‖ * B₁ :=
    calc Real.sqrt (frobSq Y) ≤ Real.sqrt (frobSq (M₃ * Matrix.diagonal f₂ * M₂)) * B₁ := frobSq_chain_le _ f₁ hB₁ hf₁
      _ ≤ Real.sqrt (frobSq (M₃ * Matrix.diagonal f₂)) * ‖M₂‖ * B₁ := by gcongr; exact hmul _ _
      _ ≤ _ := by gcongr; exact frobSq_chain_le _ f₂ hB₂ hf₂
  rw [trace_fourCycle_eq, htr, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
  calc (D : ℝ)⁻¹ * ‖∑ a, ∑ b, X b a * Y a b‖
      ≤ (D : ℝ)⁻¹ * (Real.sqrt (frobSq X) * Real.sqrt (frobSq Y)) := mul_le_mul_of_nonneg_left (abs_trace_mul_le_frobSq X Y) (by positivity)
    _ ≤ (D : ℝ)⁻¹ * ((Real.sqrt (frobSq M₁) * B₀ * ‖M₄‖ * B₃) * (Real.sqrt (frobSq M₃) * B₂ * ‖M₂‖ * B₁)) := by gcongr
    _ = _ := by ring

/-- Universal `HsHead` norm lift from a uniform per-coordinate bound `‖f m‖ ≤ B`. -/
theorem norm_toSubEquiv_symm_hermCyclicProj_le (s h : ℕ) (f : HeadIdx4 h → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ m : HeadIdx4 h, ‖f m‖ ≤ B) :
    ‖(HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h f, hermCyclicProj_mem h f⟩‖ ≤
      ((h : ℝ) + 1) ^ (4 * s + 4) * B := by
  have hle_h : ∀ (m : HeadIdx4 h) (i : Fin 4), m.val i ≤ h := fun m i =>
    le_trans (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
  have hstd : ∀ m : HeadIdx4 h, stdWeight s m.val ≤ ((h : ℝ) + 1) ^ (4 * s) := fun m => by
    unfold stdWeight
    calc ∏ i : Fin 4, ((m.val i : ℝ) + 1) ^ s
        ≤ ∏ _i : Fin 4, ((h : ℝ) + 1) ^ s := Finset.prod_le_prod (fun _ _ => by positivity)
          fun i _ => pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (hle_h m i) 1) s
      _ = ((h : ℝ) + 1) ^ (4 * s) := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
  have hcard : ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) ≤ ((h : ℝ) + 1) ^ 4 := by
    let emb : HeadIdx4 h → (Fin 4 → Fin (h + 1)) := fun m i => ⟨m.val i, Nat.lt_succ_of_le (hle_h m i)⟩
    exact_mod_cast (Fintype.card_le_of_injective emb fun _ _ hab =>
      Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))).trans_eq (by simp)
  have hproj : ∀ m : HeadIdx4 h, ‖hermCyclicProj h f m‖ ≤ B := fun m => by
    unfold hermCyclicProj; simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    have hs1 : ‖∑ k : Fin 4, f (cycPow4 h k m)‖ ≤ 4 * B :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hf _).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num))
    have hs2 : ‖∑ k : Fin 4, starRingEnd ℂ (f (cycPow4 h k (revHead4 h m)))‖ ≤ 4 * B := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∑ k : Fin 4, ‖starRingEnd ℂ (f (cycPow4 h k (revHead4 h m)))‖ ≤ ∑ _k : Fin 4, B :=
        Finset.sum_le_sum fun k _ => by rw [Complex.norm_conj]; exact hf _
      refine hle.trans_eq ?_; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    linarith [norm_add_le (∑ k : Fin 4, f (cycPow4 h k m)) (∑ k : Fin 4, starRingEnd ℂ (f (cycPow4 h k (revHead4 h m))))]
  change hsNorm s (hermCyclicProj h f) ≤ _; unfold hsNorm hsNormSq
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ m : HeadIdx4 h, stdWeight s m.val ^ 2 * ‖hermCyclicProj h f m‖ ^ 2
      ≤ ∑ _m : HeadIdx4 h, (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 := Finset.sum_le_sum fun m _ => by
        have : 0 ≤ stdWeight s m.val := Finset.prod_nonneg fun _ _ => by positivity
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hstd m) (hproj m) (norm_nonneg _) (by positivity)) 2
    _ = ((Finset.univ : Finset (HeadIdx4 h)).card : ℝ) * (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((h : ℝ) + 1) ^ 4 * (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ ((h : ℝ) + 1) ^ 8 * (((h : ℝ) + 1) ^ (4 * s) * B) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by decide)) (sq_nonneg _)
    _ = (((h : ℝ) + 1) ^ (4 * s + 4) * B) ^ 2 := by ring

/-- Wall Chebyshev radius `R_wall = exp(arcosh(wall lam / bohrRawRadius lam)) ≥ 1`. -/
def polyWallR (lam : ℝ) : ℝ :=
  Real.exp (Real.arcosh (wall lam / bohrRawRadius lam))

theorem polyWallR_ge_one {lam : ℝ} (hl : 0 < lam) : 1 ≤ polyWallR lam :=
  Real.one_le_exp (Real.arcosh_nonneg ((one_le_div (WallInverse.radius_pos hl)).mpr (WallInverse.band_inside hl).le))

/-- Single unified wall-separated transfer: ANY rank-1 four-cycle estimate with price `K ≥ 0`
immediately lifts to `polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄` on `order lam w` (`|w p| ≤ wall lam`). -/
theorem polyFourCycleObs4_of_rankOne_bound {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_pw : ℝ, 0 < C_pw ∧
      ∀ {D : ℕ} (h : ℕ) {w : Fin D → ℝ}, order lam w →
        ∀ (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) {K : ℝ}, 0 ≤ K →
          (∀ (f₀ f₁ f₂ f₃ : Fin D → ℂ) {B₀ B₁ B₂ B₃ : ℝ},
            0 ≤ B₀ → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ →
            (∀ i, ‖f₀ i‖ ≤ B₀) → (∀ i, ‖f₁ i‖ ≤ B₁) → (∀ i, ‖f₂ i‖ ≤ B₂) → (∀ i, ‖f₃ i‖ ≤ B₃) →
            ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
              f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤ B₀ * B₁ * B₂ * B₃ * K) →
          ‖polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄‖ ≤
            C_pw * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * K := by
  obtain ⟨hsup, _, hhas⟩ := nativeGKernel_wall_separated hl
  have hB_pos : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  let K_sup : ℝ := ∑' p : WallIdx, wallGCoeff hl p * wallGBd lam p ^ 2
  have hKsup_nn : 0 ≤ K_sup := tsum_nonneg fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
  let C_q : ℝ := (canonicalHeatPochhammer lam ^ 3)⁻¹
  refine ⟨K_sup ^ 4 * C_q ^ 4 + 1, by positivity, fun {D} h {w} hw M₁ M₂ M₃ M₄ {K} hK hrc => ?_⟩
  have hR1 := polyWallR_ge_one hl
  have hnn : ∀ p : WallIdx, 0 ≤ wallGCoeff hl p * wallGBd lam p ^ 2 := fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
  have h2 := hsup.mul_of_nonneg hsup hnn hnn
  have h3 := hsup.mul_of_nonneg h2 hnn (fun q => mul_nonneg (hnn q.1) (hnn q.2))
  have h4 := hsup.mul_of_nonneg h3 hnn (fun q => mul_nonneg (hnn q.1) (mul_nonneg (hnn q.2.1) (hnn q.2.2)))
  have h4_sum : ∑' q : WallIdx × WallIdx × WallIdx × WallIdx,
      (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
      (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2) = K_sup ^ 4 := by
    have hr : (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
        (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
        (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) =
        fun q => (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * ((wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
          ((wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2))) :=
      funext fun _ => by ring
    rw [hr, h4.tsum_prod]; simp_rw [tsum_mul_left, h3.tsum_prod, tsum_mul_left, h2.tsum_prod, tsum_mul_left, tsum_mul_right]; ring
  let Mterm := (C_q * ((h : ℝ) + 1) * polyWallR lam ^ h) ^ 4 * K
  have hcoord : ∀ m : HeadIdx4 h, ‖polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ m‖ ≤ K_sup ^ 4 * Mterm := fun m => by
    have hhas_abs : ∀ u v : Fin D,
        HasSum (fun p : WallIdx => ((wallGCoeff hl p * wallGFun lam p (w u) * wallGFun lam p (w v) : ℝ) : ℂ))
          ((nativeGKernel lam (w u) (w v) : ℝ) : ℂ) ∧
        Summable (fun p : WallIdx => ‖((wallGCoeff hl p * wallGFun lam p (w u) * wallGFun lam p (w v) : ℝ) : ℂ)‖) := fun u v => by
      refine ⟨Complex.ofRealCLM.hasSum (hhas (w u) (w v) (hw u) (hw v)),
        hsup.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wallGCoeff_nonneg hl p)]
      have h1 := wallGFun_abs_le hl p (hw u); have h2' := wallGFun_abs_le hl p (hw v)
      have hb := wallGBd_nonneg lam p; have hc := wallGCoeff_nonneg hl p
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2' (abs_nonneg _) hb) hc
    have hpt : ∀ a b c e : Fin D,
        HasSum (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
            ((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
            (((wallGFun lam q.1 (w a) * wallGFun lam q.2.2.2 (w a) * orthoQHermitePoly lam (m.val 0) (w a) : ℝ) : ℂ) *
             ((wallGFun lam q.1 (w b) * wallGFun lam q.2.1 (w b) * orthoQHermitePoly lam (m.val 1) (w b) : ℝ) : ℂ) *
             ((wallGFun lam q.2.1 (w c) * wallGFun lam q.2.2.1 (w c) * orthoQHermitePoly lam (m.val 2) (w c) : ℝ) : ℂ) *
             ((wallGFun lam q.2.2.1 (w e) * wallGFun lam q.2.2.2 (w e) * orthoQHermitePoly lam (m.val 3) (w e) : ℝ) : ℂ) *
             M₁ b a * M₂ c b * M₃ e c * M₄ a e))
          (polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e) := fun a b c e => by
      let g (u v : Fin D) (p : WallIdx) : ℂ := ((wallGCoeff hl p * wallGFun lam p (w u) * wallGFun lam p (w v) : ℝ) : ℂ)
      have hts (u v : Fin D) : ((nativeGKernel lam (w u) (w v) : ℝ) : ℂ) = ∑' p, g u v p := (hhas_abs u v).1.tsum_eq.symm
      have hsn (u v : Fin D) : Summable (fun p => ‖g u v p‖) := (hhas_abs u v).2
      have hs34 : Summable (fun q : WallIdx × WallIdx => ‖g c e q.1 * g e a q.2‖) :=
        ((hsn c e).mul_of_nonneg (hsn e a) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun q => (norm_mul _ _).symm
      have hs234 : Summable (fun q : WallIdx × WallIdx × WallIdx => ‖g b c q.1 * (g c e q.2.1 * g e a q.2.2)‖) :=
        ((hsn b c).mul_of_nonneg hs34 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun q => (norm_mul _ _).symm
      have hs1234 : Summable (fun q : WallIdx × WallIdx × WallIdx × WallIdx => ‖g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2))‖) :=
        ((hsn a b).mul_of_nonneg hs234 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun q => (norm_mul _ _).symm
      have heq_p : ((nativeGKernel lam (w a) (w b) : ℝ) : ℂ) * (((nativeGKernel lam (w b) (w c) : ℝ) : ℂ) *
            (((nativeGKernel lam (w c) (w e) : ℝ) : ℂ) * ((nativeGKernel lam (w e) (w a) : ℝ) : ℂ))) =
          ∑' q : WallIdx × WallIdx × WallIdx × WallIdx, g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2)) := by
        rw [hts a b, hts b c, hts c e, hts e a,
          tsum_mul_tsum_of_summable_norm (hsn c e) (hsn e a),
          tsum_mul_tsum_of_summable_norm (hsn b c) hs34,
          tsum_mul_tsum_of_summable_norm (hsn a b) hs234]
      have p1 : HasSum (fun q : WallIdx × WallIdx × WallIdx × WallIdx => g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2)))
          (((nativeGKernel lam (w a) (w b) : ℝ) : ℂ) * (((nativeGKernel lam (w b) (w c) : ℝ) : ℂ) *
            (((nativeGKernel lam (w c) (w e) : ℝ) : ℂ) * ((nativeGKernel lam (w e) (w a) : ℝ) : ℂ)))) := by
        rw [heq_p]; exact hs1234.of_norm.hasSum
      have hval_eq : (((nativeGKernel lam (w a) (w b) : ℝ) : ℂ) * (((nativeGKernel lam (w b) (w c) : ℝ) : ℂ) *
            (((nativeGKernel lam (w c) (w e) : ℝ) : ℂ) * ((nativeGKernel lam (w e) (w a) : ℝ) : ℂ)))) *
            ((((orthoQHermitePoly lam (m.val 0) (w a) * orthoQHermitePoly lam (m.val 1) (w b) *
              orthoQHermitePoly lam (m.val 2) (w c) * orthoQHermitePoly lam (m.val 3) (w e) : ℝ) : ℂ)) *
              M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
            polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e := by
        unfold polyProfileTensor physicalEdgeTensor polyProfileVal
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; push_cast; ring
      rw [← hval_eq]
      exact (p1.mul_right _).congr_fun fun q => by dsimp only [g]; push_cast; ring
    have hsum_all := HasSum.mul_left ((D : ℝ)⁻¹ : ℂ)
      (hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun a _ =>
        hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun b _ =>
          hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun c _ =>
            hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun e _ => hpt a b c e)
    rw [show polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ m = ∑' q, _ from hsum_all.tsum_eq.symm]
    have hbd : ∀ q : WallIdx × WallIdx × WallIdx × WallIdx,
        ‖((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e, _‖ ≤
          ((wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
           (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) * Mterm := fun q => by
      have hpull : ((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e,
          ((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
            (((wallGFun lam q.1 (w a) * wallGFun lam q.2.2.2 (w a) * orthoQHermitePoly lam (m.val 0) (w a) : ℝ) : ℂ) *
             ((wallGFun lam q.1 (w b) * wallGFun lam q.2.1 (w b) * orthoQHermitePoly lam (m.val 1) (w b) : ℝ) : ℂ) *
             ((wallGFun lam q.2.1 (w c) * wallGFun lam q.2.2.1 (w c) * orthoQHermitePoly lam (m.val 2) (w c) : ℝ) : ℂ) *
             ((wallGFun lam q.2.2.1 (w e) * wallGFun lam q.2.2.2 (w e) * orthoQHermitePoly lam (m.val 3) (w e) : ℝ) : ℂ) *
             M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
          ((wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2 : ℝ) : ℂ) *
            (((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
              ((wallGFun lam q.1 (w a) * wallGFun lam q.2.2.2 (w a) * orthoQHermitePoly lam (m.val 0) (w a) : ℝ) : ℂ) *
              ((wallGFun lam q.1 (w b) * wallGFun lam q.2.1 (w b) * orthoQHermitePoly lam (m.val 1) (w b) : ℝ) : ℂ) *
              ((wallGFun lam q.2.1 (w c) * wallGFun lam q.2.2.1 (w c) * orthoQHermitePoly lam (m.val 2) (w c) : ℝ) : ℂ) *
              ((wallGFun lam q.2.2.1 (w e) * wallGFun lam q.2.2.2 (w e) * orthoQHermitePoly lam (m.val 3) (w e) : ℝ) : ℂ) *
              M₁ b a * M₂ c b * M₃ e c * M₄ a e) := by
        simp only [← Finset.mul_sum]; ring
      rw [hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
        have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
        have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity)]
      have hfb : ∀ (p₁ p₂ : WallIdx) (k : Fin 4) (u : Fin D),
          ‖((wallGFun lam p₁ (w u) * wallGFun lam p₂ (w u) * orthoQHermitePoly lam (m.val k) (w u) : ℝ) : ℂ)‖ ≤
            wallGBd lam p₁ * wallGBd lam p₂ * (C_q * ((h : ℝ) + 1) * polyWallR lam ^ h) := fun p₁ p₂ k u => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
        have hmk : m.val k ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
        have hp := (orthoQHermitePoly_box_bounds hl (WallInverse.band_inside hl).le (m.val k)).1 (hw u)
        have hp' : |orthoQHermitePoly lam (m.val k) (w u)| ≤ C_q * ((h : ℝ) + 1) * polyWallR lam ^ h :=
          hp.trans (by
            have h1 : (m.val k : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
            have h2 : polyWallR lam ^ m.val k ≤ polyWallR lam ^ h := pow_le_pow_right₀ hR1 hmk
            change C_q * ((m.val k : ℝ) + 1) * polyWallR lam ^ m.val k ≤ _; gcongr)
        have h1 := wallGFun_abs_le hl p₁ (hw u); have h2' := wallGFun_abs_le hl p₂ (hw u)
        have hb1 := wallGBd_nonneg lam p₁; have hb2 := wallGBd_nonneg lam p₂; gcongr
      have hest := hrc _ _ _ _
        (mul_nonneg (mul_nonneg (wallGBd_nonneg lam _) (wallGBd_nonneg lam _)) (by positivity))
        (mul_nonneg (mul_nonneg (wallGBd_nonneg lam _) (wallGBd_nonneg lam _)) (by positivity))
        (mul_nonneg (mul_nonneg (wallGBd_nonneg lam _) (wallGBd_nonneg lam _)) (by positivity))
        (mul_nonneg (mul_nonneg (wallGBd_nonneg lam _) (wallGBd_nonneg lam _)) (by positivity))
        (hfb q.1 q.2.2.2 0) (hfb q.1 q.2.1 1) (hfb q.2.1 q.2.2.1 2) (hfb q.2.2.1 q.2.2.2 3)
      exact (mul_le_mul_of_nonneg_left hest (by
        have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
        have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity)).trans_eq
        (by dsimp only [Mterm]; ring)
    have hmaj : Summable (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
        ((wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
         (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) * Mterm) :=
      (h4.congr fun q => by ring).mul_right Mterm
    exact (norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd)).trans
      ((Summable.tsum_le_tsum hbd (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd) hmaj).trans_eq
        (by rw [tsum_mul_right, h4_sum]))
  refine (norm_toSubEquiv_symm_hermCyclicProj_le s h _ (B := K_sup ^ 4 * Mterm) (by positivity) hcoord).trans ?_
  have h1 : K_sup ^ 4 * C_q ^ 4 ≤ K_sup ^ 4 * C_q ^ 4 + 1 := by linarith
  have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) * (K_sup ^ 4 * Mterm) =
      (K_sup ^ 4 * C_q ^ 4) * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * K := by
    dsimp only [Mterm]
    calc ((h : ℝ) + 1) ^ (4 * s + 4) * (K_sup ^ 4 * ((C_q * ((h : ℝ) + 1) * polyWallR lam ^ h) ^ 4 * K))
        = (K_sup ^ 4 * C_q ^ 4) * (((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 4) * (polyWallR lam ^ h) ^ 4 * K := by ring
      _ = _ := by rw [← pow_add, ← pow_mul, show 4 * s + 4 + 4 = 4 * s + 8 by omega, mul_comm h 4]
  rw [hrew]; gcongr

/-- Crude chamber-box bound on `[-chamber lam, chamber lam]` for the exponentially rare set `rareParam`. -/
theorem nativeGKernel_chamber_bound {lam : ℝ} (hl : 0 < lam) :
    ∃ M_G : ℝ, 0 < M_G ∧ ∀ x y : ℝ, |x| ≤ chamber lam → |y| ≤ chamber lam →
      |nativeGKernel lam x y| ≤ M_G := by
  have hcomp : IsCompact (Set.Icc (-chamber lam) (chamber lam) ×ˢ Set.Icc (-chamber lam) (chamber lam)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (Real.continuous_sqrt.comp ((patch_smooth hl).continuous)).continuousOn
  refine ⟨max C 0 + 1, by positivity, fun x y hx hy => ?_⟩
  have hcw : chamber lam ≤ window lam := chamber_fits lam
  have hpm := patch_matches hl (hx.trans hcw) (hy.trans hcw)
  have h := hC (x, y) ⟨abs_le.mp hx, abs_le.mp hy⟩
  simp only [Function.comp_apply, Real.norm_eq_abs, Function.uncurry] at h
  unfold nativeGKernel; rw [← hpm]
  exact h.trans (by linarith [le_max_left C 0])

end PolyAndCycleBounds

/-! ### Section 1b: Four-Cycle Instantiations, Telescoping, and Chamber/Clamp Bridges -/

section CycleCorollaries

theorem norm_rankOne_fourCycle_opNorm {D : ℕ} (hD : 0 < D)
    (f₀ f₁ f₂ f₃ : Fin D → ℂ) {B₀ B₁ B₂ B₃ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hf₀ : ∀ i, ‖f₀ i‖ ≤ B₀) (hf₁ : ∀ i, ‖f₁ i‖ ≤ B₁) (hf₂ : ∀ i, ‖f₂ i‖ ≤ B₂) (hf₃ : ∀ i, ‖f₃ i‖ ≤ B₃)
    (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ) :
    ‖((D : ℝ)⁻¹ : ℂ) * ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
      f₀ a * f₁ b * f₂ c * f₃ e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
      B₀ * B₁ * B₂ * B₃ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hf : Real.sqrt ((D : ℝ)⁻¹ * frobSq M₁) ≤ ‖M₁‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg M₁, ?_⟩
    exact (mul_le_mul_of_nonneg_left (frobSq_le_dim_mul_opNorm_sq M₁) (inv_nonneg.mpr hDpos.le)).trans_eq
      (by field_simp [hDpos.ne'])
  exact (norm_rankOne_fourCycle_frob0 hD f₀ f₁ f₂ f₃ hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ M₁ M₂ M₃ M₄).trans
    (by gcongr)

theorem polyFourCycleObs4_sub_left {lam : ℝ} {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (A₁ A₂ B C E : Matrix (Fin D) (Fin D) ℂ) :
    polyFourCycleObs4 lam w s h A₁ B C E - polyFourCycleObs4 lam w s h A₂ B C E =
      polyFourCycleObs4 lam w s h (A₁ - A₂) B C E := by
  have hadd := (polyFourCycleObs4_add lam w s h B C E A₂ (A₁ - A₂)).1
  rw [add_sub_cancel] at hadd; exact sub_eq_of_eq_add' hadd

theorem polyFourCycleObs4_telescope4 {lam : ℝ} {D : ℕ} (w : Fin D → ℝ) (s h : ℕ)
    (A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : Matrix (Fin D) (Fin D) ℂ) :
    polyFourCycleObs4 lam w s h A₀ A₁ A₂ A₃ - polyFourCycleObs4 lam w s h B₀ B₁ B₂ B₃ =
      polyFourCycleObs4 lam w s h (A₀ - B₀) A₁ A₂ A₃ +
      polyFourCycleObs4 lam w s h B₀ (A₁ - B₁) A₂ A₃ +
      polyFourCycleObs4 lam w s h B₀ B₁ (A₂ - B₂) A₃ +
      polyFourCycleObs4 lam w s h B₀ B₁ B₂ (A₃ - B₃) := by
  have t (k : ℕ) := polyFourCycleObs4_sub_left (lam := lam) w s h
  have s0 := polyFourCycleObs4_sub_left (lam := lam) w s h A₀ B₀ A₁ A₂ A₃
  have s1 : polyFourCycleObs4 lam w s h B₀ A₁ A₂ A₃ - polyFourCycleObs4 lam w s h B₀ B₁ A₂ A₃ =
      polyFourCycleObs4 lam w s h B₀ (A₁ - B₁) A₂ A₃ := by
    have ha := (polyFourCycleObs4_add lam w s h B₀ A₂ A₃ B₁ (A₁ - B₁)).2.1
    rw [add_sub_cancel] at ha; exact sub_eq_of_eq_add' ha
  have s2 : polyFourCycleObs4 lam w s h B₀ B₁ A₂ A₃ - polyFourCycleObs4 lam w s h B₀ B₁ B₂ A₃ =
      polyFourCycleObs4 lam w s h B₀ B₁ (A₂ - B₂) A₃ := by
    have ha := (polyFourCycleObs4_add lam w s h B₀ B₁ A₃ B₂ (A₂ - B₂)).2.2.1
    rw [add_sub_cancel] at ha; exact sub_eq_of_eq_add' ha
  have s3 : polyFourCycleObs4 lam w s h B₀ B₁ B₂ A₃ - polyFourCycleObs4 lam w s h B₀ B₁ B₂ B₃ =
      polyFourCycleObs4 lam w s h B₀ B₁ B₂ (A₃ - B₃) := by
    have ha := (polyFourCycleObs4_add lam w s h B₀ B₁ B₂ B₃ (A₃ - B₃)).2.2.2
    rw [add_sub_cancel] at ha; exact sub_eq_of_eq_add' ha
  rw [← s0, ← s1, ← s2, ← s3]; abel

/-- Crude `D³` chamber-box bound on `|w p| ≤ chamber lam` (used only on `rareParam` and integrability). -/
theorem polyFourCycleObs4_chamber_bound {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_ch : ℝ, 0 < C_ch ∧
      ∀ {D : ℕ} (_hD : 0 < D) (h : ℕ) {w : Fin D → ℝ}, (∀ p, |w p| ≤ chamber lam) →
        ∀ (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ),
          ‖polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄‖ ≤
            C_ch * (D : ℝ) ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h) *
              (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
  obtain ⟨M_G, hMG, hGbd⟩ := nativeGKernel_chamber_bound hl
  let C_q : ℝ := (canonicalHeatPochhammer lam ^ 3)⁻¹
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  have hR1 := chamberChebR_ge_one hl
  refine ⟨M_G ^ 4 * C_q ^ 4 + 1, by positivity, fun {D} hD h {w} hw M₁ M₂ M₃ M₄ => ?_⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  let K : ℝ := (D : ℝ) ^ 3 * (M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4) *
    (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)
  refine (norm_toSubEquiv_symm_hermCyclicProj_le s h _ (B := K) (by positivity) fun m => ?_).trans ?_
  · unfold polyFourCycleCoord4
    rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le)]
    have hpt (a b c e : Fin D) :
        ‖polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
          M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
      unfold polyProfileTensor physicalEdgeTensor polyProfileVal
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hg1 := hGbd _ _ (hw a) (hw b); have hg2 := hGbd _ _ (hw b) (hw c)
      have hg3 := hGbd _ _ (hw c) (hw e); have hg4 := hGbd _ _ (hw e) (hw a)
      have hp (k : Fin 4) (u : Fin D) : |orthoQHermitePoly lam (m.val k) (w u)| ≤
          C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h := by
        have hmk : m.val k ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
          (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
        have hb := (orthoQHermitePoly_box_bounds hl (bohrRawRadius_lt_chamber hl).le (m.val k)).1 (hw u)
        have h1 : (m.val k : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
        have h2 : chamberChebR lam ^ m.val k ≤ chamberChebR lam ^ h := pow_le_pow_right₀ hR1 hmk
        exact hb.trans (by change C_q * ((m.val k : ℝ) + 1) * chamberChebR lam ^ m.val k ≤ _; gcongr)
      have hm1 := opNorm_entry_le M₁ b a; have hm2 := opNorm_entry_le M₂ c b
      have hm3 := opNorm_entry_le M₃ e c; have hm4 := opNorm_entry_le M₄ a e
      have h0 := hp 0 a; have h1' := hp 1 b; have h2' := hp 2 c; have h3' := hp 3 e
      calc _ ≤ (M_G * M_G * M_G * M_G) *
              ((C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) *
               (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h)) *
              ‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖ := by gcongr
        _ = _ := by ring
    have hs4 : ‖∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D,
          polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤
        (D : ℝ) ^ 4 * (M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)) := by
      let Bpt := M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)
      have h3 (a b c : Fin D) : ‖∑ e : Fin D, polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤ (D : ℝ) * Bpt :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => hpt a b c e).trans_eq (by simp [Finset.sum_const, Bpt]))
      have h2 (a b : Fin D) : ‖∑ c : Fin D, ∑ e : Fin D, polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤ (D : ℝ) * ((D : ℝ) * Bpt) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => h3 a b c).trans_eq (by simp [Finset.sum_const]))
      have h1 (a : Fin D) : ‖∑ b : Fin D, ∑ c : Fin D, ∑ e : Fin D, polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e * M₁ b a * M₂ c b * M₃ e c * M₄ a e‖ ≤ (D : ℝ) * ((D : ℝ) * ((D : ℝ) * Bpt)) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => h2 a b).trans_eq (by simp [Finset.sum_const]))
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => h1 a).trans_eq (by simp [Finset.sum_const, Bpt]; ring))
    exact (mul_le_mul_of_nonneg_left hs4 (inv_nonneg.mpr hDpos.le)).trans_eq (by dsimp only [K]; field_simp [hDpos.ne'])
  · dsimp only [K]
    have h1 : M_G ^ 4 * C_q ^ 4 ≤ M_G ^ 4 * C_q ^ 4 + 1 := by linarith
    have hrew : ((h : ℝ) + 1) ^ (4 * s + 4) * ((D : ℝ) ^ 3 * (M_G ^ 4 * (C_q * ((h : ℝ) + 1) * chamberChebR lam ^ h) ^ 4) *
        (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)) =
        (M_G ^ 4 * C_q ^ 4) * (D : ℝ) ^ 3 * ((h : ℝ) + 1) ^ (4 * s + 8) * chamberChebR lam ^ (4 * h) *
          (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
      calc _ = (M_G ^ 4 * C_q ^ 4) * (D : ℝ) ^ 3 * (((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 4) *
              (chamberChebR lam ^ h) ^ 4 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by ring
        _ = _ := by rw [← pow_add, ← pow_mul, show 4 * s + 4 + 4 = 4 * s + 8 by omega, mul_comm h 4]
    rw [hrew]; gcongr

/-- Wall-level bridge between uncut `polyFourCycleObs4 lam w` and clamped `rawFourCycleObs4 lam w`,
charged directly by `√(D⁻¹ ∑ |w p - γ p|²)` against any `γ` inside `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
theorem polyFourCycleObs4_sub_raw_le {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_cl : ℝ, 0 < C_cl ∧
      ∀ {D : ℕ} (hD : 0 < D) (h : ℕ) {w : Fin D → ℝ}, order lam w →
        ∀ (γ : Fin D → ℝ), (∀ p, |γ p| ≤ bohrRawRadius lam) →
          ∀ (M₁ M₂ M₃ M₄ : Matrix (Fin D) (Fin D) ℂ),
            ‖polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄ - rawFourCycleObs4 lam w s h M₁ M₂ M₃ M₄‖ ≤
              C_cl * ((h : ℝ) + 1) ^ (4 * s + 11) * polyWallR lam ^ (4 * h) *
                Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |w p - γ p| ^ 2) * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by
  obtain ⟨hsup, _, hhas⟩ := nativeGKernel_wall_separated hl
  obtain ⟨C_pw, hCpw, hlift⟩ := polyFourCycleObs4_of_rankOne_bound hl s
  have ha := WallInverse.radius_pos hl
  have hwa : bohrRawRadius lam ≤ wall lam := (WallInverse.band_inside hl).le
  have hB : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hl).1
  let K_sup : ℝ := ∑' p : WallIdx, wallGCoeff hl p * wallGBd lam p ^ 2
  have hKsup_nn : 0 ≤ K_sup := tsum_nonneg fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
  let C_q : ℝ := (canonicalHeatPochhammer lam ^ 3)⁻¹
  let C_qL : ℝ := C_q * (bohrRawRadius lam)⁻¹
  refine ⟨4 * K_sup ^ 4 * C_q ^ 3 * C_qL + 1, by positivity, fun {D} hD h {w} hw γ hγ M₁ M₂ M₃ M₄ => ?_⟩
  let cl (x : ℝ) : ℝ := clampInterval (bohrRawRadius lam) x
  have hcl_in (x : ℝ) : |cl x| ≤ bohrRawRadius lam := by
    unfold cl clampInterval; exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_sub (p : Fin D) : |w p - cl (w p)| ≤ |w p - γ p| := by
    have ⟨hl', hu'⟩ := abs_le.mp (hγ p)
    dsimp only [cl, clampInterval]; rw [abs_le]
    rcases le_total (w p) (-bohrRawRadius lam) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1]; constructor <;> linarith [neg_abs_le (w p - γ p), le_abs_self (w p - γ p)]
    · rcases le_total (w p) (bohrRawRadius lam) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, sub_self (w p)]; exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      · rw [min_eq_left h2, max_eq_right (by linarith)]; constructor <;> linarith [le_abs_self (w p - γ p), neg_abs_le (w p - γ p)]
  -- Compare each coordinate `polyFourCycleObs4 lam w - rawFourCycleObs4 lam w` via `orthoQHermite_eq_clamp`
  have hdiff_pt (n : ℕ) (p : Fin D) : |orthoQHermitePoly lam n (w p) - orthoQHermite lam n (w p)| ≤
      C_qL * ((n : ℝ) + 1) ^ 3 * polyWallR lam ^ n * |w p - γ p| := by
    rw [orthoQHermite_eq_clamp hl n (w p), ← orthoQHermitePoly_eq_orthoQHermite hl n (hcl_in (w p))]
    have hL := (orthoQHermitePoly_box_bounds hl hwa n).2 (hw p) ((hcl_in (w p)).trans hwa)
    exact hL.trans (mul_le_mul_of_nonneg_left (hcl_sub p) (by positivity))
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hR1 := polyWallR_ge_one hl
  -- Helper: absorb `δ(a)` into slot 0 via `norm_rankOne_fourCycle_frob0`
  have hslot0 (g₀ g₁ g₂ g₃ : Fin D → ℂ) {B₁ B₂ B₃ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
      (hg₁ : ∀ i, ‖g₁ i‖ ≤ B₁) (hg₂ : ∀ i, ‖g₂ i‖ ≤ B₂) (hg₃ : ∀ i, ‖g₃ i‖ ≤ B₃)
      (N₁ N₂ N₃ N₄ : Matrix (Fin D) (Fin D) ℂ) :
      ‖((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e, g₀ a * g₁ b * g₂ c * g₃ e * N₁ b a * N₂ c b * N₃ e c * N₄ a e‖ ≤
        Real.sqrt ((D : ℝ)⁻¹ * ∑ a, ‖g₀ a‖ ^ 2) * B₁ * B₂ * B₃ * (‖N₁‖ * ‖N₂‖ * ‖N₃‖ * ‖N₄‖) := by
    let N₁' : Matrix (Fin D) (Fin D) ℂ := N₁ * Matrix.diagonal g₀
    have heq : (∑ a, ∑ b, ∑ c, ∑ e, g₀ a * g₁ b * g₂ c * g₃ e * N₁ b a * N₂ c b * N₃ e c * N₄ a e) =
        ∑ a, ∑ b, ∑ c, ∑ e, (1 : ℂ) * g₁ b * g₂ c * g₃ e * N₁' b a * N₂ c b * N₃ e c * N₄ a e :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun e _ => by dsimp only [N₁']; rw [Matrix.mul_diagonal]; ring
    rw [heq]
    have hf : frobSq N₁' ≤ (∑ a, ‖g₀ a‖ ^ 2) * ‖N₁‖ ^ 2 := by
      rw [frobSq, Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => by
        calc ∑ b, ‖N₁' b a‖ ^ 2 = ∑ b, ‖g₀ a‖ ^ 2 * ‖N₁ b a‖ ^ 2 :=
              Finset.sum_congr rfl fun b _ => by simp [N₁', Matrix.mul_diagonal, mul_pow, mul_comm]
          _ = ‖g₀ a‖ ^ 2 * ∑ b, ‖N₁ b a‖ ^ 2 := (Finset.mul_sum _ _ _).symm
          _ ≤ ‖g₀ a‖ ^ 2 * ‖N₁‖ ^ 2 := mul_le_mul_of_nonneg_left (col_sq_sum_le_opNorm_sq N₁ a) (sq_nonneg _)
    have hsq : Real.sqrt ((D : ℝ)⁻¹ * frobSq N₁') ≤ Real.sqrt ((D : ℝ)⁻¹ * ∑ a, ‖g₀ a‖ ^ 2) * ‖N₁‖ := by
      rw [← Real.sqrt_sq (norm_nonneg N₁), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hDpos.le)).trans_eq (by ring))
    have hb := norm_rankOne_fourCycle_frob0 hD (fun _ => 1) g₁ g₂ g₃ zero_le_one hB₁ hB₂ hB₃
      (fun _ => by simp) hg₁ hg₂ hg₃ N₁' N₂ N₃ N₄
    exact hb.trans ((by gcongr : _ ≤ 1 * B₁ * B₂ * B₃ * (Real.sqrt ((D : ℝ)⁻¹ * ∑ a, ‖g₀ a‖ ^ 2) * ‖N₁‖) * ‖N₂‖ * ‖N₃‖ * ‖N₄‖).trans_eq (by ring))
  -- Rewrite RHS difference in terms of `polyFourCycleCoord4 - rawFourCycleCoord4`
  have hsub_eq : polyFourCycleObs4 lam w s h M₁ M₂ M₃ M₄ - rawFourCycleObs4 lam w s h M₁ M₂ M₃ M₄ =
      (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h (fun m => polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ m - rawFourCycleCoord4 lam w M₁ M₂ M₃ M₄ m),
        hermCyclicProj_mem h _⟩ := by
    unfold polyFourCycleObs4 rawFourCycleObs4; rw [← map_sub]; congr 1; apply Subtype.ext
    change hermCyclicProj h _ - hermCyclicProj h _ = hermCyclicProj h _; rw [← map_sub]; rfl
  rw [hsub_eq]
  have hnn : ∀ p : WallIdx, 0 ≤ wallGCoeff hl p * wallGBd lam p ^ 2 := fun p => mul_nonneg (wallGCoeff_nonneg hl p) (sq_nonneg _)
  have h2 := hsup.mul_of_nonneg hsup hnn hnn
  have h3 := hsup.mul_of_nonneg h2 hnn (fun q => mul_nonneg (hnn q.1) (hnn q.2))
  have h4 := hsup.mul_of_nonneg h3 hnn (fun q => mul_nonneg (hnn q.1) (mul_nonneg (hnn q.2.1) (hnn q.2.2)))
  have h4_sum : ∑' q : WallIdx × WallIdx × WallIdx × WallIdx,
      (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
      (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2) = K_sup ^ 4 := by
    have hr : (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
        (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
        (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) =
        fun q => (wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * ((wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
          ((wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2))) :=
      funext fun _ => by ring
    rw [hr, h4.tsum_prod]; simp_rw [tsum_mul_left, h3.tsum_prod, tsum_mul_left, h2.tsum_prod, tsum_mul_left, tsum_mul_right]; ring
  let d2 := Real.sqrt ((D : ℝ)⁻¹ * ∑ p : Fin D, |w p - γ p| ^ 2)
  let Mval := C_q * ((h : ℝ) + 1) * polyWallR lam ^ h
  let Mlip := C_qL * ((h : ℝ) + 1) ^ 3 * polyWallR lam ^ h
  let Mterm := 4 * Mval ^ 3 * Mlip * d2 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)
  refine (norm_toSubEquiv_symm_hermCyclicProj_le s h _ (B := K_sup ^ 4 * Mterm) (by positivity) fun m => ?_).trans ?_
  · have hmk (k : Fin 4) : m.val k ≤ h := le_trans (Finset.single_le_sum (f := fun j => m.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      (by simpa [Fin.sum_univ_four] using mem_headIdx4Finset_iff.mp m.property)
    have hpb (k : Fin 4) (u : Fin D) : |orthoQHermitePoly lam (m.val k) (w u)| ≤ Mval :=
      ((orthoQHermitePoly_box_bounds hl hwa (m.val k)).1 (hw u)).trans (by
        have h1 : (m.val k : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hmk k) 1
        have h2 : polyWallR lam ^ m.val k ≤ polyWallR lam ^ h := pow_le_pow_right₀ hR1 (hmk k)
        change C_q * ((m.val k : ℝ) + 1) * polyWallR lam ^ m.val k ≤ C_q * ((h : ℝ) + 1) * polyWallR lam ^ h; gcongr)
    have hrb (k : Fin 4) (u : Fin D) : |orthoQHermite lam (m.val k) (w u)| ≤ Mval := by
      rw [orthoQHermite_eq_clamp hl (m.val k) (w u), ← orthoQHermitePoly_eq_orthoQHermite hl (m.val k) (hcl_in (w u))]
      exact ((orthoQHermitePoly_box_bounds hl hwa (m.val k)).1 ((hcl_in (w u)).trans hwa)).trans (by
        have h1 : (m.val k : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hmk k) 1
        have h2 : polyWallR lam ^ m.val k ≤ polyWallR lam ^ h := pow_le_pow_right₀ hR1 (hmk k)
        change C_q * ((m.val k : ℝ) + 1) * polyWallR lam ^ m.val k ≤ C_q * ((h : ℝ) + 1) * polyWallR lam ^ h; gcongr)
    have hdb (k : Fin 4) (u : Fin D) : |orthoQHermitePoly lam (m.val k) (w u) - orthoQHermite lam (m.val k) (w u)| ≤
        Mlip * |w u - γ u| :=
      (hdiff_pt (m.val k) u).trans (by
        have h1 : (m.val k : ℝ) + 1 ≤ (h : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hmk k) 1
        have h2 : polyWallR lam ^ m.val k ≤ polyWallR lam ^ h := pow_le_pow_right₀ hR1 (hmk k)
        dsimp only [Mlip]; gcongr)
    -- Bound using 4-factor telescoping of `∏ orthoQHermitePoly - ∏ orthoQHermite` inside `nativeGKernel_wall_separated`
    let g (u v : Fin D) (p : WallIdx) : ℂ := ((wallGCoeff hl p * wallGFun lam p (w u) * wallGFun lam p (w v) : ℝ) : ℂ)
    have hhas_abs (u v : Fin D) : HasSum (g u v) ((nativeGKernel lam (w u) (w v) : ℝ) : ℂ) ∧ Summable (fun p => ‖g u v p‖) :=
      ⟨Complex.ofRealCLM.hasSum (hhas (w u) (w v) (hw u) (hw v)),
       hsup.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
         dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (wallGCoeff_nonneg hl p), mul_assoc, sq]
         exact mul_le_mul_of_nonneg_left (mul_le_mul (wallGFun_abs_le hl p (hw u)) (wallGFun_abs_le hl p (hw v)) (abs_nonneg _) (wallGBd_nonneg lam p)) (wallGCoeff_nonneg hl p)⟩
    let dP (a b c e : Fin D) : ℝ :=
      orthoQHermitePoly lam (m.val 0) (w a) * orthoQHermitePoly lam (m.val 1) (w b) *
        orthoQHermitePoly lam (m.val 2) (w c) * orthoQHermitePoly lam (m.val 3) (w e) -
      orthoQHermite lam (m.val 0) (w a) * orthoQHermite lam (m.val 1) (w b) *
        orthoQHermite lam (m.val 2) (w c) * orthoQHermite lam (m.val 3) (w e)
    have hpt (a b c e : Fin D) :
        HasSum (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
            (g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2))) *
              (((dP a b c e : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e))
          ((polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e -
            rawProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e) * M₁ b a * M₂ c b * M₃ e c * M₄ a e) := by
      have hts (u v : Fin D) : ((nativeGKernel lam (w u) (w v) : ℝ) : ℂ) = ∑' p, g u v p := (hhas_abs u v).1.tsum_eq.symm
      have hsn (u v : Fin D) : Summable (fun p => ‖g u v p‖) := (hhas_abs u v).2
      have hs34 := ((hsn c e).mul_of_nonneg (hsn e a) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun q => (norm_mul _ _).symm
      have hs234 := ((hsn b c).mul_of_nonneg hs34 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun q => (norm_mul _ _).symm
      have hs1234 := ((hsn a b).mul_of_nonneg hs234 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun q => (norm_mul _ _).symm
      have p1 : HasSum (fun q : WallIdx × WallIdx × WallIdx × WallIdx => g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2)))
          (((nativeGKernel lam (w a) (w b) : ℝ) : ℂ) * (((nativeGKernel lam (w b) (w c) : ℝ) : ℂ) *
            (((nativeGKernel lam (w c) (w e) : ℝ) : ℂ) * ((nativeGKernel lam (w e) (w a) : ℝ) : ℂ)))) := by
        rw [hts a b, hts b c, hts c e, hts e a,
          tsum_mul_tsum_of_summable_norm (hsn c e) (hsn e a),
          tsum_mul_tsum_of_summable_norm (hsn b c) hs34,
          tsum_mul_tsum_of_summable_norm (hsn a b) hs234]; exact hs1234.of_norm.hasSum
      have heq_s : (((nativeGKernel lam (w a) (w b) : ℝ) : ℂ) * (((nativeGKernel lam (w b) (w c) : ℝ) : ℂ) *
            (((nativeGKernel lam (w c) (w e) : ℝ) : ℂ) * ((nativeGKernel lam (w e) (w a) : ℝ) : ℂ)))) *
            (((dP a b c e : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e) =
          (polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e -
            rawProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e) * M₁ b a * M₂ c b * M₃ e c * M₄ a e := by
        unfold polyProfileTensor rawProfileTensor physicalEdgeTensor polyProfileVal profileVal orthoBasis4 dP
        simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
      rw [← heq_s]; exact p1.mul_right _
    have hsum_all := HasSum.mul_left ((D : ℝ)⁻¹ : ℂ)
      (hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun a _ =>
        hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun b _ =>
          hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun c _ =>
            hasSum_sum (s := (Finset.univ : Finset (Fin D))) fun e _ => hpt a b c e)
    have hrew_lhs : polyFourCycleCoord4 lam w M₁ M₂ M₃ M₄ m - rawFourCycleCoord4 lam w M₁ M₂ M₃ M₄ m =
        ((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e, (polyProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e -
          rawProfileTensor lam w (Pi.single m (1 : ℂ)) a b c e) * M₁ b a * M₂ c b * M₃ e c * M₄ a e := by
      unfold polyFourCycleCoord4 rawFourCycleCoord4
      rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
    rw [hrew_lhs, ← hsum_all.tsum_eq]
    have hbd (q : WallIdx × WallIdx × WallIdx × WallIdx) :
        ‖((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e,
          (g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2))) *
            (((dP a b c e : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e)‖ ≤
          ((wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
           (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) * Mterm := by
      let c4 := wallGCoeff hl q.1 * wallGCoeff hl q.2.1 * wallGCoeff hl q.2.2.1 * wallGCoeff hl q.2.2.2
      have hc4_nn : 0 ≤ c4 := by
        have := wallGCoeff_nonneg hl q.1; have := wallGCoeff_nonneg hl q.2.1
        have := wallGCoeff_nonneg hl q.2.2.1; have := wallGCoeff_nonneg hl q.2.2.2; positivity
      let wf (p₁ p₂ : WallIdx) (u : Fin D) : ℝ := wallGFun lam p₁ (w u) * wallGFun lam p₂ (w u)
      let wb (p₁ p₂ : WallIdx) : ℝ := wallGBd lam p₁ * wallGBd lam p₂
      have hwfb (p₁ p₂ : WallIdx) (u : Fin D) : |wf p₁ p₂ u| ≤ wb p₁ p₂ := by
        rw [abs_mul]; exact mul_le_mul (wallGFun_abs_le hl p₁ (hw u)) (wallGFun_abs_le hl p₂ (hw u)) (abs_nonneg _) (wallGBd_nonneg lam p₁)
      let pf (k : Fin 4) (u : Fin D) : ℝ := orthoQHermitePoly lam (m.val k) (w u)
      let rf (k : Fin 4) (u : Fin D) : ℝ := orthoQHermite lam (m.val k) (w u)
      let df (k : Fin 4) (u : Fin D) : ℝ := pf k u - rf k u
      let w0 := wf q.1 q.2.2.2; let w1 := wf q.1 q.2.1; let w2 := wf q.2.1 q.2.2.1; let w3 := wf q.2.2.1 q.2.2.2
      let b0 := wb q.1 q.2.2.2; let b1 := wb q.1 q.2.1; let b2 := wb q.2.1 q.2.2.1; let b3 := wb q.2.2.1 q.2.2.2
      let T0 := ((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e, ((w0 a * df 0 a : ℝ) : ℂ) * ((w1 b * pf 1 b : ℝ) : ℂ) * ((w2 c * pf 2 c : ℝ) : ℂ) * ((w3 e * pf 3 e : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e
      let T1 := ((D : ℝ)⁻¹ : ℂ) * ∑ b, ∑ c, ∑ e, ∑ a, ((w1 b * df 1 b : ℝ) : ℂ) * ((w2 c * pf 2 c : ℝ) : ℂ) * ((w3 e * pf 3 e : ℝ) : ℂ) * ((w0 a * rf 0 a : ℝ) : ℂ) * M₂ c b * M₃ e c * M₄ a e * M₁ b a
      let T2 := ((D : ℝ)⁻¹ : ℂ) * ∑ c, ∑ e, ∑ a, ∑ b, ((w2 c * df 2 c : ℝ) : ℂ) * ((w3 e * pf 3 e : ℝ) : ℂ) * ((w0 a * rf 0 a : ℝ) : ℂ) * ((w1 b * rf 1 b : ℝ) : ℂ) * M₃ e c * M₄ a e * M₁ b a * M₂ c b
      let T3 := ((D : ℝ)⁻¹ : ℂ) * ∑ e, ∑ a, ∑ b, ∑ c, ((w3 e * df 3 e : ℝ) : ℂ) * ((w0 a * rf 0 a : ℝ) : ℂ) * ((w1 b * rf 1 b : ℝ) : ℂ) * ((w2 c * rf 2 c : ℝ) : ℂ) * M₄ a e * M₁ b a * M₂ c b * M₃ e c
      have hwb_nn (p₁ p₂ : WallIdx) : 0 ≤ wb p₁ p₂ := mul_nonneg (wallGBd_nonneg lam p₁) (wallGBd_nonneg lam p₂)
      have hb0 := hwb_nn q.1 q.2.2.2; have hb1 := hwb_nn q.1 q.2.1; have hb2 := hwb_nn q.2.1 q.2.2.1; have hb3 := hwb_nn q.2.2.1 q.2.2.2
      have hT_eq : ((D : ℝ)⁻¹ : ℂ) * ∑ a, ∑ b, ∑ c, ∑ e,
            (g a b q.1 * (g b c q.2.1 * (g c e q.2.2.1 * g e a q.2.2.2))) *
              (((dP a b c e : ℝ) : ℂ) * M₁ b a * M₂ c b * M₃ e c * M₄ a e) = ((c4 : ℝ) : ℂ) * (T0 + T1 + T2 + T3) := by
        dsimp only [T0, T1, T2, T3]
        have rot : ∀ f : Fin D → Fin D → Fin D → Fin D → ℂ, (∑ b, ∑ c, ∑ e, ∑ a, f a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, f a b c e := fun f => by
          calc ∑ b, ∑ c, ∑ e, ∑ a, f a b c e
              = ∑ b, ∑ c, ∑ a, ∑ e, f a b c e := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ b, ∑ a, ∑ c, ∑ e, f a b c e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a, ∑ b, ∑ c, ∑ e, f a b c e := Finset.sum_comm
        have rot2 : ∀ f : Fin D → Fin D → Fin D → Fin D → ℂ, (∑ c, ∑ e, ∑ a, ∑ b, f a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, f a b c e := fun f =>
          (rot (fun b c e a => f a b c e)).trans (rot f)
        have rot3 : ∀ f : Fin D → Fin D → Fin D → Fin D → ℂ, (∑ e, ∑ a, ∑ b, ∑ c, f a b c e) = ∑ a, ∑ b, ∑ c, ∑ e, f a b c e := fun f =>
          (rot (fun c e a b => f a b c e)).trans (rot2 f)
        rw [rot (fun a b c e => ((w1 b * df 1 b : ℝ) : ℂ) * ((w2 c * pf 2 c : ℝ) : ℂ) * ((w3 e * pf 3 e : ℝ) : ℂ) * ((w0 a * rf 0 a : ℝ) : ℂ) * M₂ c b * M₃ e c * M₄ a e * M₁ b a),
          rot2 (fun a b c e => ((w2 c * df 2 c : ℝ) : ℂ) * ((w3 e * pf 3 e : ℝ) : ℂ) * ((w0 a * rf 0 a : ℝ) : ℂ) * ((w1 b * rf 1 b : ℝ) : ℂ) * M₃ e c * M₄ a e * M₁ b a * M₂ c b),
          rot3 (fun a b c e => ((w3 e * df 3 e : ℝ) : ℂ) * ((w0 a * rf 0 a : ℝ) : ℂ) * ((w1 b * rf 1 b : ℝ) : ℂ) * ((w2 c * rf 2 c : ℝ) : ℂ) * M₄ a e * M₁ b a * M₂ c b * M₃ e c),
          ← mul_add, ← mul_add, ← mul_add, ← mul_assoc, mul_comm ((c4 : ℝ) : ℂ), mul_assoc]
        refine congrArg (((D : ℝ)⁻¹ : ℂ) * ·) ?_
        simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by
            dsimp only [g, c4, w0, w1, w2, w3, wf, pf, rf, df, dP]; push_cast; ring
      have hdl2 (p₁ p₂ : WallIdx) (k : Fin 4) :
          Real.sqrt ((D : ℝ)⁻¹ * ∑ u : Fin D, ‖((wf p₁ p₂ u * df k u : ℝ) : ℂ)‖ ^ 2) ≤ wb p₁ p₂ * Mlip * d2 := by
        have hwn := hwb_nn p₁ p₂
        have hsum : ∑ u : Fin D, ‖((wf p₁ p₂ u * df k u : ℝ) : ℂ)‖ ^ 2 ≤ (wb p₁ p₂ * Mlip) ^ 2 * ∑ u : Fin D, |w u - γ u| ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, ← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            ((mul_le_mul (hwfb p₁ p₂ u) (hdb k u) (abs_nonneg _) hwn).trans_eq (by ring)) 2
        have hmul : (D : ℝ)⁻¹ * ∑ u : Fin D, ‖((wf p₁ p₂ u * df k u : ℝ) : ℂ)‖ ^ 2 ≤
            (wb p₁ p₂ * Mlip) ^ 2 * ((D : ℝ)⁻¹ * ∑ u : Fin D, |w u - γ u| ^ 2) :=
          (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hDpos.le)).trans_eq (by ring)
        refine (Real.sqrt_le_sqrt hmul).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg (wb p₁ p₂ * Mlip)), Real.sqrt_sq (mul_nonneg hwn (by positivity))]
      have hpt_pf (p₁ p₂ : WallIdx) (k : Fin 4) (u : Fin D) : ‖((wf p₁ p₂ u * pf k u : ℝ) : ℂ)‖ ≤ wb p₁ p₂ * Mval := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hwfb p₁ p₂ u) (hpb k u) (abs_nonneg _) (hwb_nn p₁ p₂)
      have hpt_rf (p₁ p₂ : WallIdx) (k : Fin 4) (u : Fin D) : ‖((wf p₁ p₂ u * rf k u : ℝ) : ℂ)‖ ≤ wb p₁ p₂ * Mval := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hwfb p₁ p₂ u) (hrb k u) (abs_nonneg _) (hwb_nn p₁ p₂)
      have h0b : ‖T0‖ ≤ (b0 * Mlip * d2) * (b1 * Mval) * (b2 * Mval) * (b3 * Mval) * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) :=
        (hslot0 (fun a => ((w0 a * df 0 a : ℝ) : ℂ)) (fun b => ((w1 b * pf 1 b : ℝ) : ℂ))
          (fun c => ((w2 c * pf 2 c : ℝ) : ℂ)) (fun e => ((w3 e * pf 3 e : ℝ) : ℂ))
          (mul_nonneg hb1 (by positivity)) (mul_nonneg hb2 (by positivity)) (mul_nonneg hb3 (by positivity))
          (hpt_pf _ _ 1) (hpt_pf _ _ 2) (hpt_pf _ _ 3) M₁ M₂ M₃ M₄).trans
        (by have := hdl2 q.1 q.2.2.2 0; change _ ≤ (b0 * Mlip * d2) * (b1 * Mval) * (b2 * Mval) * (b3 * Mval) * _; gcongr)
      have h1b : ‖T1‖ ≤ (b1 * Mlip * d2) * (b2 * Mval) * (b3 * Mval) * (b0 * Mval) * (‖M₂‖ * ‖M₃‖ * ‖M₄‖ * ‖M₁‖) :=
        (hslot0 (fun b => ((w1 b * df 1 b : ℝ) : ℂ)) (fun c => ((w2 c * pf 2 c : ℝ) : ℂ))
          (fun e => ((w3 e * pf 3 e : ℝ) : ℂ)) (fun a => ((w0 a * rf 0 a : ℝ) : ℂ))
          (mul_nonneg hb2 (by positivity)) (mul_nonneg hb3 (by positivity)) (mul_nonneg hb0 (by positivity))
          (hpt_pf _ _ 2) (hpt_pf _ _ 3) (hpt_rf _ _ 0) M₂ M₃ M₄ M₁).trans
        (by have := hdl2 q.1 q.2.1 1; change _ ≤ (b1 * Mlip * d2) * (b2 * Mval) * (b3 * Mval) * (b0 * Mval) * _; gcongr)
      have h2b : ‖T2‖ ≤ (b2 * Mlip * d2) * (b3 * Mval) * (b0 * Mval) * (b1 * Mval) * (‖M₃‖ * ‖M₄‖ * ‖M₁‖ * ‖M₂‖) :=
        (hslot0 (fun c => ((w2 c * df 2 c : ℝ) : ℂ)) (fun e => ((w3 e * pf 3 e : ℝ) : ℂ))
          (fun a => ((w0 a * rf 0 a : ℝ) : ℂ)) (fun b => ((w1 b * rf 1 b : ℝ) : ℂ))
          (mul_nonneg hb3 (by positivity)) (mul_nonneg hb0 (by positivity)) (mul_nonneg hb1 (by positivity))
          (hpt_pf _ _ 3) (hpt_rf _ _ 0) (hpt_rf _ _ 1) M₃ M₄ M₁ M₂).trans
        (by have := hdl2 q.2.1 q.2.2.1 2; change _ ≤ (b2 * Mlip * d2) * (b3 * Mval) * (b0 * Mval) * (b1 * Mval) * _; gcongr)
      have h3b : ‖T3‖ ≤ (b3 * Mlip * d2) * (b0 * Mval) * (b1 * Mval) * (b2 * Mval) * (‖M₄‖ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖) :=
        (hslot0 (fun e => ((w3 e * df 3 e : ℝ) : ℂ)) (fun a => ((w0 a * rf 0 a : ℝ) : ℂ))
          (fun b => ((w1 b * rf 1 b : ℝ) : ℂ)) (fun c => ((w2 c * rf 2 c : ℝ) : ℂ))
          (mul_nonneg hb0 (by positivity)) (mul_nonneg hb1 (by positivity)) (mul_nonneg hb2 (by positivity))
          (hpt_rf _ _ 0) (hpt_rf _ _ 1) (hpt_rf _ _ 2) M₄ M₁ M₂ M₃).trans
        (by have := hdl2 q.2.2.1 q.2.2.2 3; change _ ≤ (b3 * Mlip * d2) * (b0 * Mval) * (b1 * Mval) * (b2 * Mval) * _; gcongr)
      rw [hT_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc4_nn]
      have hsum4 : ‖T0 + T1 + T2 + T3‖ ≤ b0 * b1 * b2 * b3 * Mterm := by
        refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le T0 T1) le_rfl)) le_rfl)).trans ?_
        dsimp only [Mterm]; linarith
      exact (mul_le_mul_of_nonneg_left hsum4 hc4_nn).trans_eq (by dsimp only [c4, b0, b1, b2, b3, wb]; ring)
    have hmaj : Summable (fun q : WallIdx × WallIdx × WallIdx × WallIdx =>
        ((wallGCoeff hl q.1 * wallGBd lam q.1 ^ 2) * (wallGCoeff hl q.2.1 * wallGBd lam q.2.1 ^ 2) *
         (wallGCoeff hl q.2.2.1 * wallGBd lam q.2.2.1 ^ 2) * (wallGCoeff hl q.2.2.2 * wallGBd lam q.2.2.2 ^ 2)) * Mterm) :=
      (h4.congr fun q => by ring).mul_right Mterm
    exact (norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd)).trans
      ((Summable.tsum_le_tsum hbd (hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hbd) hmaj).trans_eq
        (by rw [tsum_mul_right, h4_sum]))
  · dsimp only [Mterm, Mval, Mlip]
    have h1 : 4 * K_sup ^ 4 * C_q ^ 3 * C_qL ≤ 4 * K_sup ^ 4 * C_q ^ 3 * C_qL + 1 := by linarith
    have hh6 : ((h : ℝ) + 1) ^ 6 ≤ ((h : ℝ) + 1) ^ 7 := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by decide)
    calc ((h : ℝ) + 1) ^ (4 * s + 4) * (K_sup ^ 4 * (4 * (C_q * ((h : ℝ) + 1) * polyWallR lam ^ h) ^ 3 *
            (C_qL * ((h : ℝ) + 1) ^ 3 * polyWallR lam ^ h) * d2 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖)))
        = (4 * K_sup ^ 4 * C_q ^ 3 * C_qL) * (((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 6) *
            (polyWallR lam ^ h) ^ 4 * d2 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by ring
      _ ≤ (4 * K_sup ^ 4 * C_q ^ 3 * C_qL + 1) * (((h : ℝ) + 1) ^ (4 * s + 4) * ((h : ℝ) + 1) ^ 7) *
            (polyWallR lam ^ h) ^ 4 * d2 * (‖M₁‖ * ‖M₂‖ * ‖M₃‖ * ‖M₄‖) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_mul, show 4 * s + 4 + 7 = 4 * s + 11 by omega, mul_comm h 4]

end CycleCorollaries

/-! ### Section 2: Source Normalization Checks, Gaussian Moments & Unified Field Elimination -/

section SourceChecksAndFieldElim

theorem integral_gauss_prod_odd_eq_zero {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (I₁ → ℝ) × (I₂ → ℝ) → E) (hodd : ∀ z, f (-z.1, -z.2) = -f z) :
    (∫ z, f z ∂(SoftClock.iid I₁).prod (SoftClock.iid I₂)) = 0 := by
  haveI : IsProbabilityMeasure (SoftClock.iid I₁) := SoftClock.iid_prob
  haveI : IsProbabilityMeasure (SoftClock.iid I₂) := SoftClock.iid_prob
  have hneg : Measure.map (fun z : (I₁ → ℝ) × (I₂ → ℝ) => (-z.1, -z.2))
      ((SoftClock.iid I₁).prod (SoftClock.iid I₂)) = (SoftClock.iid I₁).prod (SoftClock.iid I₂) := by
    rw [show (fun z : (I₁ → ℝ) × (I₂ → ℝ) => (-z.1, -z.2)) = Prod.map Neg.neg Neg.neg from rfl,
      ← Measure.map_prod_map _ _ measurable_neg measurable_neg, iid_map_neg I₁, iid_map_neg I₂]
  have hmp : MeasurePreserving (fun z : (I₁ → ℝ) × (I₂ → ℝ) => (-z.1, -z.2))
      ((SoftClock.iid I₁).prod (SoftClock.iid I₂)) ((SoftClock.iid I₁).prod (SoftClock.iid I₂)) :=
    ⟨measurable_neg.prodMap measurable_neg, hneg⟩
  have h1 : (∫ z, f z ∂(SoftClock.iid I₁).prod (SoftClock.iid I₂)) =
      ∫ z, f (-z.1, -z.2) ∂(SoftClock.iid I₁).prod (SoftClock.iid I₂) :=
    (hmp.integral_comp (Homeomorph.prodCongr (Homeomorph.neg (I₁ → ℝ)) (Homeomorph.neg (I₂ → ℝ))).measurableEmbedding f).symm
  simp_rw [hodd, integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ z, f z ∂(SoftClock.iid I₁).prod (SoftClock.iid I₂) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Unified four-linear expansion `F(A₀+H₀, ..., A₃+H₃) - F(A₀, ..., A₃)` eliminating 1- and 3-copy odd Gaussian
insertions and bounding all 2- and 4-copy insertions by `C * D⁻¹` using `frob01`/`frob02` + AM–GM. -/
theorem polyFourCycleObs4_gauss_elim {lam : ℝ} (hl : 0 < lam) (s : ℕ) :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ {D : ℕ} (hD : 0 < D) (h : ℕ) {w : Fin D → ℝ}, order lam w →
        ∀ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
          (A₀ A₁ A₂ A₃ : Matrix (Fin D) (Fin D) ℂ)
          (H₀ H₁ H₂ H₃ : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ)
          {r₀ r₁ r₂ r₃ K₂ K₄ : ℝ},
          0 ≤ r₀ → 0 ≤ r₁ → 0 ≤ r₂ → 0 ≤ r₃ → 0 ≤ K₂ → 0 ≤ K₄ →
          ‖A₀‖ ≤ r₀ → ‖A₁‖ ≤ r₁ → ‖A₂‖ ≤ r₂ → ‖A₃‖ ≤ r₃ →
          (∀ z, H₀ (-z.1, -z.2) = -H₀ z) → (∀ z, H₁ (-z.1, -z.2) = -H₁ z) →
          (∀ z, H₂ (-z.1, -z.2) = -H₂ z) → (∀ z, H₃ (-z.1, -z.2) = -H₃ z) →
          Continuous H₀ → Continuous H₁ → Continuous H₂ → Continuous H₃ →
          (let μ := (SoftClock.iid I₁).prod (SoftClock.iid I₂)
           (Integrable (fun z => frobSq (H₀ z) ^ 2) μ ∧ ∫ z, frobSq (H₀ z) ∂μ ≤ K₂ * r₀ ^ 2 ∧ ∫ z, frobSq (H₀ z) ^ 2 ∂μ ≤ K₄ * r₀ ^ 4) →
           (Integrable (fun z => frobSq (H₁ z) ^ 2) μ ∧ ∫ z, frobSq (H₁ z) ∂μ ≤ K₂ * r₁ ^ 2 ∧ ∫ z, frobSq (H₁ z) ^ 2 ∂μ ≤ K₄ * r₁ ^ 4) →
           (Integrable (fun z => frobSq (H₂ z) ^ 2) μ ∧ ∫ z, frobSq (H₂ z) ∂μ ≤ K₂ * r₂ ^ 2 ∧ ∫ z, frobSq (H₂ z) ^ 2 ∂μ ≤ K₄ * r₂ ^ 4) →
           (Integrable (fun z => frobSq (H₃ z) ^ 2) μ ∧ ∫ z, frobSq (H₃ z) ∂μ ≤ K₂ * r₃ ^ 2 ∧ ∫ z, frobSq (H₃ z) ^ 2 ∂μ ≤ K₄ * r₃ ^ 4) →
           Integrable (fun z => polyFourCycleObs4 lam w s h (A₀ + H₀ z) (A₁ + H₁ z) (A₂ + H₂ z) (A₃ + H₃ z)) μ ∧
           ‖(∫ z, polyFourCycleObs4 lam w s h (A₀ + H₀ z) (A₁ + H₁ z) (A₂ + H₂ z) (A₃ + H₃ z) ∂μ) -
              polyFourCycleObs4 lam w s h A₀ A₁ A₂ A₃‖ ≤
             C_g * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (D : ℝ)⁻¹ *
               (K₂ + K₄) * (r₀ * r₁ * r₂ * r₃)) := by
  obtain ⟨C_pw, hCpw, hlift⟩ := polyFourCycleObs4_of_rankOne_bound hl s
  refine ⟨6 * C_pw, by positivity, fun {D} hD h {w} hw {I₁ I₂} _ _ A₀ A₁ A₂ A₃ H₀ H₁ H₂ H₃
    {r₀ r₁ r₂ r₃ K₂ K₄} hr0 hr1 hr2 hr3 hK2 hK4 hA0 hA1 hA2 hA3
    ho0 ho1 ho2 ho3 hc0 hc1 hc2 hc3 m0 m1 m2 m3 => ?_⟩
  haveI : IsProbabilityMeasure (SoftClock.iid I₁) := SoftClock.iid_prob
  haveI : IsProbabilityMeasure (SoftClock.iid I₂) := SoftClock.iid_prob
  let μ := (SoftClock.iid I₁).prod (SoftClock.iid I₂)
  let F := polyFourCycleObs4 lam w s h
  let P := C_pw * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h)
  have hP_nn : 0 ≤ P := mul_nonneg (mul_nonneg hCpw.le (by positivity)) (pow_nonneg (zero_le_one.trans (polyWallR_ge_one hl)) _)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hbd_f01 (M₀ M₁ M₂ M₃ : Matrix (Fin D) (Fin D) ℂ) :
      ‖F M₀ M₁ M₂ M₃‖ ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq M₀) * Real.sqrt (frobSq M₁) * ‖M₂‖ * ‖M₃‖) :=
    hlift h hw M₀ M₁ M₂ M₃ (by positivity) fun f₀ f₁ f₂ f₃ {_ _ _ _} hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ =>
      norm_rankOne_fourCycle_frob01 hD f₀ f₁ f₂ f₃ hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ M₀ M₁ M₂ M₃
  have hbd_f02 (M₀ M₁ M₂ M₃ : Matrix (Fin D) (Fin D) ℂ) :
      ‖F M₀ M₁ M₂ M₃‖ ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq M₀) * ‖M₁‖ * Real.sqrt (frobSq M₂) * ‖M₃‖) :=
    hlift h hw M₀ M₁ M₂ M₃ (by positivity) fun f₀ f₁ f₂ f₃ {_ _ _ _} hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ =>
      norm_rankOne_fourCycle_frob02 hD f₀ f₁ f₂ f₃ hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ M₀ M₁ M₂ M₃
  have hbd_op (M₀ M₁ M₂ M₃ : Matrix (Fin D) (Fin D) ℂ) : ‖F M₀ M₁ M₂ M₃‖ ≤ P * (‖M₀‖ * ‖M₁‖ * ‖M₂‖ * ‖M₃‖) :=
    hlift h hw M₀ M₁ M₂ M₃ (by positivity) fun f₀ f₁ f₂ f₃ {_ _ _ _} hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ =>
      (norm_rankOne_fourCycle_opNorm hD f₀ f₁ f₂ f₃ hB₀ hB₁ hB₂ hB₃ hf₀ hf₁ hf₂ hf₃ M₀ M₁ M₂ M₃).trans_eq (by ring)
  have hcyc (M₀ M₁ M₂ M₃ : Matrix (Fin D) (Fin D) ℂ) : F M₁ M₂ M₃ M₀ = F M₀ M₁ M₂ M₃ :=
    polyFourCycleObs4_cycle lam w s h M₀ M₁ M₂ M₃
  have hcontF (G₀ G₁ G₂ G₃ : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ)
      (g₀ : Continuous G₀) (g₁ : Continuous G₁) (g₂ : Continuous G₂) (g₃ : Continuous G₃) :
      Continuous (fun z => F (G₀ z) (G₁ z) (G₂ z) (G₃ z)) := by
    let proj : (HeadIdx4 h → ℂ) →L[ℝ] HsHead s h := LinearMap.toContinuousLinearMap
      { toFun := fun v => (HsHead.toSubEquiv s h).symm ⟨hermCyclicProj h v, hermCyclicProj_mem h v⟩
        map_add' := fun u v => by ext1; ext1; exact map_add (hermCyclicProj h) u v
        map_smul' := fun c u => by ext1; ext1; exact map_smul (hermCyclicProj h) c u }
    refine proj.continuous.comp (continuous_pi fun m => continuous_const.mul
      (continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun e _ => ?_))
    have ce : ∀ {G : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ}, Continuous G → ∀ i j, Continuous (fun z => G z i j) :=
      fun hG i j => Continuous.matrix_elem hG i j
    exact (((continuous_const.mul (ce g₀ b a)).mul (ce g₁ c b)).mul (ce g₂ e c)).mul (ce g₃ a e)
  have hmaj_all : Integrable (fun z => 1 + frobSq (H₀ z) ^ 2 + frobSq (H₁ z) ^ 2 + frobSq (H₂ z) ^ 2 + frobSq (H₃ z) ^ 2) μ :=
    ((((integrable_const (1 : ℝ)).add m0.1).add m1.1).add m2.1).add m3.1
  have hnorm_le_1f (M : Matrix (Fin D) (Fin D) ℂ) : ‖M‖ ≤ 1 + Real.sqrt (frobSq M) := by
    linarith [Real.le_sqrt_of_sq_le (opNorm_sq_le_frobSq M)]
  have hint_term (G₀ G₁ G₂ G₃ : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ)
      (g₀ : Continuous G₀) (g₁ : Continuous G₁) (g₂ : Continuous G₂) (g₃ : Continuous G₃)
      {R : ℝ} (hR : 1 ≤ R)
      (b₀ : ∀ z, ‖G₀ z‖ ≤ R * (1 + Real.sqrt (frobSq (H₀ z))))
      (b₁ : ∀ z, ‖G₁ z‖ ≤ R * (1 + Real.sqrt (frobSq (H₁ z))))
      (b₂ : ∀ z, ‖G₂ z‖ ≤ R * (1 + Real.sqrt (frobSq (H₂ z))))
      (b₃ : ∀ z, ‖G₃ z‖ ≤ R * (1 + Real.sqrt (frobSq (H₃ z)))) :
      Integrable (fun z => F (G₀ z) (G₁ z) (G₂ z) (G₃ z)) μ := by
    refine (hmaj_all.const_mul (8 * P * R ^ 4)).mono' (hcontF G₀ G₁ G₂ G₃ g₀ g₁ g₂ g₃).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have h4am (x₀ x₁ x₂ x₃ : ℝ) : x₀ * x₁ * x₂ * x₃ ≤ (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) / 4 := by
      have h12 : x₀ * x₁ ≤ (x₀ ^ 2 + x₁ ^ 2) / 2 := by nlinarith [sq_nonneg (x₀ - x₁)]
      have h34 : x₂ * x₃ ≤ (x₂ ^ 2 + x₃ ^ 2) / 2 := by nlinarith [sq_nonneg (x₂ - x₃)]
      nlinarith [sq_nonneg (x₀ * x₁ - x₂ * x₃), sq_nonneg (x₀ ^ 2 - x₁ ^ 2), sq_nonneg (x₂ ^ 2 - x₃ ^ 2)]
    have h1s (x : ℝ) (hx : 0 ≤ x) : (1 + Real.sqrt x) ^ 4 ≤ 8 * (1 + x ^ 2) := by
      have h1 : (1 + Real.sqrt x) ^ 2 ≤ 2 * (1 + x) := by nlinarith [sq_nonneg (1 - Real.sqrt x), Real.sq_sqrt hx]
      have h2 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
      nlinarith [sq_nonneg (1 + Real.sqrt x)]
    have h0' := b₀ z; have h1' := b₁ z; have h2' := b₂ z; have h3' := b₃ z
    have hp := hbd_op (G₀ z) (G₁ z) (G₂ z) (G₃ z)
    have hprod : ‖G₀ z‖ * ‖G₁ z‖ * ‖G₂ z‖ * ‖G₃ z‖ ≤ R ^ 4 * ((1 + Real.sqrt (frobSq (H₀ z))) *
        (1 + Real.sqrt (frobSq (H₁ z))) * (1 + Real.sqrt (frobSq (H₂ z))) * (1 + Real.sqrt (frobSq (H₃ z)))) := by
      calc _ ≤ (R * (1 + Real.sqrt (frobSq (H₀ z)))) * (R * (1 + Real.sqrt (frobSq (H₁ z)))) *
              (R * (1 + Real.sqrt (frobSq (H₂ z)))) * (R * (1 + Real.sqrt (frobSq (H₃ z)))) := by gcongr
        _ = _ := by ring
    have ha := h4am (1 + Real.sqrt (frobSq (H₀ z))) (1 + Real.sqrt (frobSq (H₁ z)))
      (1 + Real.sqrt (frobSq (H₂ z))) (1 + Real.sqrt (frobSq (H₃ z)))
    have hs0 := h1s _ (frobSq_nonneg (H₀ z)); have hs1 := h1s _ (frobSq_nonneg (H₁ z))
    have hs2 := h1s _ (frobSq_nonneg (H₂ z)); have hs3 := h1s _ (frobSq_nonneg (H₃ z))
    have hsum8 : (1 + Real.sqrt (frobSq (H₀ z))) ^ 4 + (1 + Real.sqrt (frobSq (H₁ z))) ^ 4 +
        (1 + Real.sqrt (frobSq (H₂ z))) ^ 4 + (1 + Real.sqrt (frobSq (H₃ z))) ^ 4 ≤
        32 * (1 + frobSq (H₀ z) ^ 2 + frobSq (H₁ z) ^ 2 + frobSq (H₂ z) ^ 2 + frobSq (H₃ z) ^ 2) := by
      have := sq_nonneg (frobSq (H₀ z)); have := sq_nonneg (frobSq (H₁ z))
      have := sq_nonneg (frobSq (H₂ z)); have := sq_nonneg (frobSq (H₃ z)); linarith
    have hR4 : 0 ≤ P * R ^ 4 := mul_nonneg hP_nn (pow_nonneg (zero_le_one.trans hR) 4)
    calc ‖F (G₀ z) (G₁ z) (G₂ z) (G₃ z)‖
        ≤ P * (‖G₀ z‖ * ‖G₁ z‖ * ‖G₂ z‖ * ‖G₃ z‖) := hp
      _ ≤ P * (R ^ 4 * (((1 + Real.sqrt (frobSq (H₀ z))) ^ 4 + (1 + Real.sqrt (frobSq (H₁ z))) ^ 4 +
            (1 + Real.sqrt (frobSq (H₂ z))) ^ 4 + (1 + Real.sqrt (frobSq (H₃ z))) ^ 4) / 4)) :=
          mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left ha (pow_nonneg (zero_le_one.trans hR) 4))) hP_nn
      _ = (P * R ^ 4) * (((1 + Real.sqrt (frobSq (H₀ z))) ^ 4 + (1 + Real.sqrt (frobSq (H₁ z))) ^ 4 +
            (1 + Real.sqrt (frobSq (H₂ z))) ^ 4 + (1 + Real.sqrt (frobSq (H₃ z))) ^ 4) / 4) := by ring
      _ ≤ (P * R ^ 4) * (8 * (1 + frobSq (H₀ z) ^ 2 + frobSq (H₁ z) ^ 2 + frobSq (H₂ z) ^ 2 + frobSq (H₃ z) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hR4
      _ = _ := by ring
  let R := max 1 (max (max r₀ r₁) (max r₂ r₃)) + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [le_max_left (1 : ℝ) (max (max r₀ r₁) (max r₂ r₃))]
  have hle_R0 : r₀ ≤ R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) (max (max r₀ r₁) (max r₂ r₃)), le_max_left (max r₀ r₁) (max r₂ r₃), le_max_left r₀ r₁]
  have hle_R1 : r₁ ≤ R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) (max (max r₀ r₁) (max r₂ r₃)), le_max_left (max r₀ r₁) (max r₂ r₃), le_max_right r₀ r₁]
  have hle_R2 : r₂ ≤ R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) (max (max r₀ r₁) (max r₂ r₃)), le_max_right (max r₀ r₁) (max r₂ r₃), le_max_left r₂ r₃]
  have hle_R3 : r₃ ≤ R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) (max (max r₀ r₁) (max r₂ r₃)), le_max_right (max r₀ r₁) (max r₂ r₃), le_max_right r₂ r₃]
  -- Expand using `polyFourCycleObs4_add` (even/odd decomposition): 0-copy, 4 odd, 6 two-copy, 4 odd, 1 four-copy
  have hexp (z : (I₁ → ℝ) × (I₂ → ℝ)) :
      F (A₀ + H₀ z) (A₁ + H₁ z) (A₂ + H₂ z) (A₃ + H₃ z) =
        F A₀ A₁ A₂ A₃ +
        (F (H₀ z) A₁ A₂ A₃ + F A₀ (H₁ z) A₂ A₃ + F A₀ A₁ (H₂ z) A₃ + F A₀ A₁ A₂ (H₃ z) +
         F A₀ (H₁ z) (H₂ z) (H₃ z) + F (H₀ z) A₁ (H₂ z) (H₃ z) + F (H₀ z) (H₁ z) A₂ (H₃ z) + F (H₀ z) (H₁ z) (H₂ z) A₃) +
        (F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃ + F A₀ A₁ (H₂ z) (H₃ z) + F (H₀ z) A₁ A₂ (H₃ z) +
         F (H₀ z) A₁ (H₂ z) A₃ + F A₀ (H₁ z) A₂ (H₃ z)) +
        F (H₀ z) (H₁ z) (H₂ z) (H₃ z) := by
    have a1 := fun x y u v w' => (polyFourCycleObs4_add lam w s h y u v x w').1
    have a2 := fun x y u v w' => (polyFourCycleObs4_add lam w s h x u v y w').2.1
    have a3 := fun x y u v w' => (polyFourCycleObs4_add lam w s h x y v u w').2.2.1
    have a4 := fun x y u v w' => (polyFourCycleObs4_add lam w s h x y u v w').2.2.2
    simp only [F, a1, a2, a3, a4]; abel
  have hneg1 := fun M₁ M₂ M₃ X => by
    have := (polyFourCycleObs4_smul lam w s h (-1 : ℝ) M₁ M₂ M₃ X).1; simpa using this
  have hneg2 := fun M₀ M₂ M₃ X => by
    have := (polyFourCycleObs4_smul lam w s h (-1 : ℝ) M₀ M₂ M₃ X).2.1; simpa using this
  have hneg3 := fun M₀ M₁ M₃ X => by
    have := (polyFourCycleObs4_smul lam w s h (-1 : ℝ) M₀ M₁ M₃ X).2.2.1; simpa using this
  have hneg4 := fun M₀ M₁ M₂ X => by
    have := (polyFourCycleObs4_smul lam w s h (-1 : ℝ) M₀ M₁ M₂ X).2.2.2; simpa using this
  have hbA (r : ℝ) (hr : r ≤ R) (M : Matrix (Fin D) (Fin D) ℂ) (hM : ‖M‖ ≤ r) (H : Matrix (Fin D) (Fin D) ℂ) :
      ‖M‖ ≤ R * (1 + Real.sqrt (frobSq H)) := by nlinarith [Real.sqrt_nonneg (frobSq H), hR1]
  have hbH (H : Matrix (Fin D) (Fin D) ℂ) : ‖H‖ ≤ R * (1 + Real.sqrt (frobSq H)) := by
    nlinarith [hnorm_le_1f H, Real.sqrt_nonneg (frobSq H), hR1]
  have hi_sum_term := hint_term (fun z => A₀ + H₀ z) (fun z => A₁ + H₁ z) (fun z => A₂ + H₂ z) (fun z => A₃ + H₃ z)
    (continuous_const.add hc0) (continuous_const.add hc1) (continuous_const.add hc2) (continuous_const.add hc3) (R := 2 * R) (by linarith)
    (fun z => (norm_add_le _ _).trans (by linarith [hbA r₀ hle_R0 A₀ hA0 (H₀ z), hbH (H₀ z)]))
    (fun z => (norm_add_le _ _).trans (by linarith [hbA r₁ hle_R1 A₁ hA1 (H₁ z), hbH (H₁ z)]))
    (fun z => (norm_add_le _ _).trans (by linarith [hbA r₂ hle_R2 A₂ hA2 (H₂ z), hbH (H₂ z)]))
    (fun z => (norm_add_le _ _).trans (by linarith [hbA r₃ hle_R3 A₃ hA3 (H₃ z), hbH (H₃ z)]))
  have hi_2 : ∀ (b₀ b₁ b₂ b₃ : Bool), Integrable (fun z => F (if b₀ then H₀ z else A₀) (if b₁ then H₁ z else A₁)
      (if b₂ then H₂ z else A₂) (if b₃ then H₃ z else A₃)) μ := fun b₀ b₁ b₂ b₃ =>
    hint_term _ _ _ _ (by cases b₀ <;> [exact continuous_const; exact hc0])
      (by cases b₁ <;> [exact continuous_const; exact hc1])
      (by cases b₂ <;> [exact continuous_const; exact hc2])
      (by cases b₃ <;> [exact continuous_const; exact hc3]) hR1
      (fun z => by cases b₀ <;> [exact hbA r₀ hle_R0 A₀ hA0 _; exact hbH _])
      (fun z => by cases b₁ <;> [exact hbA r₁ hle_R1 A₁ hA1 _; exact hbH _])
      (fun z => by cases b₂ <;> [exact hbA r₂ hle_R2 A₂ hA2 _; exact hbH _])
      (fun z => by cases b₃ <;> [exact hbA r₃ hle_R3 A₃ hA3 _; exact hbH _])
  -- Helper for 2-copy integral `∫ √(frobSq H_i) * √(frobSq H_j) ≤ K₂ * r_i * r_j` via AM–GM
  have hint_pair (Ga Gb : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ) (ra rb : ℝ)
      (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
      (ha1 : Integrable (fun z => frobSq (Ga z) ^ 2) μ) (ha2 : ∫ z, frobSq (Ga z) ∂μ ≤ K₂ * ra ^ 2)
      (hb1 : Integrable (fun z => frobSq (Gb z) ^ 2) μ) (hb2 : ∫ z, frobSq (Gb z) ∂μ ≤ K₂ * rb ^ 2)
      (hca : Continuous Ga) (hcb : Continuous Gb) :
      ∀ {fn : (I₁ → ℝ) × (I₂ → ℝ) → HsHead s h} {M : ℝ}, 0 ≤ M →
        (∀ z, ‖fn z‖ ≤ M * (Real.sqrt (frobSq (Ga z)) * Real.sqrt (frobSq (Gb z)))) →
        ‖∫ z, fn z ∂μ‖ ≤ M * (K₂ * ra * rb) := fun {fn} {M} hM hfn => by
    have hif (G : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ) (h4 : Integrable (fun z => frobSq (G z) ^ 2) μ) (hG : Continuous G) :
        Integrable (fun z => frobSq (G z)) μ :=
      ((integrable_const (1 : ℝ)).add h4).mono'
        (continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun q _ =>
          (Continuous.matrix_elem hG p q |>.norm.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (frobSq_nonneg _)]; dsimp; nlinarith [sq_nonneg (frobSq (G z) - 1)])
    have hia := hif Ga ha1 hca; have hib := hif Gb hb1 hcb
    by_cases ha0 : ra = 0
    · subst ha0; simp only [zero_pow two_ne_zero, mul_zero, zero_mul] at ha2 ⊢
      have ha_ae : (fun z => frobSq (Ga z)) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => frobSq_nonneg _) hia).mp (le_antisymm ha2 (integral_nonneg fun _ => frobSq_nonneg _))
      have h0 : fn =ᵐ[μ] 0 := ha_ae.mono fun z hz => by
        have := hfn z; simp only [Pi.zero_apply] at hz; rw [hz, Real.sqrt_zero, zero_mul, mul_zero] at this
        exact norm_le_zero_iff.mp this
      rw [integral_congr_ae h0]; simp
    · by_cases hb0 : rb = 0
      · subst hb0; simp only [zero_pow two_ne_zero, mul_zero] at hb2 ⊢
        have hb_ae : (fun z => frobSq (Gb z)) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => frobSq_nonneg _) hib).mp (le_antisymm hb2 (integral_nonneg fun _ => frobSq_nonneg _))
        have h0 : fn =ᵐ[μ] 0 := hb_ae.mono fun z hz => by
          have := hfn z; simp only [Pi.zero_apply] at hz; rw [hz, Real.sqrt_zero, mul_zero, mul_zero] at this
          exact norm_le_zero_iff.mp this
        rw [integral_congr_ae h0]; simp
      · have hrap : 0 < ra := lt_of_le_of_ne hra (Ne.symm ha0)
        have hrbp : 0 < rb := lt_of_le_of_ne hrb (Ne.symm hb0)
        have ham : ∀ z, ‖fn z‖ ≤ (M / 2 * (rb / ra)) * frobSq (Ga z) + (M / 2 * (ra / rb)) * frobSq (Gb z) := fun z => by
          have h1 := hfn z
          have h2 : Real.sqrt (frobSq (Ga z)) * Real.sqrt (frobSq (Gb z)) ≤
              (rb / (2 * ra)) * frobSq (Ga z) + (ra / (2 * rb)) * frobSq (Gb z) := by
            have hs := sq_nonneg (Real.sqrt (rb / ra) * Real.sqrt (frobSq (Ga z)) - Real.sqrt (ra / rb) * Real.sqrt (frobSq (Gb z)))
            have hsa := Real.sq_sqrt (frobSq_nonneg (Ga z)); have hsb := Real.sq_sqrt (frobSq_nonneg (Gb z))
            have hsr1 := Real.sq_sqrt (div_nonneg hrb hra); have hsr2 := Real.sq_sqrt (div_nonneg hra hrb)
            have hsr12 : Real.sqrt (rb / ra) * Real.sqrt (ra / rb) = 1 := by
              rw [← Real.sqrt_mul (div_nonneg hrb hra)]; field_simp [ha0, hb0]; simp
            have hex : (Real.sqrt (rb / ra) * Real.sqrt (frobSq (Ga z)) - Real.sqrt (ra / rb) * Real.sqrt (frobSq (Gb z))) ^ 2 =
                (rb / ra) * frobSq (Ga z) - 2 * (Real.sqrt (frobSq (Ga z)) * Real.sqrt (frobSq (Gb z))) + (ra / rb) * frobSq (Gb z) := by
              rw [sub_sq, mul_pow, mul_pow, hsr1, hsr2, hsa, hsb]
              have hmid : 2 * (Real.sqrt (rb / ra) * Real.sqrt (frobSq (Ga z))) * (Real.sqrt (ra / rb) * Real.sqrt (frobSq (Gb z))) =
                  2 * (Real.sqrt (rb / ra) * Real.sqrt (ra / rb)) * (Real.sqrt (frobSq (Ga z)) * Real.sqrt (frobSq (Gb z))) := by ring
              rw [hmid, hsr12, mul_one]
            have : rb / (2 * ra) * frobSq (Ga z) = (rb / ra) * frobSq (Ga z) / 2 := by ring
            have : ra / (2 * rb) * frobSq (Gb z) = (ra / rb) * frobSq (Gb z) / 2 := by ring
            linarith
          have : M * ((rb / (2 * ra)) * frobSq (Ga z) + (ra / (2 * rb)) * frobSq (Gb z)) =
              (M / 2 * (rb / ra)) * frobSq (Ga z) + (M / 2 * (ra / rb)) * frobSq (Gb z) := by ring
          linarith [mul_le_mul_of_nonneg_left h2 hM]
        refine (norm_integral_le_of_norm_le ((hia.const_mul (M / 2 * (rb / ra))).add (hib.const_mul (M / 2 * (ra / rb)))) (ae_of_all _ ham)).trans ?_
        simp only [Pi.add_apply]
        rw [integral_add (hia.const_mul (M / 2 * (rb / ra))) (hib.const_mul (M / 2 * (ra / rb))), integral_const_mul, integral_const_mul]
        have := mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ M / 2 * (rb / ra))
        have := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ M / 2 * (ra / rb))
        calc _ ≤ M / 2 * (rb / ra) * (K₂ * ra ^ 2) + M / 2 * (ra / rb) * (K₂ * rb ^ 2) := by linarith
          _ = M * (K₂ * ra * rb) := by field_simp [ha0, hb0]; ring
  -- Helper for 4-copy integral `∫ ∏ √(frobSq H_k) ≤ K₄ * r₀ r₁ r₂ r₃` via AM–GM
  have h4_bound : ‖∫ z, F (H₀ z) (H₁ z) (H₂ z) (H₃ z) ∂μ‖ ≤ P * (D : ℝ)⁻¹ * (K₄ * (r₀ * r₁ * r₂ * r₃)) := by
    have hpt (z : (I₁ → ℝ) × (I₂ → ℝ)) : ‖F (H₀ z) (H₁ z) (H₂ z) (H₃ z)‖ ≤
        P * (D : ℝ)⁻¹ * (Real.sqrt (frobSq (H₀ z)) * Real.sqrt (frobSq (H₁ z)) * Real.sqrt (frobSq (H₂ z)) * Real.sqrt (frobSq (H₃ z))) := by
      have h1 := hbd_f01 (H₀ z) (H₁ z) (H₂ z) (H₃ z)
      have h2 := Real.le_sqrt_of_sq_le (opNorm_sq_le_frobSq (H₂ z))
      have h3 := Real.le_sqrt_of_sq_le (opNorm_sq_le_frobSq (H₃ z))
      exact h1.trans (by
        calc P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₀ z)) * Real.sqrt (frobSq (H₁ z)) * ‖H₂ z‖ * ‖H₃ z‖)
            ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₀ z)) * Real.sqrt (frobSq (H₁ z)) * Real.sqrt (frobSq (H₂ z)) * Real.sqrt (frobSq (H₃ z))) := by gcongr
          _ = _ := by ring)
    by_cases hz : r₀ = 0 ∨ r₁ = 0 ∨ r₂ = 0 ∨ r₃ = 0
    · have h0r : r₀ * r₁ * r₂ * r₃ = 0 := by rcases hz with rfl | rfl | rfl | rfl <;> ring
      rw [h0r, mul_zero, mul_zero]
      have hkill (G : (I₁ → ℝ) × (I₂ → ℝ) → Matrix (Fin D) (Fin D) ℂ) (h4 : Integrable (fun z => frobSq (G z) ^ 2) μ)
          (hle : ∫ z, frobSq (G z) ^ 2 ∂μ ≤ 0) : (fun z => frobSq (G z)) =ᵐ[μ] 0 :=
        ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) h4).mp (le_antisymm hle (integral_nonneg fun _ => sq_nonneg _))).mono
          fun z hz' => by simp only [Pi.zero_apply] at hz' ⊢; exact sq_eq_zero_iff.mp hz'
      have hfa : (fun z => F (H₀ z) (H₁ z) (H₂ z) (H₃ z)) =ᵐ[μ] 0 := by
        rcases hz with rfl | rfl | rfl | rfl
        · exact (hkill H₀ m0.1 (by simpa using m0.2.2)).mono fun z hz' => norm_le_zero_iff.mp <| (hpt z).trans (by simp [hz'])
        · exact (hkill H₁ m1.1 (by simpa using m1.2.2)).mono fun z hz' => norm_le_zero_iff.mp <| (hpt z).trans (by simp [hz'])
        · exact (hkill H₂ m2.1 (by simpa using m2.2.2)).mono fun z hz' => norm_le_zero_iff.mp <| (hpt z).trans (by simp [hz'])
        · exact (hkill H₃ m3.1 (by simpa using m3.2.2)).mono fun z hz' => norm_le_zero_iff.mp <| (hpt z).trans (by simp [hz'])
      rw [integral_congr_ae hfa]; simp
    · push_neg at hz
      have h4am (x₀ x₁ x₂ x₃ : ℝ) : x₀ * x₁ * x₂ * x₃ ≤ (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) / 4 := by
        nlinarith [sq_nonneg (x₀ * x₁ - x₂ * x₃), sq_nonneg (x₀ ^ 2 - x₁ ^ 2), sq_nonneg (x₂ ^ 2 - x₃ ^ 2)]
      let R4 := r₀ * r₁ * r₂ * r₃
      have hR4 : 0 < R4 := by have := lt_of_le_of_ne hr0 hz.1.symm; have := lt_of_le_of_ne hr1 hz.2.1.symm; have := lt_of_le_of_ne hr2 hz.2.2.1.symm; have := lt_of_le_of_ne hr3 hz.2.2.2.symm; positivity
      have ham (z : (I₁ → ℝ) × (I₂ → ℝ)) : ‖F (H₀ z) (H₁ z) (H₂ z) (H₃ z)‖ ≤
          (P * (D : ℝ)⁻¹ * R4 / 4) * (r₀⁻¹ ^ 4 * frobSq (H₀ z) ^ 2 + r₁⁻¹ ^ 4 * frobSq (H₁ z) ^ 2 +
            r₂⁻¹ ^ 4 * frobSq (H₂ z) ^ 2 + r₃⁻¹ ^ 4 * frobSq (H₃ z) ^ 2) := by
        have ha := h4am (Real.sqrt (frobSq (H₀ z)) / r₀) (Real.sqrt (frobSq (H₁ z)) / r₁)
          (Real.sqrt (frobSq (H₂ z)) / r₂) (Real.sqrt (frobSq (H₃ z)) / r₃)
        have hsq4 (x : ℝ) (hx : 0 ≤ x) : Real.sqrt x ^ 4 = x ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hx]
        rw [div_pow, div_pow, div_pow, div_pow, hsq4 _ (frobSq_nonneg _), hsq4 _ (frobSq_nonneg _),
          hsq4 _ (frobSq_nonneg _), hsq4 _ (frobSq_nonneg _)] at ha
        simp only [div_eq_inv_mul] at ha
        have hprod : Real.sqrt (frobSq (H₀ z)) * Real.sqrt (frobSq (H₁ z)) * Real.sqrt (frobSq (H₂ z)) * Real.sqrt (frobSq (H₃ z)) =
            R4 * ((r₀⁻¹ * Real.sqrt (frobSq (H₀ z))) * (r₁⁻¹ * Real.sqrt (frobSq (H₁ z))) *
              (r₂⁻¹ * Real.sqrt (frobSq (H₂ z))) * (r₃⁻¹ * Real.sqrt (frobSq (H₃ z)))) := by
          dsimp only [R4]; field_simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
        exact (hpt z).trans (by
          rw [hprod]
          calc P * (D : ℝ)⁻¹ * (R4 * _)
              ≤ P * (D : ℝ)⁻¹ * (R4 * ((4 : ℝ)⁻¹ * ((r₀ ^ 4)⁻¹ * frobSq (H₀ z) ^ 2 + (r₁ ^ 4)⁻¹ * frobSq (H₁ z) ^ 2 +
                  (r₂ ^ 4)⁻¹ * frobSq (H₂ z) ^ 2 + (r₃ ^ 4)⁻¹ * frobSq (H₃ z) ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hR4.le) (mul_nonneg hP_nn (inv_nonneg.mpr hDpos.le))
            _ = _ := by rw [inv_pow, inv_pow, inv_pow, inv_pow]; ring)
      have hm0c : Integrable (fun z => r₀⁻¹ ^ 4 * frobSq (H₀ z) ^ 2) μ := m0.1.const_mul _
      have hm1c : Integrable (fun z => r₁⁻¹ ^ 4 * frobSq (H₁ z) ^ 2) μ := m1.1.const_mul _
      have hm2c : Integrable (fun z => r₂⁻¹ ^ 4 * frobSq (H₂ z) ^ 2) μ := m2.1.const_mul _
      have hm3c : Integrable (fun z => r₃⁻¹ ^ 4 * frobSq (H₃ z) ^ 2) μ := m3.1.const_mul _
      have hm01 : Integrable (fun z => r₀⁻¹ ^ 4 * frobSq (H₀ z) ^ 2 + r₁⁻¹ ^ 4 * frobSq (H₁ z) ^ 2) μ := hm0c.add hm1c
      have hm012 : Integrable (fun z => r₀⁻¹ ^ 4 * frobSq (H₀ z) ^ 2 + r₁⁻¹ ^ 4 * frobSq (H₁ z) ^ 2 + r₂⁻¹ ^ 4 * frobSq (H₂ z) ^ 2) μ := hm01.add hm2c
      have hi_am : Integrable (fun z => (P * (D : ℝ)⁻¹ * R4 / 4) * (r₀⁻¹ ^ 4 * frobSq (H₀ z) ^ 2 + r₁⁻¹ ^ 4 * frobSq (H₁ z) ^ 2 +
          r₂⁻¹ ^ 4 * frobSq (H₂ z) ^ 2 + r₃⁻¹ ^ 4 * frobSq (H₃ z) ^ 2)) μ := (hm012.add hm3c).const_mul _
      refine (norm_integral_le_of_norm_le hi_am (ae_of_all _ ham)).trans ?_
      rw [integral_const_mul, integral_add hm012 hm3c, integral_add hm01 hm2c, integral_add hm0c hm1c,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      have b0 := mul_le_mul_of_nonneg_left m0.2.2 (by positivity : 0 ≤ r₀⁻¹ ^ 4)
      have b1 := mul_le_mul_of_nonneg_left m1.2.2 (by positivity : 0 ≤ r₁⁻¹ ^ 4)
      have b2 := mul_le_mul_of_nonneg_left m2.2.2 (by positivity : 0 ≤ r₂⁻¹ ^ 4)
      have b3 := mul_le_mul_of_nonneg_left m3.2.2 (by positivity : 0 ≤ r₃⁻¹ ^ 4)
      have h4k : r₀⁻¹ ^ 4 * (K₄ * r₀ ^ 4) + r₁⁻¹ ^ 4 * (K₄ * r₁ ^ 4) + r₂⁻¹ ^ 4 * (K₄ * r₂ ^ 4) + r₃⁻¹ ^ 4 * (K₄ * r₃ ^ 4) = 4 * K₄ := by
        field_simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]; ring
      nlinarith [mul_nonneg (mul_nonneg hP_nn (inv_nonneg.mpr hDpos.le)) hR4.le]
  -- Combine: odd integrals vanish, 6 two-copy terms each `≤ P D⁻¹ K₂ r₀ r₁ r₂ r₃`, 1 four-copy term `≤ P D⁻¹ K₄ r₀ r₁ r₂ r₃`
  refine ⟨hi_sum_term, ?_⟩
  let oddFn (z : (I₁ → ℝ) × (I₂ → ℝ)) := F (H₀ z) A₁ A₂ A₃ + F A₀ (H₁ z) A₂ A₃ + F A₀ A₁ (H₂ z) A₃ + F A₀ A₁ A₂ (H₃ z) +
    F A₀ (H₁ z) (H₂ z) (H₃ z) + F (H₀ z) A₁ (H₂ z) (H₃ z) + F (H₀ z) (H₁ z) A₂ (H₃ z) + F (H₀ z) (H₁ z) (H₂ z) A₃
  have hodd0 : (∫ z, oddFn z ∂μ) = 0 := integral_gauss_prod_odd_eq_zero oddFn fun z => by
    dsimp only [oddFn, F]; rw [ho0 z, ho1 z, ho2 z, ho3 z, hneg1, hneg2, hneg3, hneg4,
      hneg2, hneg3, hneg4, hneg1, hneg3, hneg4, hneg1, hneg2, hneg4, hneg1, hneg2, hneg3]; abel
  have hi_o1 : Integrable (fun z => F (H₀ z) A₁ A₂ A₃) μ := by simpa using hi_2 true false false false
  have hi_o2 : Integrable (fun z => F A₀ (H₁ z) A₂ A₃) μ := by simpa using hi_2 false true false false
  have hi_o3 : Integrable (fun z => F A₀ A₁ (H₂ z) A₃) μ := by simpa using hi_2 false false true false
  have hi_o4 : Integrable (fun z => F A₀ A₁ A₂ (H₃ z)) μ := by simpa using hi_2 false false false true
  have hi_o5 : Integrable (fun z => F A₀ (H₁ z) (H₂ z) (H₃ z)) μ := by simpa using hi_2 false true true true
  have hi_o6 : Integrable (fun z => F (H₀ z) A₁ (H₂ z) (H₃ z)) μ := by simpa using hi_2 true false true true
  have hi_o7 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ (H₃ z)) μ := by simpa using hi_2 true true false true
  have hi_o8 : Integrable (fun z => F (H₀ z) (H₁ z) (H₂ z) A₃) μ := by simpa using hi_2 true true true false
  have hi_odd : Integrable oddFn μ := ((((((hi_o1.add hi_o2).add hi_o3).add hi_o4).add hi_o5).add hi_o6).add hi_o7).add hi_o8
  have hi_01 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ A₃) μ := by simpa using hi_2 true true false false
  have hi_12 : Integrable (fun z => F A₀ (H₁ z) (H₂ z) A₃) μ := by simpa using hi_2 false true true false
  have hi_23 : Integrable (fun z => F A₀ A₁ (H₂ z) (H₃ z)) μ := by simpa using hi_2 false false true true
  have hi_30 : Integrable (fun z => F (H₀ z) A₁ A₂ (H₃ z)) μ := by simpa using hi_2 true false false true
  have hi_02 : Integrable (fun z => F (H₀ z) A₁ (H₂ z) A₃) μ := by simpa using hi_2 true false true false
  have hi_13 : Integrable (fun z => F A₀ (H₁ z) A₂ (H₃ z)) μ := by simpa using hi_2 false true false true
  have hi_4 : Integrable (fun z => F (H₀ z) (H₁ z) (H₂ z) (H₃ z)) μ := by simpa using hi_2 true true true true
  have hi_0112 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃) μ := hi_01.add hi_12
  have hi_e3 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃ + F A₀ A₁ (H₂ z) (H₃ z)) μ := hi_0112.add hi_23
  have hi_e4 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃ + F A₀ A₁ (H₂ z) (H₃ z) + F (H₀ z) A₁ A₂ (H₃ z)) μ := hi_e3.add hi_30
  have hi_e5 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃ + F A₀ A₁ (H₂ z) (H₃ z) + F (H₀ z) A₁ A₂ (H₃ z) + F (H₀ z) A₁ (H₂ z) A₃) μ := hi_e4.add hi_02
  have hi_ev2 : Integrable (fun z => F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃ + F A₀ A₁ (H₂ z) (H₃ z) + F (H₀ z) A₁ A₂ (H₃ z) + F (H₀ z) A₁ (H₂ z) A₃ + F A₀ (H₁ z) A₂ (H₃ z)) μ := hi_e5.add hi_13
  have hi_co : Integrable (fun z => F A₀ A₁ A₂ A₃ + oddFn z) μ := (integrable_const (F A₀ A₁ A₂ A₃)).add hi_odd
  have hi_coe : Integrable (fun z => F A₀ A₁ A₂ A₃ + oddFn z + (F (H₀ z) (H₁ z) A₂ A₃ + F A₀ (H₁ z) (H₂ z) A₃ + F A₀ A₁ (H₂ z) (H₃ z) + F (H₀ z) A₁ A₂ (H₃ z) + F (H₀ z) A₁ (H₂ z) A₃ + F A₀ (H₁ z) A₂ (H₃ z))) μ := hi_co.add hi_ev2
  have hint_eq : (∫ z, F (A₀ + H₀ z) (A₁ + H₁ z) (A₂ + H₂ z) (A₃ + H₃ z) ∂μ) - F A₀ A₁ A₂ A₃ =
      (∫ z, F (H₀ z) (H₁ z) A₂ A₃ ∂μ) + (∫ z, F A₀ (H₁ z) (H₂ z) A₃ ∂μ) +
      (∫ z, F A₀ A₁ (H₂ z) (H₃ z) ∂μ) + (∫ z, F (H₀ z) A₁ A₂ (H₃ z) ∂μ) +
      (∫ z, F (H₀ z) A₁ (H₂ z) A₃ ∂μ) + (∫ z, F A₀ (H₁ z) A₂ (H₃ z) ∂μ) +
      (∫ z, F (H₀ z) (H₁ z) (H₂ z) (H₃ z) ∂μ) := by
    simp_rw [hexp]
    rw [integral_add hi_coe hi_4, integral_add hi_co hi_ev2,
      integral_add (integrable_const (F A₀ A₁ A₂ A₃)) hi_odd, integral_const, probReal_univ, one_smul, hodd0,
      integral_add hi_e5 hi_13, integral_add hi_e4 hi_02, integral_add hi_e3 hi_30,
      integral_add hi_0112 hi_23, integral_add hi_01 hi_12]; abel
  have b01 := hint_pair H₀ H₁ r₀ r₁ hr0 hr1 m0.1 m0.2.1 m1.1 m1.2.1 hc0 hc1
    (fn := fun z => F (H₀ z) (H₁ z) A₂ A₃) (M := P * (D : ℝ)⁻¹ * (r₂ * r₃)) (by positivity) fun z =>
    ((hbd_f01 _ _ _ _).trans (by gcongr : P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₀ z)) * Real.sqrt (frobSq (H₁ z)) * ‖A₂‖ * ‖A₃‖) ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₀ z)) * Real.sqrt (frobSq (H₁ z)) * r₂ * r₃))).trans_eq (by ring)
  have b12 := hint_pair H₁ H₂ r₁ r₂ hr1 hr2 m1.1 m1.2.1 m2.1 m2.2.1 hc1 hc2
    (fn := fun z => F A₀ (H₁ z) (H₂ z) A₃) (M := P * (D : ℝ)⁻¹ * (r₃ * r₀)) (by positivity) fun z => by
    dsimp only; rw [← hcyc A₀ (H₁ z) (H₂ z) A₃]
    exact ((hbd_f01 _ _ _ _).trans (by gcongr : P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₁ z)) * Real.sqrt (frobSq (H₂ z)) * ‖A₃‖ * ‖A₀‖) ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₁ z)) * Real.sqrt (frobSq (H₂ z)) * r₃ * r₀))).trans_eq (by ring)
  have b23 := hint_pair H₂ H₃ r₂ r₃ hr2 hr3 m2.1 m2.2.1 m3.1 m3.2.1 hc2 hc3
    (fn := fun z => F A₀ A₁ (H₂ z) (H₃ z)) (M := P * (D : ℝ)⁻¹ * (r₀ * r₁)) (by positivity) fun z => by
    dsimp only; rw [← hcyc A₀ A₁ (H₂ z) (H₃ z), ← hcyc A₁ (H₂ z) (H₃ z) A₀]
    exact ((hbd_f01 _ _ _ _).trans (by gcongr : P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₂ z)) * Real.sqrt (frobSq (H₃ z)) * ‖A₀‖ * ‖A₁‖) ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₂ z)) * Real.sqrt (frobSq (H₃ z)) * r₀ * r₁))).trans_eq (by ring)
  have b30 := hint_pair H₃ H₀ r₃ r₀ hr3 hr0 m3.1 m3.2.1 m0.1 m0.2.1 hc3 hc0
    (fn := fun z => F (H₀ z) A₁ A₂ (H₃ z)) (M := P * (D : ℝ)⁻¹ * (r₁ * r₂)) (by positivity) fun z => by
    dsimp only; rw [hcyc (H₃ z) (H₀ z) A₁ A₂]
    exact ((hbd_f01 _ _ _ _).trans (by gcongr : P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₃ z)) * Real.sqrt (frobSq (H₀ z)) * ‖A₁‖ * ‖A₂‖) ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₃ z)) * Real.sqrt (frobSq (H₀ z)) * r₁ * r₂))).trans_eq (by ring)
  have b02 := hint_pair H₀ H₂ r₀ r₂ hr0 hr2 m0.1 m0.2.1 m2.1 m2.2.1 hc0 hc2
    (fn := fun z => F (H₀ z) A₁ (H₂ z) A₃) (M := P * (D : ℝ)⁻¹ * (r₁ * r₃)) (by positivity) fun z =>
    ((hbd_f02 _ _ _ _).trans (by gcongr : P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₀ z)) * ‖A₁‖ * Real.sqrt (frobSq (H₂ z)) * ‖A₃‖) ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₀ z)) * r₁ * Real.sqrt (frobSq (H₂ z)) * r₃))).trans_eq (by ring)
  have b13 := hint_pair H₁ H₃ r₁ r₃ hr1 hr3 m1.1 m1.2.1 m3.1 m3.2.1 hc1 hc3
    (fn := fun z => F A₀ (H₁ z) A₂ (H₃ z)) (M := P * (D : ℝ)⁻¹ * (r₂ * r₀)) (by positivity) fun z => by
    dsimp only; rw [← hcyc A₀ (H₁ z) A₂ (H₃ z)]
    exact ((hbd_f02 _ _ _ _).trans (by gcongr : P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₁ z)) * ‖A₂‖ * Real.sqrt (frobSq (H₃ z)) * ‖A₀‖) ≤ P * ((D : ℝ)⁻¹ * Real.sqrt (frobSq (H₁ z)) * r₂ * Real.sqrt (frobSq (H₃ z)) * r₀))).trans_eq (by ring)
  rw [hint_eq]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b01 b12) b23) b30) b02) b13) h4_bound
  dsimp only [] at hsum ⊢
  refine hsum.trans ?_
  have hnn : 0 ≤ P * (D : ℝ)⁻¹ * (K₄ * (r₀ * r₁ * r₂ * r₃)) := by positivity
  have h16 : 6 * (P * (D : ℝ)⁻¹ * (K₂ * (r₀ * r₁ * r₂ * r₃))) + P * (D : ℝ)⁻¹ * (K₄ * (r₀ * r₁ * r₂ * r₃)) ≤
      6 * C_pw * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (D : ℝ)⁻¹ * (K₂ + K₄) * (r₀ * r₁ * r₂ * r₃) := by
    have : 6 * C_pw * ((h : ℝ) + 1) ^ (4 * s + 8) * polyWallR lam ^ (4 * h) * (D : ℝ)⁻¹ * (K₂ + K₄) * (r₀ * r₁ * r₂ * r₃) =
        6 * (P * (D : ℝ)⁻¹ * (K₂ * (r₀ * r₁ * r₂ * r₃))) + 6 * (P * (D : ℝ)⁻¹ * (K₄ * (r₀ * r₁ * r₂ * r₃))) := by
      dsimp only [P]; ring
    linarith
  linarith

end SourceChecksAndFieldElim

end SixBirdsBH.Replica.Gravitational.WallChart
