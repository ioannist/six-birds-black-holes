import SixBirdsBH.Replica.Gravitational.BohrRawQEdge
import SixBirdsBH.Replica.Gravitational.BohrWindingNorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact q-Mehler kernel factorization, separated Chebyshev log-series,
and dimension-uniform Schur multiplier and diagonal ratio bounds. -/
noncomputable section
open Matrix Finset Polynomial Polynomial.Chebyshev Set Real Filter
open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

/-- One factor of the q-Mehler denominator in normalized spectral variables. -/
def bohrMehlerDenomFactor (u x y : ℝ) : ℝ :=
  (1 - u ^ 2) ^ 2 - 4 * u * (1 + u ^ 2) * x * y + 4 * u ^ 2 * (x ^ 2 + y ^ 2)

/-- The exact q-Mehler kernel `K(x,y) = k_{q^2}(x/a, y/a)` at `q = exp(-lam)`. -/
def bohrMehlerKernel (lam x y : ℝ) : ℝ :=
  let q := canonicalHeatQ lam
  let r := q ^ 2
  let a := bohrRawRadius lam
  (∏' j : ℕ, (1 - r ^ 2 * q ^ j)) /
    (∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) (x / a) (y / a))

/-- The square-root kernel ratio `sqrt(K(x,y) / K(s₁, s₂))`. -/
def bohrMehlerRatio (lam x y s₁ s₂ : ℝ) : ℝ :=
  Real.sqrt (bohrMehlerKernel lam x y / bohrMehlerKernel lam s₁ s₂)

/-- The base off-diagonal source matrix obtained by Schur multiplication with
`sqrt(K(z_i, z_j) / K(s_i, s_j))`. -/
def bohrMehlerBaseMatrix {D : ℕ} (lam : ℝ) (z s : Fin D → ℝ)
    (C : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  bohrWindingSchur (fun i j => bohrMehlerRatio lam (z i) (z j) (s i) (s j)) C

/-- Positive separated Chebyshev coefficient of `(1/2) log K` at mode `k + 1`. -/
def bohrMehlerLogCoeff (lam : ℝ) (k : ℕ) : ℝ :=
  2 * (canonicalHeatQ lam ^ 2) ^ (k + 1) /
    ((k + 1 : ℝ) * (1 - (canonicalHeatQ lam) ^ (k + 1)))

/-- Dimension-independent `ℓ¹` price of the separated log-kernel series. -/
def bohrMehlerLogPrice (lam : ℝ) : ℝ :=
  ∑' k : ℕ, bohrMehlerLogCoeff lam k

private theorem bohr_mehler_norm_sq_phase (u α : ℝ) :
    ‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
      1 - 2 * u * Real.cos α + u ^ 2 := by
  have he : ((1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
      ((1 - u * Real.cos α : ℝ) : ℂ) + ((-(u * Real.sin α) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  rw [he, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  nlinarith [Real.cos_sq_add_sin_sq α]

private theorem bohr_mehler_denom_factor_trig (u θ φ : ℝ) :
    bohrMehlerDenomFactor u (Real.cos θ) (Real.cos φ) =
      ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 *
        ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  rw [bohr_mehler_norm_sq_phase, bohr_mehler_norm_sq_phase, bohrMehlerDenomFactor]
  have hsum : Real.cos (θ + φ) + Real.cos (θ - φ) = 2 * Real.cos θ * Real.cos φ := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  have hprod : Real.cos (θ + φ) * Real.cos (θ - φ) = Real.cos θ ^ 2 + Real.cos φ ^ 2 - 1 := by
    rw [Real.cos_add, Real.cos_sub]
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq φ]
  calc
    (1 - u ^ 2) ^ 2 - 4 * u * (1 + u ^ 2) * Real.cos θ * Real.cos φ +
        4 * u ^ 2 * (Real.cos θ ^ 2 + Real.cos φ ^ 2)
      = (1 + u ^ 2) ^ 2 - 2 * u * (1 + u ^ 2) * (2 * Real.cos θ * Real.cos φ) +
          4 * u ^ 2 * (Real.cos θ ^ 2 + Real.cos φ ^ 2 - 1) := by ring
    _ = (1 + u ^ 2) ^ 2 - 2 * u * (1 + u ^ 2) * (Real.cos (θ + φ) + Real.cos (θ - φ)) +
          4 * u ^ 2 * (Real.cos (θ + φ) * Real.cos (θ - φ)) := by rw [hsum, hprod]
    _ = (1 - 2 * u * Real.cos (θ + φ) + u ^ 2) * (1 - 2 * u * Real.cos (θ - φ) + u ^ 2) := by ring

private theorem bohr_mehler_denom_factor_lower {u x y : ℝ}
    (hu₀ : 0 ≤ u) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (1 - u) ^ 4 ≤ bohrMehlerDenomFactor u x y := by
  let θ := Real.arccos x
  let φ := Real.arccos y
  have hθ : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hφ : Real.cos φ = y := Real.cos_arccos (abs_le.mp hy).1 (abs_le.mp hy).2
  rw [← hθ, ← hφ, bohr_mehler_denom_factor_trig, bohr_mehler_norm_sq_phase,
    bohr_mehler_norm_sq_phase]
  have h₁ : (1 - u) ^ 2 ≤ 1 - 2 * u * Real.cos (θ + φ) + u ^ 2 := by
    nlinarith [Real.cos_le_one (θ + φ)]
  have h₂ : (1 - u) ^ 2 ≤ 1 - 2 * u * Real.cos (θ - φ) + u ^ 2 := by
    nlinarith [Real.cos_le_one (θ - φ)]
  have hp : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
  calc
    (1 - u) ^ 4 = (1 - u) ^ 2 * (1 - u) ^ 2 := by ring
    _ ≤ _ := mul_le_mul h₁ h₂ hp (hp.trans h₁)

private theorem bohr_mehler_denom_factor_pos {u x y : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 < bohrMehlerDenomFactor u x y :=
  (pow_pos (sub_pos.mpr hu₁) 4).trans_le (bohr_mehler_denom_factor_lower hu₀ hx hy)

private theorem bohr_mehler_phase_neg_log_series {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) (α : ℝ) :
    HasSum (fun k : ℕ => 2 * (u ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * α))
      (-Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2)) := by
  let z : ℂ := (u : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu₀, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hu₁
  have hsum : HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (-Complex.log (1 - z)) :=
    Complex.hasSum_taylorSeries_neg_log hz
  have hre : HasSum (fun n : ℕ => (z ^ n / (n : ℂ)).re) ((-Complex.log (1 - z)).re) :=
    Complex.reCLM.hasSum hsum
  have hshift : HasSum (fun k : ℕ => (z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re)
      ((-Complex.log (1 - z)).re) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (z ^ n / (n : ℂ)).re) 1).mpr hre
    simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, Complex.zero_re, sub_zero] using h
  have hmul := hshift.mul_left 2
  have htarget : 2 * (-Complex.log (1 - z)).re =
      -Real.log (‖(1 : ℂ) - z‖ ^ 2) := by
    rw [Complex.neg_re, Complex.log_re, Real.log_pow]
    push_cast
    ring
  rw [htarget] at hmul
  refine hmul.congr_fun fun k => ?_
  have hzk : z ^ (k + 1) = ((u ^ (k + 1) : ℝ) : ℂ) *
      Complex.exp (((((k + 1 : ℕ) : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [hzk, Complex.exp_mul_I, show ((k + 1 : ℕ) : ℂ) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl]
  simp only [mul_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
    div_eq_mul_inv, ← Complex.ofReal_inv, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  push_cast
  ring

private theorem bohr_mehler_denom_factor_neg_log_series {u x y : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    HasSum (fun k : ℕ => 4 * (u ^ (k + 1) / (k + 1 : ℝ)) *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y)
      (-Real.log (bohrMehlerDenomFactor u x y)) := by
  let θ := Real.arccos x
  let φ := Real.arccos y
  have hθ : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have hφ : Real.cos φ = y := Real.cos_arccos (abs_le.mp hy).1 (abs_le.mp hy).2
  have h₁ := bohr_mehler_phase_neg_log_series hu₀ hu₁ (θ + φ)
  have h₂ := bohr_mehler_phase_neg_log_series hu₀ hu₁ (θ - φ)
  have hadd := h₁.add h₂
  have hp₁ : 0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [bohr_mehler_norm_sq_phase]
    nlinarith [Real.cos_le_one (θ + φ), sq_pos_of_pos (sub_pos.mpr hu₁)]
  have hp₂ : 0 < ‖(1 : ℂ) - (u : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [bohr_mehler_norm_sq_phase]
    nlinarith [Real.cos_le_one (θ - φ), sq_pos_of_pos (sub_pos.mpr hu₁)]
  have htarget : -Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
      -Real.log (‖(1 : ℂ) - (u : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      -Real.log (bohrMehlerDenomFactor u x y) := by
    rw [← neg_add, ← Real.log_mul hp₁.ne' hp₂.ne', ← bohr_mehler_denom_factor_trig, hθ, hφ]
  rw [htarget] at hadd
  refine hadd.congr_fun fun k => ?_
  have hTx : (T ℝ ((k : ℤ) + 1)).eval x = Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
    rw [← hθ, T_real_cos]
    push_cast
    rfl
  have hTy : (T ℝ ((k : ℤ) + 1)).eval y = Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
    rw [← hφ, T_real_cos]
    push_cast
    rfl
  rw [hTx, hTy]
  have hcos : Real.cos (((k + 1 : ℕ) : ℝ) * (θ + φ)) + Real.cos (((k + 1 : ℕ) : ℝ) * (θ - φ)) =
      2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
    ring
  symm
  calc
    2 * (u ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (θ + φ)) +
        2 * (u ^ (k + 1) / (k + 1 : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * (θ - φ))
      = 2 * (u ^ (k + 1) / (k + 1 : ℝ)) *
          (Real.cos (((k + 1 : ℕ) : ℝ) * (θ + φ)) + Real.cos (((k + 1 : ℕ) : ℝ) * (θ - φ))) := by
        ring
    _ = 4 * (u ^ (k + 1) / (k + 1 : ℝ)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
        rw [hcos]; ring

theorem bohr_mehler_log_price_summable {lam : ℝ} (h : 0 < lam) :
    Summable (bohrMehlerLogCoeff lam) := by
  let q := canonicalHeatQ lam
  let r := q ^ 2
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr₁ : r < 1 := pow_lt_one₀ hq₀ hq₁ (by decide)
  have hgeo : Summable (fun k : ℕ => (2 / (1 - q)) * r ^ (k + 1)) := by
    simpa only [pow_succ, mul_assoc] using
      ((summable_geometric_of_lt_one hr₀ hr₁).mul_right r).mul_left (2 / (1 - q))
  refine hgeo.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · have hqk : q ^ (k + 1) < 1 := pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero k)
    have hden : 0 < 1 - q ^ (k + 1) := sub_pos.mpr hqk
    unfold bohrMehlerLogCoeff
    positivity
  · have hqk : q ^ (k + 1) ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq₀ hq₁.le (Nat.succ_pos k)
    have hden : 1 - q ≤ (k + 1 : ℝ) * (1 - q ^ (k + 1)) := by
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hqsub : 1 - q ≤ 1 - q ^ (k + 1) := sub_le_sub_left hqk 1
      nlinarith [sub_pos.mpr hq₁]
    change 2 * r ^ (k + 1) / ((k + 1 : ℝ) * (1 - q ^ (k + 1))) ≤ (2 / (1 - q)) * r ^ (k + 1)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq₁) hden

private theorem bohr_mehler_numer_pos {lam : ℝ} (h : 0 < lam) :
    0 < ∏' j : ℕ, (1 - (canonicalHeatQ lam ^ 2) ^ 2 * canonicalHeatQ lam ^ j) := by
  let q := canonicalHeatQ lam
  let r := q ^ 2
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hr₂ : r ^ 2 < 1 := pow_lt_one₀ (sq_nonneg q) (pow_lt_one₀ hq₀.le hq₁ (by decide)) (by decide)
  have hfac (j : ℕ) : 0 < 1 - r ^ 2 * q ^ j := by
    have hle : r ^ 2 * q ^ j ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ hq₀.le hq₁.le)
    linarith
  have hlog : Summable (fun j : ℕ => Real.log (1 - r ^ 2 * q ^ j)) := by
    have hgeo : Summable (fun j : ℕ => (r ^ 2 / (1 - r ^ 2)) * q ^ j) :=
      (summable_geometric_of_lt_one hq₀.le hq₁).mul_left _
    have hneg : Summable (fun j : ℕ => -Real.log (1 - r ^ 2 * q ^ j)) := by
      refine hgeo.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      · exact neg_nonneg.mpr (Real.log_nonpos (hfac j).le (sub_le_self _ (by positivity)))
      · have hle : r ^ 2 * q ^ j ≤ r ^ 2 := mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ hq₀.le hq₁.le)
        have hl := Real.one_sub_inv_le_log_of_pos (hfac j)
        have h1 : -Real.log (1 - r ^ 2 * q ^ j) ≤ (1 - r ^ 2 * q ^ j)⁻¹ - 1 := by linarith
        have h2 : (1 - r ^ 2 * q ^ j)⁻¹ - 1 = r ^ 2 * q ^ j / (1 - r ^ 2 * q ^ j) := by
          field_simp [(hfac j).ne']; ring
        have h3 : r ^ 2 * q ^ j / (1 - r ^ 2 * q ^ j) ≤ r ^ 2 * q ^ j / (1 - r ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hr₂) (sub_le_sub_left hle 1)
        exact (h1.trans_eq h2).trans (h3.trans_eq (by ring))
    simpa only [neg_neg] using hneg.neg
  have heq := Real.rexp_tsum_eq_tprod hfac hlog
  rw [← heq]
  exact Real.exp_pos _

set_option maxHeartbeats 800000 in
private theorem bohr_mehler_denom_log_tsum {lam x y : ℝ} (h : 0 < lam)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 < (∏' j : ℕ, bohrMehlerDenomFactor (canonicalHeatQ lam ^ 2 * canonicalHeatQ lam ^ j) x y) ∧
    HasSum (fun k : ℕ => 2 * bohrMehlerLogCoeff lam k *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y)
      (-Real.log (∏' j : ℕ,
        bohrMehlerDenomFactor (canonicalHeatQ lam ^ 2 * canonicalHeatQ lam ^ j) x y)) := by
  let q := canonicalHeatQ lam
  let r := q ^ 2
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  have hr₀ : 0 < r := sq_pos_of_pos hq₀
  have hr₁ : r < 1 := pow_lt_one₀ hq₀.le hq₁ (by decide)
  have hu₀ (j : ℕ) : 0 ≤ r * q ^ j := mul_nonneg hr₀.le (pow_nonneg hq₀.le j)
  have hu₁ (j : ℕ) : r * q ^ j < 1 :=
    (mul_le_of_le_one_right hr₀.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hr₁
  let f : ℕ → ℕ → ℝ := fun j k =>
    4 * ((r * q ^ j) ^ (k + 1) / (k + 1 : ℝ)) *
      (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y
  have hf_bound (p : ℕ × ℕ) : |Function.uncurry f p| ≤ 4 * r ^ (p.2 + 1) * q ^ p.1 := by
    change |4 * ((r * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℝ)) *
      (T ℝ ((p.2 : ℤ) + 1)).eval x * (T ℝ ((p.2 : ℤ) + 1)).eval y| ≤ _
    have hfac_nonneg : 0 ≤ (r * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℝ) :=
      div_nonneg (pow_nonneg (hu₀ p.1) _) (by positivity)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      abs_of_nonneg hfac_nonneg]
    have hTx : |(T ℝ ((p.2 : ℤ) + 1)).eval x| ≤ 1 := abs_eval_T_real_le_one _ hx
    have hTy : |(T ℝ ((p.2 : ℤ) + 1)).eval y| ≤ 1 := abs_eval_T_real_le_one _ hy
    have hdiv : (r * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℝ) ≤ r ^ (p.2 + 1) * q ^ p.1 := by
      have hk1 : (1 : ℝ) ≤ (p.2 + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      have hpow : (r * q ^ p.1) ^ (p.2 + 1) ≤ r ^ (p.2 + 1) * q ^ p.1 := by
        rw [mul_pow, ← pow_mul q p.1 (p.2 + 1)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq₀.le hq₁.le (Nat.le_mul_of_pos_right p.1 (Nat.succ_pos p.2)))
          (pow_nonneg hr₀.le _)
      exact (div_le_self (pow_nonneg (hu₀ p.1) _) hk1).trans hpow
    have h1 : 4 * ((r * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℝ)) ≤ 4 * (r ^ (p.2 + 1) * q ^ p.1) :=
      mul_le_mul_of_nonneg_left hdiv (by norm_num)
    have h2 : 4 * ((r * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℝ)) * |(T ℝ ((p.2 : ℤ) + 1)).eval x| ≤
        4 * (r ^ (p.2 + 1) * q ^ p.1) :=
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) hfac_nonneg) hTx).trans h1
    have h3 : 4 * ((r * q ^ p.1) ^ (p.2 + 1) / (p.2 + 1 : ℝ)) *
        |(T ℝ ((p.2 : ℤ) + 1)).eval x| * |(T ℝ ((p.2 : ℤ) + 1)).eval y| ≤
        4 * (r ^ (p.2 + 1) * q ^ p.1) :=
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hfac_nonneg) (abs_nonneg _)) hTy).trans h2
    exact h3.trans_eq (by ring)
  have hmaj : Summable (fun p : ℕ × ℕ => 4 * r ^ (p.2 + 1) * q ^ p.1) := by
    have h1 : Summable (fun j : ℕ => q ^ j) := summable_geometric_of_lt_one hq₀.le hq₁
    have h2 : Summable (fun k : ℕ => 4 * r ^ (k + 1)) := by
      simpa only [pow_succ, mul_assoc] using
        ((summable_geometric_of_lt_one hr₀.le hr₁).mul_right r).mul_left 4
    exact (h1.mul_of_nonneg h2 (fun _ => pow_nonneg hq₀.le _)
      (fun _ => mul_nonneg (by norm_num) (pow_nonneg hr₀.le _))).congr fun p => mul_comm _ _
  have hfnorm : Summable (fun p : ℕ × ℕ => ‖Function.uncurry f p‖) :=
    hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      simpa only [Real.norm_eq_abs] using hf_bound p)
  have hfsum : Summable (Function.uncurry f) := hfnorm.of_norm
  have hrow (j : ℕ) : HasSum (fun k : ℕ => f j k)
      (-Real.log (bohrMehlerDenomFactor (r * q ^ j) x y)) :=
    bohr_mehler_denom_factor_neg_log_series (hu₀ j) (hu₁ j) hx hy
  have hcol (k : ℕ) : HasSum (fun j : ℕ => f j k)
      (2 * bohrMehlerLogCoeff lam k *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y) := by
    have hqk₀ : 0 ≤ q ^ (k + 1) := pow_nonneg hq₀.le _
    have hqk₁ : q ^ (k + 1) < 1 := pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)
    have hgeo := hasSum_geometric_of_lt_one hqk₀ hqk₁
    have hsc := hgeo.mul_left
      (4 * (r ^ (k + 1) / (k + 1 : ℝ)) *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y)
    have htarget : 4 * (r ^ (k + 1) / (k + 1 : ℝ)) *
        (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y * (1 - q ^ (k + 1))⁻¹ =
        2 * bohrMehlerLogCoeff lam k *
          (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y := by
      unfold bohrMehlerLogCoeff
      dsimp [q, r]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [htarget] at hsc
    refine hsc.congr_fun fun j => ?_
    dsimp [f]
    rw [mul_pow, ← pow_mul q j (k + 1), mul_comm j (k + 1), pow_mul]
    ring
  have hlog_neg_sum : Summable (fun j : ℕ => -Real.log (bohrMehlerDenomFactor (r * q ^ j) x y)) := by
    have hrow_le (j : ℕ) : ‖-Real.log (bohrMehlerDenomFactor (r * q ^ j) x y)‖ ≤
        (4 * r / (1 - r)) * q ^ j := by
      rw [← (hrow j).tsum_eq]
      have hmaj_j : HasSum (fun k : ℕ => 4 * r ^ (k + 1) * q ^ j) ((4 * r / (1 - r)) * q ^ j) := by
        have hgeo := (((hasSum_geometric_of_lt_one hr₀.le hr₁).mul_right r).mul_left 4).mul_right (q ^ j)
        rw [show 4 * ((1 - r)⁻¹ * r) * q ^ j = (4 * r / (1 - r)) * q ^ j by
          rw [div_eq_mul_inv]; ring] at hgeo
        exact hgeo.congr_fun fun k => by rw [pow_succ]
      have hfn : Summable (fun k : ℕ => ‖f j k‖) :=
        hmaj_j.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by simpa only [Real.norm_eq_abs] using hf_bound (j, k))
      exact (norm_tsum_le_tsum_norm hfn).trans
        ((hfn.tsum_le_tsum (fun k => by simpa only [Real.norm_eq_abs] using hf_bound (j, k))
          hmaj_j.summable).trans_eq hmaj_j.tsum_eq)
    exact Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left (4 * r / (1 - r))) hrow_le
  have hlog_sum : Summable (fun j : ℕ => Real.log (bohrMehlerDenomFactor (r * q ^ j) x y)) := by
    simpa only [neg_neg] using hlog_neg_sum.neg
  have hfac_pos (j : ℕ) : 0 < bohrMehlerDenomFactor (r * q ^ j) x y :=
    bohr_mehler_denom_factor_pos (hu₀ j) (hu₁ j) hx hy
  have hprod_eq : Real.exp (∑' j : ℕ, Real.log (bohrMehlerDenomFactor (r * q ^ j) x y)) =
      ∏' j : ℕ, bohrMehlerDenomFactor (r * q ^ j) x y :=
    Real.rexp_tsum_eq_tprod hfac_pos hlog_sum
  refine ⟨hprod_eq ▸ Real.exp_pos _, ?_⟩
  rw [← hprod_eq, Real.log_exp, ← tsum_neg]
  have hcomm : ∑' k : ℕ, ∑' j : ℕ, f j k = ∑' j : ℕ, ∑' k : ℕ, f j k :=
    hfsum.tsum_comm
  have hksum_target : Summable (fun k : ℕ => 2 * bohrMehlerLogCoeff lam k *
      (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y) := by
    refine Summable.of_norm_bounded ((bohr_mehler_log_price_summable h).mul_left 2) fun k => ?_
    have hcoeff_nonneg : 0 ≤ bohrMehlerLogCoeff lam k := by
      have hqk : q ^ (k + 1) < 1 := pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)
      have hden : 0 < 1 - q ^ (k + 1) := sub_pos.mpr hqk
      unfold bohrMehlerLogCoeff
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hcoeff_nonneg]
    have hTx : |(T ℝ ((k : ℤ) + 1)).eval x| ≤ 1 := abs_eval_T_real_le_one _ hx
    have hTy : |(T ℝ ((k : ℤ) + 1)).eval y| ≤ 1 := abs_eval_T_real_le_one _ hy
    have h1 : 2 * bohrMehlerLogCoeff lam k * |(T ℝ ((k : ℤ) + 1)).eval x| ≤
        2 * bohrMehlerLogCoeff lam k :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) hcoeff_nonneg) hTx
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hcoeff_nonneg) (abs_nonneg _)) hTy).trans h1
  have hksum' : HasSum (fun k : ℕ => 2 * bohrMehlerLogCoeff lam k *
      (T ℝ ((k : ℤ) + 1)).eval x * (T ℝ ((k : ℤ) + 1)).eval y)
      (∑' k : ℕ, ∑' j : ℕ, f j k) := by
    have h := hksum_target.hasSum
    rwa [tsum_congr fun k => (hcol k).tsum_eq.symm] at h
  have heq : (∑' k : ℕ, ∑' j : ℕ, f j k) =
      ∑' j : ℕ, -Real.log (bohrMehlerDenomFactor (r * q ^ j) x y) := by
    rw [hcomm]
    exact tsum_congr fun j => (hrow j).tsum_eq
  rwa [heq] at hksum'

/-- Positivity of the exact q-Mehler kernel on the full spectral square. -/
theorem bohr_mehler_kernel_pos {lam x y : ℝ} (h : 0 < lam)
    (hx : |x / bohrRawRadius lam| ≤ 1) (hy : |y / bohrRawRadius lam| ≤ 1) :
    0 < bohrMehlerKernel lam x y :=
  div_pos (bohr_mehler_numer_pos h) (bohr_mehler_denom_log_tsum h hx hy).1

/-- Separated Chebyshev expansion of `(1/2) log(K(x,y) / K(s₁,s₂))` on the spectral square. -/
theorem bohr_mehler_log_ratio_series {lam x y s₁ s₂ : ℝ} (h : 0 < lam)
    (hx : |x / bohrRawRadius lam| ≤ 1) (hy : |y / bohrRawRadius lam| ≤ 1)
    (hs₁ : |s₁ / bohrRawRadius lam| ≤ 1) (hs₂ : |s₂ / bohrRawRadius lam| ≤ 1) :
    HasSum (fun k : ℕ => bohrMehlerLogCoeff lam k *
        ((T ℝ ((k : ℤ) + 1)).eval (x / bohrRawRadius lam) *
          (T ℝ ((k : ℤ) + 1)).eval (y / bohrRawRadius lam) -
         (T ℝ ((k : ℤ) + 1)).eval (s₁ / bohrRawRadius lam) *
          (T ℝ ((k : ℤ) + 1)).eval (s₂ / bohrRawRadius lam)))
      ((1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam s₁ s₂)) := by
  obtain ⟨hd₁, hs_xy⟩ := bohr_mehler_denom_log_tsum h hx hy
  obtain ⟨hd₂, hs_s⟩ := bohr_mehler_denom_log_tsum h hs₁ hs₂
  have hnum := bohr_mehler_numer_pos h
  have hsub := (hs_xy.sub hs_s).mul_left (1 / 2 : ℝ)
  have hratio : bohrMehlerKernel lam x y / bohrMehlerKernel lam s₁ s₂ =
      (∏' j : ℕ, bohrMehlerDenomFactor (canonicalHeatQ lam ^ 2 * canonicalHeatQ lam ^ j)
        (s₁ / bohrRawRadius lam) (s₂ / bohrRawRadius lam)) /
      (∏' j : ℕ, bohrMehlerDenomFactor (canonicalHeatQ lam ^ 2 * canonicalHeatQ lam ^ j)
        (x / bohrRawRadius lam) (y / bohrRawRadius lam)) := by
    unfold bohrMehlerKernel
    dsimp only
    rw [div_div_div_eq, mul_comm, mul_div_mul_right _ _ hnum.ne']
  have htarget : (1 / 2 : ℝ) *
      (-Real.log (∏' j : ℕ, bohrMehlerDenomFactor
          (canonicalHeatQ lam ^ 2 * canonicalHeatQ lam ^ j)
          (x / bohrRawRadius lam) (y / bohrRawRadius lam)) -
       -Real.log (∏' j : ℕ, bohrMehlerDenomFactor
          (canonicalHeatQ lam ^ 2 * canonicalHeatQ lam ^ j)
          (s₁ / bohrRawRadius lam) (s₂ / bohrRawRadius lam))) =
      (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x y / bohrMehlerKernel lam s₁ s₂) := by
    rw [hratio, Real.log_div hd₂.ne' hd₁.ne']
    ring
  rw [htarget] at hsub
  refine hsub.congr_fun fun k => ?_
  ring

/-- Dimension-uniform bound for the diagonal kernel ratio `sigma(x) / sigma(s)`. -/
theorem bohr_mehler_diagonal_ratio_bound {lam x s : ℝ} (h : 0 < lam)
    (hx : |x / bohrRawRadius lam| ≤ 1) (hs : |s / bohrRawRadius lam| ≤ 1) :
    |bohrMehlerRatio lam x x s s| ≤ Real.exp (bohrMehlerLogPrice lam) := by
  have hser := bohr_mehler_log_ratio_series h hx hx hs hs
  have hpos : 0 < bohrMehlerKernel lam x x / bohrMehlerKernel lam s s :=
    div_pos (bohr_mehler_kernel_pos h hx hx) (bohr_mehler_kernel_pos h hs hs)
  have hsqrt : bohrMehlerRatio lam x x s s =
      Real.exp ((1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam x x / bohrMehlerKernel lam s s)) := by
    unfold bohrMehlerRatio
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  rw [hsqrt, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  rw [← hser.tsum_eq]
  have hcoeff_nonneg (k : ℕ) : 0 ≤ bohrMehlerLogCoeff lam k := by
    have hq₀ : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
    have hq₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    have hqk : canonicalHeatQ lam ^ (k + 1) < 1 := pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero k)
    have hden : 0 < 1 - canonicalHeatQ lam ^ (k + 1) := sub_pos.mpr hqk
    unfold bohrMehlerLogCoeff
    positivity
  refine hser.summable.tsum_le_tsum (fun k => ?_) (bohr_mehler_log_price_summable h)
  have hTx : |(T ℝ ((k : ℤ) + 1)).eval (x / bohrRawRadius lam)| ≤ 1 := abs_eval_T_real_le_one _ hx
  have hsqx : ((T ℝ ((k : ℤ) + 1)).eval (x / bohrRawRadius lam)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ((T ℝ ((k : ℤ) + 1)).eval (x / bohrRawRadius lam))]
  have hsqs : 0 ≤ ((T ℝ ((k : ℤ) + 1)).eval (s / bohrRawRadius lam)) ^ 2 := sq_nonneg _
  have hdiff : (T ℝ ((k : ℤ) + 1)).eval (x / bohrRawRadius lam) *
      (T ℝ ((k : ℤ) + 1)).eval (x / bohrRawRadius lam) -
      (T ℝ ((k : ℤ) + 1)).eval (s / bohrRawRadius lam) *
      (T ℝ ((k : ℤ) + 1)).eval (s / bohrRawRadius lam) ≤ 1 := by
    nlinarith
  exact (mul_le_mul_of_nonneg_left hdiff (hcoeff_nonneg k)).trans_eq (mul_one _)

/-- Exponentiation of a bounded Schur multiplier in the matrix operator norm. -/
theorem bohr_schur_exp_norm {D : ℕ} (L : Fin D → Fin D → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ C : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur L C‖ ≤ B * ‖C‖)
    (C : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrWindingSchur (fun i j => Real.exp (L i j)) C‖ ≤ Real.exp B * ‖C‖ := by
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
  rw [hEq]
  exact (norm_tsum_le_tsum_norm htsum_norm).trans
    ((htsum_norm.tsum_le_tsum hterm_norm hexp_sum.summable).trans_eq hexp_sum.tsum_eq)

/-- Dimension-uniform Schur multiplier bound for the exact q-Mehler ratio
`sqrt(K(z_i, z_j) / K(s_i, s_j))`. -/
theorem bohr_mehler_base_schur_bound {D : ℕ} {lam : ℝ} (h : 0 < lam)
    (z s : Fin D → ℝ) (hz : ∀ i, |z i / bohrRawRadius lam| ≤ 1)
    (hs : ∀ i, |s i / bohrRawRadius lam| ≤ 1) (C : Matrix (Fin D) (Fin D) ℂ) :
    ‖bohrMehlerBaseMatrix lam z s C‖ ≤ Real.exp (2 * bohrMehlerLogPrice lam) * ‖C‖ := by
  let a := bohrRawRadius lam
  let L (i j : Fin D) : ℝ :=
    (1 / 2 : ℝ) * Real.log (bohrMehlerKernel lam (z i) (z j) / bohrMehlerKernel lam (s i) (s j))
  have hcoeff_nonneg (k : ℕ) : 0 ≤ bohrMehlerLogCoeff lam k := by
    have hq₀ : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
    have hq₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    have hqk : canonicalHeatQ lam ^ (k + 1) < 1 := pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero k)
    have hden : 0 < 1 - canonicalHeatQ lam ^ (k + 1) := sub_pos.mpr hqk
    unfold bohrMehlerLogCoeff
    positivity
  have hL_bound (M : Matrix (Fin D) (Fin D) ℂ) :
      ‖bohrWindingSchur L M‖ ≤ (2 * bohrMehlerLogPrice lam) * ‖M‖ := by
    let term (k : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
      Complex.ofReal (bohrMehlerLogCoeff lam k) •
        (bohrChebyshevDiag a z (k + 1) * M * bohrChebyshevDiag a z (k + 1) -
         bohrChebyshevDiag a s (k + 1) * M * bohrChebyshevDiag a s (k + 1))
    have hdiag (w : Fin D → ℝ) (hw : ∀ i, |w i / a| ≤ 1) (m : ℕ) :
        ‖bohrChebyshevDiag a w m‖ ≤ 1 := by
      rw [bohrChebyshevDiag, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_eval_T_real_le_one (m : ℤ) (hw i)
    have hterm_norm (k : ℕ) : ‖term k‖ ≤ 2 * bohrMehlerLogCoeff lam k * ‖M‖ := by
      dsimp [term]
      rw [norm_smul, Real.norm_of_nonneg (hcoeff_nonneg k)]
      have h1 : ‖bohrChebyshevDiag a z (k + 1) * M * bohrChebyshevDiag a z (k + 1)‖ ≤ ‖M‖ :=
        (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (hdiag z hz (k + 1))).trans ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hdiag z hz (k + 1)))))
      have h2 : ‖bohrChebyshevDiag a s (k + 1) * M * bohrChebyshevDiag a s (k + 1)‖ ≤ ‖M‖ :=
        (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
          (hdiag s hs (k + 1))).trans ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hdiag s hs (k + 1)))))
      have hsub : ‖bohrChebyshevDiag a z (k + 1) * M * bohrChebyshevDiag a z (k + 1) -
          bohrChebyshevDiag a s (k + 1) * M * bohrChebyshevDiag a s (k + 1)‖ ≤ 2 * ‖M‖ := by
        linarith [norm_sub_le (bohrChebyshevDiag a z (k + 1) * M * bohrChebyshevDiag a z (k + 1))
          (bohrChebyshevDiag a s (k + 1) * M * bohrChebyshevDiag a s (k + 1))]
      exact (mul_le_mul_of_nonneg_left hsub (hcoeff_nonneg k)).trans_eq (by ring)
    have hmaj : Summable (fun k => 2 * bohrMehlerLogCoeff lam k * ‖M‖) :=
      ((bohr_mehler_log_price_summable h).mul_left 2).mul_right ‖M‖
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
    refine hbound.trans_eq ?_
    simp_rw [tsum_mul_right, tsum_mul_left]
    rfl
  have hprice_nonneg : 0 ≤ 2 * bohrMehlerLogPrice lam :=
    mul_nonneg zero_le_two (tsum_nonneg hcoeff_nonneg)
  have hbase_eq : bohrMehlerBaseMatrix lam z s C =
      bohrWindingSchur (fun i j => Real.exp (L i j)) C := by
    ext i j
    simp only [bohrMehlerBaseMatrix, bohrWindingSchur, bohrMehlerRatio]
    congr 2
    have hpos : 0 < bohrMehlerKernel lam (z i) (z j) / bohrMehlerKernel lam (s i) (s j) :=
      div_pos (bohr_mehler_kernel_pos h (hz i) (hz j)) (bohr_mehler_kernel_pos h (hs i) (hs j))
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm]
  rw [hbase_eq]
  exact bohr_schur_exp_norm L hprice_nonneg hL_bound C

/-- Continuity of the exact kernel ratio on the compact spectral square. -/
theorem bohr_mehler_ratio_continuousOn {lam s₁ s₂ : ℝ} (h : 0 < lam)
    (hs₁ : |s₁ / bohrRawRadius lam| ≤ 1) (hs₂ : |s₂ / bohrRawRadius lam| ≤ 1) :
    ContinuousOn (fun p : ℝ × ℝ => bohrMehlerRatio lam p.1 p.2 s₁ s₂)
      (Icc (-bohrRawRadius lam) (bohrRawRadius lam) ×ˢ
        Icc (-bohrRawRadius lam) (bohrRawRadius lam)) := by
  let a := bohrRawRadius lam
  have ha : 0 < a := div_pos (by norm_num)
    (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))))
  let K := Icc (-a) a ×ˢ Icc (-a) a
  have hmem (p : ℝ × ℝ) (hp : p ∈ K) : |p.1 / a| ≤ 1 ∧ |p.2 / a| ≤ 1 := by
    refine ⟨?_, ?_⟩
    · rw [abs_div, abs_of_pos ha, div_le_one ha]
      exact abs_le.mpr hp.1
    · rw [abs_div, abs_of_pos ha, div_le_one ha]
      exact abs_le.mpr hp.2
  have hcoeff_nonneg (k : ℕ) : 0 ≤ bohrMehlerLogCoeff lam k := by
    have hq₀ : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
    have hq₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    have hqk : canonicalHeatQ lam ^ (k + 1) < 1 := pow_lt_one₀ hq₀ hq₁ (Nat.succ_ne_zero k)
    have hden : 0 < 1 - canonicalHeatQ lam ^ (k + 1) := sub_pos.mpr hqk
    unfold bohrMehlerLogCoeff
    positivity
  let g (k : ℕ) (p : ℝ × ℝ) : ℝ := bohrMehlerLogCoeff lam k *
    ((T ℝ ((k : ℤ) + 1)).eval (p.1 / a) * (T ℝ ((k : ℤ) + 1)).eval (p.2 / a) -
     (T ℝ ((k : ℤ) + 1)).eval (s₁ / a) * (T ℝ ((k : ℤ) + 1)).eval (s₂ / a))
  have hg_cont (k : ℕ) : ContinuousOn (g k) K := by
    dsimp [g]
    exact (continuous_const.mul
      ((((Polynomial.continuous _).comp (continuous_fst.div_const a)).mul
        ((Polynomial.continuous _).comp (continuous_snd.div_const a))).sub
        continuous_const)).continuousOn
  have hg_bound (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ K) :
      ‖g k p‖ ≤ 2 * bohrMehlerLogCoeff lam k := by
    obtain ⟨hp1, hp2⟩ := hmem p hp
    change |g k p| ≤ 2 * bohrMehlerLogCoeff lam k
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (hcoeff_nonneg k)]
    have h1 : |(T ℝ ((k : ℤ) + 1)).eval (p.1 / a)| ≤ 1 := abs_eval_T_real_le_one _ hp1
    have h2 : |(T ℝ ((k : ℤ) + 1)).eval (p.2 / a)| ≤ 1 := abs_eval_T_real_le_one _ hp2
    have h3 : |(T ℝ ((k : ℤ) + 1)).eval (s₁ / a)| ≤ 1 := abs_eval_T_real_le_one _ hs₁
    have h4 : |(T ℝ ((k : ℤ) + 1)).eval (s₂ / a)| ≤ 1 := abs_eval_T_real_le_one _ hs₂
    have hsub : |(T ℝ ((k : ℤ) + 1)).eval (p.1 / a) * (T ℝ ((k : ℤ) + 1)).eval (p.2 / a) -
        (T ℝ ((k : ℤ) + 1)).eval (s₁ / a) * (T ℝ ((k : ℤ) + 1)).eval (s₂ / a)| ≤ 2 := by
      calc
        _ ≤ |(T ℝ ((k : ℤ) + 1)).eval (p.1 / a) * (T ℝ ((k : ℤ) + 1)).eval (p.2 / a)| +
            |(T ℝ ((k : ℤ) + 1)).eval (s₁ / a) * (T ℝ ((k : ℤ) + 1)).eval (s₂ / a)| := abs_sub _ _
        _ = |(T ℝ ((k : ℤ) + 1)).eval (p.1 / a)| * |(T ℝ ((k : ℤ) + 1)).eval (p.2 / a)| +
            |(T ℝ ((k : ℤ) + 1)).eval (s₁ / a)| * |(T ℝ ((k : ℤ) + 1)).eval (s₂ / a)| := by
          rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := add_le_add
          (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
          (mul_le_mul h3 h4 (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    exact (mul_le_mul_of_nonneg_left hsub (hcoeff_nonneg k)).trans_eq (by ring)
  have htsum_cont : ContinuousOn (fun p => ∑' k, g k p) K :=
    continuousOn_tsum hg_cont ((bohr_mehler_log_price_summable h).mul_left 2) hg_bound
  have hexp_cont : ContinuousOn (fun p => Real.exp (∑' k, g k p)) K :=
    Real.continuous_exp.comp_continuousOn htsum_cont
  refine hexp_cont.congr fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := hmem p hp
  have hpos : 0 < bohrMehlerKernel lam p.1 p.2 / bohrMehlerKernel lam s₁ s₂ :=
    div_pos (bohr_mehler_kernel_pos h hp1 hp2) (bohr_mehler_kernel_pos h hs₁ hs₂)
  rw [bohrMehlerRatio, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, mul_comm,
    ← (bohr_mehler_log_ratio_series h hp1 hp2 hs₁ hs₂).tsum_eq]

#print axioms bohr_mehler_kernel_pos
#print axioms bohr_mehler_log_ratio_series
#print axioms bohr_mehler_log_price_summable
#print axioms bohr_mehler_diagonal_ratio_bound
#print axioms bohr_schur_exp_norm
#print axioms bohr_mehler_base_schur_bound
#print axioms bohr_mehler_ratio_continuousOn

end SixBirdsBH.Replica.Gravitational
