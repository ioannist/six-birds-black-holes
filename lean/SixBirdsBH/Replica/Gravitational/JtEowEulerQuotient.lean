import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! JT/EOW first Euler `O(κ^{-2})` correction and uniform `O(κ^{-4})` remainder for
`prop:replica` (v) (`paper/manuscript/appendices/app_o.tex:662-666`, `app_d.tex:430-439`).

Mechanizes the analytic, probabilistic, and algebraic core of `prop:replica` (v) on an arbitrary
finite packet index type `ι` (instantiating the manuscript's eight compact packets at `ι = Fin 8`):
1. Sharp 3rd-order Taylor remainder bound `|h 1 - P_3(h)| ≤ M_4 / 24` on `[0, 1]` via FTC.
2. Exact 2nd- and 3rd-order cumulant-to-moment decompositions on any probability space `(Ω, μ)`,
   establishing `E[Δ_i Δ_j] = Cov(Δ_i, Δ_j) + μ_i μ_j` and
   `E[Δ_i Δ_j Δ_k] = κ_3(Δ_i, Δ_j, Δ_k) + μ_i Cov(Δ_j, Δ_k) + μ_j Cov(Δ_i, Δ_k) + μ_k Cov(Δ_i, Δ_j) + μ_i μ_j μ_k`,
   and deriving uniform `O(κ^{-4})` control of raw 2nd and 3rd moments from mean shift
   `μ = κ^{-2} m + O(κ^{-4})`, JT covariance `Cov = κ^{-2} Σ + O(κ^{-4})`, and third cumulant
   `κ_3 = O(κ^{-4})` (standardized skewness `O(κ^{-1})` at fluctuation scale `σ = O(κ^{-1})`).
3. Eighth-moment tail engine: from `E[ρ^8] ≤ C_8 κ^{-8}`, proves Markov tail
   `μ({ρ > δ}) ≤ (C_8 / δ^8) κ^{-8}`, Cauchy–Schwarz 4th-moment bound `E[ρ^4] ≤ √C_8 κ^{-4}`,
   and `L^2`-tail bound `∫_{ρ > δ} |err| ≤ (M_2 √C_8 / δ^4) κ^{-4}`.
4. Full observable expectation expansion `|E[ψ] - ψ_0 - κ^{-2} Lψ| ≤ B κ^{-4}` where the first
   Euler operator `Lψ = ∑_i m_i g_i + (1/2) ∑_{i,j} Sigma_{ij} H_{ij}` retains both the mean-shift
   and JT-covariance contributions with an explicit `κ`-independent constant `B`.
5. Direct target-ball denominator floor `E[D] ≥ d_0 / 2` from `D ≥ 0` pointwise and `D ≥ (3/4) d_0` on
   `{ρ ≤ δ}` once `(C_8 / δ^8) κ^{-8} ≤ 1/3`, plus the asymptotic expansion floor.
6. Exact quotient subtraction identity, explicit mean-shift plus covariance split of the first
   Euler coefficient `(L_N D_0 - N_0 L_D) / D_0^2`, uniform `O(κ^{-4})` remainder `≤ C_quot κ^{-4}`,
   directional `C^4` Taylor-to-ball bridge (`jt_directional_taylor3_ball_bound`), and the uniform
   large-`κ` family theorem (`∃ κ_2 ≥ κ_0, ∀ κ ≥ κ_2, ...`) on one shared source family.

Scope boundary: constructing the specific continuum JT/EOW gravitational path-integral measure with
walls, deriving its explicit eighth-moment constant `C_8`, mean shift `m`, JT covariance `Σ`, and
`O(κ^{-4})` third cumulant from the JT matrix/Schwarzian integral, and evaluating the fixed
Gaussian-density derivatives of the eight compact receiving packets at `r = 1` remain in the
written analysis of `app_d.tex:430-439` and enter here as explicit hypotheses. -/

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace SixBirdsBH.Replica.Gravitational.JtEowEulerQuotient

/-! ### 1. Sharp 3rd-order Taylor remainder `≤ M_4 / 24` on `[0, 1]` -/

/-- Exact 3rd-order Taylor remainder with sharp `1/24` constant on `[0, 1]` (`app_d.tex:434`):
if `h` has 4 derivatives `h1, h2, h3, h4` on `[0, 1]` with `h4` continuous on `[0, 1]` and
`|h4 s| ≤ M_4` for all `s ∈ [0, 1]`, then
`|h 1 - (h 0 + h1 0 + (1/2) h2 0 + (1/6) h3 0)| ≤ M_4 / 24`. -/
theorem jt_taylor3_remainder_bound
    (h h1 h2 h3 h4 : ℝ → ℝ) (M_4 : ℝ) (_hM : 0 ≤ M_4)
    (hd1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h1 s) s)
    (hd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h1 (h2 s) s)
    (hd3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h2 (h3 s) s)
    (hd4 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h3 (h4 s) s)
    (hcont4 : ContinuousOn h4 (Set.Icc (0 : ℝ) 1))
    (hbound4 : ∀ s ∈ Set.Icc (0 : ℝ) 1, |h4 s| ≤ M_4) :
    |h 1 - (h 0 + h1 0 + (1 / 2 : ℝ) * h2 0 + (1 / 6 : ℝ) * h3 0)| ≤ M_4 / 24 := by
  let F : ℝ → ℝ := fun s =>
    h s + (1 - s) * h1 s + ((1 - s) ^ 2 / 2) * h2 s + ((1 - s) ^ 3 / 6) * h3 s
  let g : ℝ → ℝ := fun s => ((1 - s) ^ 3 / 6) * h4 s
  have hFderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1ms : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
    have hterm1 : HasDerivAt (fun x : ℝ => (1 - x) * h1 x)
        ((-1) * h1 s + (1 - s) * h2 s) s := h1ms.mul (hd2 s hs)
    have hpow2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2 / 2) (-(1 - s)) s := by
      have hp := (h1ms.pow 2).div_const 2
      convert hp using 1; ring
    have hterm2 : HasDerivAt (fun x : ℝ => ((1 - x) ^ 2 / 2) * h2 x)
        ((-(1 - s)) * h2 s + ((1 - s) ^ 2 / 2) * h3 s) s := hpow2.mul (hd3 s hs)
    have hpow3 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3 / 6) (-((1 - s) ^ 2 / 2)) s := by
      have hp := (h1ms.pow 3).div_const 6
      convert hp using 1; ring
    have hterm3 : HasDerivAt (fun x : ℝ => ((1 - x) ^ 3 / 6) * h3 x)
        ((-((1 - s) ^ 2 / 2)) * h3 s + ((1 - s) ^ 3 / 6) * h4 s) s := hpow3.mul (hd4 s hs)
    have hall := (((hd1 s hs).add hterm1).add hterm2).add hterm3
    convert hall using 1
    dsimp only [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hp : ContinuousOn (fun s : ℝ => (1 - s) ^ 3 / 6) (Set.Icc (0 : ℝ) 1) :=
      (((continuous_const.sub continuous_id).pow 3).div_const 6).continuousOn
    exact hp.mul hcont4
  have hg_int : IntervalIntegrable g volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : (∫ s in (0 : ℝ)..1, g s) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hg_int
  have hF1 : F 1 = h 1 := by simp [F]
  have hF0 : F 0 = h 0 + h1 0 + (1 / 2 : ℝ) * h2 0 + (1 / 6 : ℝ) * h3 0 := by
    simp [F]
  rw [← hF1, ← hF0, ← hftc]
  have hle_dom : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖g s‖ ≤ ((1 - s) ^ 3 / 6) * M_4 := by
    intro s hs
    have h1ms_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hcoeff_nn : 0 ≤ (1 - s) ^ 3 / 6 := div_nonneg (pow_nonneg h1ms_nn 3) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff_nn]
    exact mul_le_mul_of_nonneg_left (hbound4 s hs) hcoeff_nn
  have hdom_int : IntervalIntegrable (fun s : ℝ => ((1 - s) ^ 3 / 6) * M_4) volume 0 1 :=
    ((((continuous_const.sub continuous_id).pow 3).div_const 6).mul continuous_const).intervalIntegrable 0 1
  have hnorm_le : |∫ s in (0 : ℝ)..1, g s| ≤ ∫ s in (0 : ℝ)..1, ((1 - s) ^ 3 / 6) * M_4 := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun s hs => hle_dom s ⟨hs.1.le, hs.2⟩) hdom_int
  have heval : (∫ s in (0 : ℝ)..1, ((1 - s) ^ 3 / 6) * M_4) = M_4 / 24 := by
    let P : ℝ → ℝ := fun s => -((1 - s) ^ 4 / 24) * M_4
    have hPderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P (((1 - s) ^ 3 / 6) * M_4) s := by
      intro s _
      have h1ms : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
      have hp := (((h1ms.pow 4).div_const 24).neg).mul_const M_4
      convert hp using 1; ring
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hPderiv hdom_int
    rw [hftc2]
    simp only [P]
    ring
  exact hnorm_le.trans_eq heval

/-! ### 2. Exact 2nd- and 3rd-order cumulant-to-moment decompositions -/

/-- Exact raw second-moment decomposition on any probability space (`app_d.tex:436`):
`E[X Y] = Cov(X, Y) + E[X] E[Y]`. -/
theorem jt_second_moment_from_cov_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    let mX := ∫ ω, X ω ∂μ
    let mY := ∫ ω, Y ω ∂μ
    (∫ ω, X ω * Y ω ∂μ) = (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ) + mX * mY := by
  dsimp only
  set mX := ∫ ω, X ω ∂μ
  set mY := ∫ ω, Y ω ∂μ
  have h1 : (fun ω => (X ω - mX) * (Y ω - mY)) =
      fun ω => (X ω * Y ω - mY * X ω) - (mX * Y ω - mX * mY) := by
    ext ω; ring
  have hI1 : Integrable (fun ω => mY * X ω) μ := hX.const_mul mY
  have hI2 : Integrable (fun ω => mX * Y ω) μ := hY.const_mul mX
  have hIc : Integrable (fun _ : Ω => mX * mY) μ := integrable_const (mX * mY)
  have hsub1 : Integrable (fun ω => X ω * Y ω - mY * X ω) μ := hXY.sub hI1
  have hsub2 : Integrable (fun ω => mX * Y ω - mX * mY) μ := hI2.sub hIc
  rw [h1, integral_sub hsub1 hsub2, integral_sub hXY hI1, integral_sub hI2 hIc,
    integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  change (∫ ω, X ω * Y ω ∂μ) =
    ((∫ ω, X ω * Y ω ∂μ) - mY * mX) - (mX * mY - mX * mY) + mX * mY
  ring

/-- Exact raw third-moment decomposition from centered third cumulant, covariances, and means
(`app_d.tex:436-437`):
`E[X Y Z] = κ_3(X, Y, Z) + μ_X Cov(Y, Z) + μ_Y Cov(X, Z) + μ_Z Cov(X, Y) + μ_X μ_Y μ_Z`. -/
theorem jt_third_moment_from_cumulant
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y Z : Ω → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ)
    (hXZ : Integrable (fun ω => X ω * Z ω) μ)
    (hYZ : Integrable (fun ω => Y ω * Z ω) μ)
    (hXYZ : Integrable (fun ω => X ω * Y ω * Z ω) μ) :
    let mX := ∫ ω, X ω ∂μ
    let mY := ∫ ω, Y ω ∂μ
    let mZ := ∫ ω, Z ω ∂μ
    let cXY := ∫ ω, (X ω - mX) * (Y ω - mY) ∂μ
    let cXZ := ∫ ω, (X ω - mX) * (Z ω - mZ) ∂μ
    let cYZ := ∫ ω, (Y ω - mY) * (Z ω - mZ) ∂μ
    (∫ ω, X ω * Y ω * Z ω ∂μ) =
      (∫ ω, (X ω - mX) * (Y ω - mY) * (Z ω - mZ) ∂μ) +
        mX * cYZ + mY * cXZ + mZ * cXY + mX * mY * mZ := by
  dsimp only
  set mX := ∫ ω, X ω ∂μ
  set mY := ∫ ω, Y ω ∂μ
  set mZ := ∫ ω, Z ω ∂μ
  have hcovXY : (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ) = (∫ ω, X ω * Y ω ∂μ) - mX * mY := by
    have h := jt_second_moment_from_cov_mean μ X Y hX hY hXY; linarith
  have hcovXZ : (∫ ω, (X ω - mX) * (Z ω - mZ) ∂μ) = (∫ ω, X ω * Z ω ∂μ) - mX * mZ := by
    have h := jt_second_moment_from_cov_mean μ X Z hX hZ hXZ; linarith
  have hcovYZ : (∫ ω, (Y ω - mY) * (Z ω - mZ) ∂μ) = (∫ ω, Y ω * Z ω ∂μ) - mY * mZ := by
    have h := jt_second_moment_from_cov_mean μ Y Z hY hZ hYZ; linarith
  have hexpand : (fun ω => (X ω - mX) * (Y ω - mY) * (Z ω - mZ)) =
      fun ω => (((X ω * Y ω * Z ω - mZ * (X ω * Y ω)) - (mY * (X ω * Z ω) + mX * (Y ω * Z ω))) +
        ((mY * mZ) * X ω + (mX * mZ) * Y ω)) + ((mX * mY) * Z ω - mX * mY * mZ) := by
    ext ω; ring
  have h1 : Integrable (fun ω => X ω * Y ω * Z ω - mZ * (X ω * Y ω)) μ :=
    hXYZ.sub (hXY.const_mul mZ)
  have h2 : Integrable (fun ω => mY * (X ω * Z ω) + mX * (Y ω * Z ω)) μ :=
    (hXZ.const_mul mY).add (hYZ.const_mul mX)
  have h3 : Integrable (fun ω => (mY * mZ) * X ω + (mX * mZ) * Y ω) μ :=
    (hX.const_mul (mY * mZ)).add (hY.const_mul (mX * mZ))
  have h4 : Integrable (fun ω => (mX * mY) * Z ω - mX * mY * mZ) μ :=
    (hZ.const_mul (mX * mY)).sub (integrable_const (mX * mY * mZ))
  have h12 : Integrable (fun ω => (X ω * Y ω * Z ω - mZ * (X ω * Y ω)) -
      (mY * (X ω * Z ω) + mX * (Y ω * Z ω))) μ := h1.sub h2
  have h123 : Integrable (fun ω => ((X ω * Y ω * Z ω - mZ * (X ω * Y ω)) -
      (mY * (X ω * Z ω) + mX * (Y ω * Z ω))) + ((mY * mZ) * X ω + (mX * mZ) * Y ω)) μ := h12.add h3
  rw [hexpand, integral_add h123 h4, integral_add h12 h3,
    integral_sub h1 h2, integral_sub hXYZ (hXY.const_mul mZ),
    integral_add (hXZ.const_mul mY) (hYZ.const_mul mX),
    integral_add (hX.const_mul (mY * mZ)) (hY.const_mul (mX * mZ)),
    integral_sub (hZ.const_mul (mX * mY)) (integrable_const (mX * mY * mZ)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [hcovXY, hcovXZ, hcovYZ]
  change (∫ ω, X ω * Y ω * Z ω ∂μ) =
    ((((∫ ω, X ω * Y ω * Z ω ∂μ) - mZ * (∫ ω, X ω * Y ω ∂μ)) -
        (mY * (∫ ω, X ω * Z ω ∂μ) + mX * (∫ ω, Y ω * Z ω ∂μ))) +
      ((mY * mZ) * mX + (mX * mZ) * mY)) +
    ((mX * mY) * mZ - mX * mY * mZ) +
    mX * ((∫ ω, Y ω * Z ω ∂μ) - mY * mZ) +
    mY * ((∫ ω, X ω * Z ω ∂μ) - mX * mZ) +
    mZ * ((∫ ω, X ω * Y ω ∂μ) - mX * mY) + mX * mY * mZ
  ring

/-- Uniform `O(κ^{-4})` control of raw 2nd and 3rd moments from mean shift `κ^{-2} m + O(κ^{-4})`,
JT covariance `κ^{-2} Σ + O(κ^{-4})`, and third cumulant `O(κ^{-4})` (`app_d.tex:436-437`). -/
theorem jt_moment_scaling_from_cumulants
    (κ κ_0 : ℝ) (hκ0 : 0 < κ_0) (hκ : κ_0 ≤ κ)
    (μ_i μ_j μ_k m_i m_j m_k : ℝ)
    (cov_ij cov_ik cov_jk Sigma_ij Sigma_ik Sigma_jk k3_ijk : ℝ)
    (c_1 c_2 c_3 : ℝ) (hc1 : 0 ≤ c_1) (hc2 : 0 ≤ c_2) (_hc3 : 0 ≤ c_3)
    (hμi : |μ_i - κ ^ (-2 : ℤ) * m_i| ≤ c_1 * κ ^ (-4 : ℤ))
    (hμj : |μ_j - κ ^ (-2 : ℤ) * m_j| ≤ c_1 * κ ^ (-4 : ℤ))
    (hμk : |μ_k - κ ^ (-2 : ℤ) * m_k| ≤ c_1 * κ ^ (-4 : ℤ))
    (hcov_ij : |cov_ij - κ ^ (-2 : ℤ) * Sigma_ij| ≤ c_2 * κ ^ (-4 : ℤ))
    (hcov_ik : |cov_ik - κ ^ (-2 : ℤ) * Sigma_ik| ≤ c_2 * κ ^ (-4 : ℤ))
    (hcov_jk : |cov_jk - κ ^ (-2 : ℤ) * Sigma_jk| ≤ c_2 * κ ^ (-4 : ℤ))
    (hk3 : |k3_ijk| ≤ c_3 * κ ^ (-4 : ℤ)) :
    let raw2 := cov_ij + μ_i * μ_j
    let raw3 := k3_ijk + μ_i * cov_jk + μ_j * cov_ik + μ_k * cov_ij + μ_i * μ_j * μ_k
    let M_i := |m_i| + c_1 * κ_0 ^ (-2 : ℤ)
    let M_j := |m_j| + c_1 * κ_0 ^ (-2 : ℤ)
    let M_k := |m_k| + c_1 * κ_0 ^ (-2 : ℤ)
    let S_ij := |Sigma_ij| + c_2 * κ_0 ^ (-2 : ℤ)
    let S_ik := |Sigma_ik| + c_2 * κ_0 ^ (-2 : ℤ)
    let S_jk := |Sigma_jk| + c_2 * κ_0 ^ (-2 : ℤ)
    |raw2 - κ ^ (-2 : ℤ) * Sigma_ij| ≤ (c_2 + M_i * M_j) * κ ^ (-4 : ℤ) ∧
    |raw3| ≤ (c_3 + M_i * S_jk + M_j * S_ik + M_k * S_ij + M_i * M_j * M_k * κ_0 ^ (-2 : ℤ)) *
      κ ^ (-4 : ℤ) := by
  dsimp only
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ0 hκ
  have hκ2_pos : 0 < κ ^ (-2 : ℤ) := zpow_pos hκ_pos (-2)
  have hκ02_pos : 0 < κ_0 ^ (-2 : ℤ) := zpow_pos hκ0 (-2)
  have hκ2_le : κ ^ (-2 : ℤ) ≤ κ_0 ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    exact inv_anti₀ (sq_pos_of_pos hκ0) (sq_le_sq' (by linarith) hκ)
  have hκ4_eq : κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) = κ ^ (-4 : ℤ) := by
    rw [← zpow_add₀ hκ_pos.ne']; norm_num
  have hκ6_le : κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) ≤ κ_0 ^ (-2 : ℤ) * κ ^ (-4 : ℤ) := by
    rw [hκ4_eq, mul_comm (κ ^ (-4 : ℤ))]
    exact mul_le_mul_of_nonneg_right hκ2_le (zpow_nonneg hκ_pos.le (-4))
  have hbound_lin (x a c : ℝ) (hc : 0 ≤ c) (hx : |x - κ ^ (-2 : ℤ) * a| ≤ c * κ ^ (-4 : ℤ)) :
      |x| ≤ (|a| + c * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ) := by
    have htri : |x| ≤ |κ ^ (-2 : ℤ) * a| + |x - κ ^ (-2 : ℤ) * a| := by
      simpa using abs_add_le (κ ^ (-2 : ℤ) * a) (x - κ ^ (-2 : ℤ) * a)
    have h1 : |κ ^ (-2 : ℤ) * a| = |a| * κ ^ (-2 : ℤ) := by
      rw [abs_mul, abs_of_pos hκ2_pos, mul_comm]
    have h2 : c * κ ^ (-4 : ℤ) ≤ (c * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ) := by
      rw [← hκ4_eq, mul_assoc, mul_comm (κ ^ (-2 : ℤ))]
      have h := mul_le_mul_of_nonneg_left hκ2_le hc
      have h' := mul_le_mul_of_nonneg_right h hκ2_pos.le
      linarith
    linarith
  have hbi := hbound_lin μ_i m_i c_1 hc1 hμi
  have hbj := hbound_lin μ_j m_j c_1 hc1 hμj
  have hbk := hbound_lin μ_k m_k c_1 hc1 hμk
  have hsij := hbound_lin cov_ij Sigma_ij c_2 hc2 hcov_ij
  have hsik := hbound_lin cov_ik Sigma_ik c_2 hc2 hcov_ik
  have hsjk := hbound_lin cov_jk Sigma_jk c_2 hc2 hcov_jk
  set M_i := |m_i| + c_1 * κ_0 ^ (-2 : ℤ)
  set M_j := |m_j| + c_1 * κ_0 ^ (-2 : ℤ)
  set M_k := |m_k| + c_1 * κ_0 ^ (-2 : ℤ)
  set S_ij := |Sigma_ij| + c_2 * κ_0 ^ (-2 : ℤ)
  set S_ik := |Sigma_ik| + c_2 * κ_0 ^ (-2 : ℤ)
  set S_jk := |Sigma_jk| + c_2 * κ_0 ^ (-2 : ℤ)
  have hMi : 0 ≤ M_i := add_nonneg (abs_nonneg _) (mul_nonneg hc1 hκ02_pos.le)
  have hMj : 0 ≤ M_j := add_nonneg (abs_nonneg _) (mul_nonneg hc1 hκ02_pos.le)
  have hMk : 0 ≤ M_k := add_nonneg (abs_nonneg _) (mul_nonneg hc1 hκ02_pos.le)
  have hprod_bound (u v U V : ℝ) (hU : 0 ≤ U) (hu : |u| ≤ U * κ ^ (-2 : ℤ))
      (hv : |v| ≤ V * κ ^ (-2 : ℤ)) : |u * v| ≤ (U * V) * κ ^ (-4 : ℤ) := by
    rw [abs_mul]
    calc
      |u| * |v| ≤ (U * κ ^ (-2 : ℤ)) * (V * κ ^ (-2 : ℤ)) :=
        mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hU hκ2_pos.le)
      _ = (U * V) * (κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ)) := by ring
      _ = (U * V) * κ ^ (-4 : ℤ) := by rw [hκ4_eq]
  have hμij := hprod_bound μ_i μ_j M_i M_j hMi hbi hbj
  have h1_res : |cov_ij + μ_i * μ_j - κ ^ (-2 : ℤ) * Sigma_ij| ≤ (c_2 + M_i * M_j) * κ ^ (-4 : ℤ) := by
    have heq : cov_ij + μ_i * μ_j - κ ^ (-2 : ℤ) * Sigma_ij =
        (cov_ij - κ ^ (-2 : ℤ) * Sigma_ij) + μ_i * μ_j := by ring
    rw [heq]
    calc
      |(cov_ij - κ ^ (-2 : ℤ) * Sigma_ij) + μ_i * μ_j|
        ≤ |cov_ij - κ ^ (-2 : ℤ) * Sigma_ij| + |μ_i * μ_j| := abs_add_le _ _
      _ ≤ c_2 * κ ^ (-4 : ℤ) + (M_i * M_j) * κ ^ (-4 : ℤ) := add_le_add hcov_ij hμij
      _ = (c_2 + M_i * M_j) * κ ^ (-4 : ℤ) := by ring
  have hμc1 := hprod_bound μ_i cov_jk M_i S_jk hMi hbi hsjk
  have hμc2 := hprod_bound μ_j cov_ik M_j S_ik hMj hbj hsik
  have hμc3 := hprod_bound μ_k cov_ij M_k S_ij hMk hbk hsij
  have hμijk : |μ_i * μ_j * μ_k| ≤ (M_i * M_j * M_k * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) := by
    rw [abs_mul, abs_mul]
    have h12 : |μ_i| * |μ_j| ≤ (M_i * M_j) * (κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ)) := by
      have h := mul_le_mul hbi hbj (abs_nonneg _) (mul_nonneg hMi hκ2_pos.le)
      linarith
    have h123 : |μ_i| * |μ_j| * |μ_k| ≤
        (M_i * M_j * M_k) * (κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ)) := by
      have h := mul_le_mul h12 hbk (abs_nonneg _) (mul_nonneg (mul_nonneg hMi hMj) (mul_nonneg hκ2_pos.le hκ2_pos.le))
      linarith
    calc
      |μ_i| * |μ_j| * |μ_k|
        ≤ (M_i * M_j * M_k) * (κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ)) := h123
      _ ≤ (M_i * M_j * M_k) * (κ_0 ^ (-2 : ℤ) * κ ^ (-4 : ℤ)) :=
          mul_le_mul_of_nonneg_left hκ6_le (mul_nonneg (mul_nonneg hMi hMj) hMk)
      _ = (M_i * M_j * M_k * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) := by ring
  have h2_res :
      |k3_ijk + μ_i * cov_jk + μ_j * cov_ik + μ_k * cov_ij + μ_i * μ_j * μ_k| ≤
        (c_3 + M_i * S_jk + M_j * S_ik + M_k * S_ij + M_i * M_j * M_k * κ_0 ^ (-2 : ℤ)) *
          κ ^ (-4 : ℤ) := by
    have htri1 := abs_add_le (k3_ijk + μ_i * cov_jk + μ_j * cov_ik + μ_k * cov_ij) (μ_i * μ_j * μ_k)
    have htri2 := abs_add_le (k3_ijk + μ_i * cov_jk + μ_j * cov_ik) (μ_k * cov_ij)
    have htri3 := abs_add_le (k3_ijk + μ_i * cov_jk) (μ_j * cov_ik)
    have htri4 := abs_add_le k3_ijk (μ_i * cov_jk)
    linarith
  exact ⟨h1_res, h2_res⟩

/-! ### 3. Eighth-moment tail engine (Markov tail, 4th-moment Cauchy–Schwarz, `L²` tail) -/

/-- Elementary Cauchy–Schwarz integral bound via AM-GM on any finite/probability measure:
for nonnegative integrable `f` with integrable `f^2` on a probability space,
`(∫ f)^2 ≤ ∫ f^2` and `∫ f ≤ √(∫ f^2)`. -/
private theorem prob_integral_le_sqrt_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (_hf_nn : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f μ) (hf2 : Integrable (fun ω => f ω ^ 2) μ) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  set S := ∫ ω, f ω ^ 2 ∂μ
  have hS_nn : 0 ≤ S := integral_nonneg fun ω => sq_nonneg (f ω)
  by_cases hS0 : S = 0
  · rw [hS0, Real.sqrt_zero]
    have hle_eps : ∀ ε : ℝ, 0 < ε → ∫ ω, f ω ∂μ ≤ ε / 2 := by
      intro ε hε
      have hpw : ∀ ω, f ω ≤ f ω ^ 2 / (2 * ε) + ε / 2 := by
        intro ω
        have hsq : 0 ≤ (f ω - ε) ^ 2 := sq_nonneg _
        have hden : 0 < 2 * ε := by linarith
        have h1 : 2 * ε * f ω ≤ f ω ^ 2 + ε ^ 2 := by nlinarith
        have h2 : f ω ^ 2 / (2 * ε) + ε / 2 = (f ω ^ 2 + ε ^ 2) / (2 * ε) := by field_simp
        rw [h2, le_div_iff₀ hden]; linarith
      have h1_int : Integrable (fun ω => f ω ^ 2 / (2 * ε)) μ := hf2.div_const (2 * ε)
      have hrhs_int : Integrable (fun ω => f ω ^ 2 / (2 * ε) + ε / 2) μ :=
        h1_int.add (integrable_const (ε / 2))
      have hint := integral_mono hf hrhs_int hpw
      rw [integral_add h1_int (integrable_const (ε / 2)),
        integral_div, integral_const] at hint
      simp only [probReal_univ, smul_eq_mul, one_mul] at hint
      change ∫ ω, f ω ∂μ ≤ S / (2 * ε) + ε / 2 at hint
      rw [hS0, zero_div, zero_add] at hint
      exact hint
    by_contra hgt
    push_neg at hgt
    have h := hle_eps (∫ ω, f ω ∂μ) hgt
    linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    set t := Real.sqrt S
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hS_pos
    have hpw : ∀ ω, f ω ≤ f ω ^ 2 / (2 * t) + t / 2 := by
      intro ω
      have hden : 0 < 2 * t := by linarith
      have h1 : 2 * t * f ω ≤ f ω ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (f ω - t)]
      have h2 : f ω ^ 2 / (2 * t) + t / 2 = (f ω ^ 2 + t ^ 2) / (2 * t) := by field_simp
      rw [h2, le_div_iff₀ hden]; linarith
    have h1_int : Integrable (fun ω => f ω ^ 2 / (2 * t)) μ := hf2.div_const (2 * t)
    have hrhs_int : Integrable (fun ω => f ω ^ 2 / (2 * t) + t / 2) μ :=
      h1_int.add (integrable_const (t / 2))
    have hint := integral_mono hf hrhs_int hpw
    rw [integral_add h1_int (integrable_const (t / 2)),
      integral_div, integral_const] at hint
    simp only [probReal_univ, smul_eq_mul, one_mul] at hint
    have ht2 : S / (2 * t) + t / 2 = t := by
      have hsq : t ^ 2 = S := Real.sq_sqrt hS_nn
      field_simp [ht_pos.ne']
      nlinarith
    change ∫ ω, f ω ∂μ ≤ S / (2 * t) + t / 2 at hint
    linarith

/-- Eighth-moment Markov tail and Cauchy–Schwarz fourth-moment bound (`app_d.tex:434`):
for nonnegative `ρ : Ω → ℝ` with `∫ ρ^8 ≤ C_8 κ^{-8}` (`κ > 0`, `δ > 0`, `C_8 ≥ 0`):
1. `∫_{ρ > δ} 1 ≤ (C_8 / δ^8) κ^{-8}` (equivalently `μ.real {ρ > δ} ≤ (C_8 / δ^8) κ^{-8}`);
2. `∫ ρ^4 ≤ √C_8 κ^{-4}`. -/
theorem jt_eighth_moment_markov_and_fourth
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Ω → ℝ) (hρ_nn : ∀ ω, 0 ≤ ρ ω)
    (hρ_meas : Measurable ρ)
    (hρ8_int : Integrable (fun ω => ρ ω ^ 8) μ)
    (hρ4_int : Integrable (fun ω => ρ ω ^ 4) μ)
    (C_8 κ δ : ℝ) (hC8 : 0 ≤ C_8) (hκ : 0 < κ) (hδ : 0 < δ)
    (h8 : ∫ ω, ρ ω ^ 8 ∂μ ≤ C_8 * κ ^ (-8 : ℤ)) :
    let E : Set Ω := {ω | δ < ρ ω}
    (μ.real E ≤ (C_8 / δ ^ 8) * κ ^ (-8 : ℤ)) ∧
    (∫ ω, ρ ω ^ 4 ∂μ ≤ Real.sqrt C_8 * κ ^ (-4 : ℤ)) := by
  dsimp only
  set E : Set Ω := {ω | δ < ρ ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hρ_meas
  have hmarkov : μ.real E ≤ (C_8 / δ ^ 8) * κ ^ (-8 : ℤ) := by
    have hpw : ∀ ω, E.indicator (fun _ => (1 : ℝ)) ω ≤ ρ ω ^ 8 / δ ^ 8 := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        have hlt : δ < ρ ω := hω
        have hpow : δ ^ 8 ≤ ρ ω ^ 8 := pow_le_pow_left₀ hδ.le hlt.le 8
        exact (one_le_div (pow_pos hδ 8)).mpr hpow
      · rw [Set.indicator_of_notMem hω]
        exact div_nonneg (pow_nonneg (hρ_nn ω) 8) (pow_nonneg hδ.le 8)
    have hind_int : Integrable (E.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hE_meas
    have hint := integral_mono hind_int (hρ8_int.div_const (δ ^ 8)) hpw
    rw [integral_indicator_one hE_meas, integral_div] at hint
    calc
      μ.real E ≤ (∫ ω, ρ ω ^ 8 ∂μ) / δ ^ 8 := hint
      _ ≤ (C_8 * κ ^ (-8 : ℤ)) / δ ^ 8 := div_le_div_of_nonneg_right h8 (pow_nonneg hδ.le 8)
      _ = (C_8 / δ ^ 8) * κ ^ (-8 : ℤ) := by ring
  have hfourth : ∫ ω, ρ ω ^ 4 ∂μ ≤ Real.sqrt C_8 * κ ^ (-4 : ℤ) := by
    have hsq_eq : (fun ω => (ρ ω ^ 4) ^ 2) = fun ω => ρ ω ^ 8 := by
      ext ω; ring
    have hcs := prob_integral_le_sqrt_sq μ (fun ω => ρ ω ^ 4)
      (fun ω => pow_nonneg (hρ_nn ω) 4) hρ4_int (by rwa [hsq_eq])
    rw [hsq_eq] at hcs
    have hsqrt_le : Real.sqrt (∫ ω, ρ ω ^ 8 ∂μ) ≤ Real.sqrt (C_8 * κ ^ (-8 : ℤ)) :=
      Real.sqrt_le_sqrt h8
    have hsqrt_eq : Real.sqrt (C_8 * κ ^ (-8 : ℤ)) = Real.sqrt C_8 * κ ^ (-4 : ℤ) := by
      have hk8 : κ ^ (-8 : ℤ) = (κ ^ (-4 : ℤ)) ^ 2 := by
        rw [sq, ← zpow_add₀ hκ.ne']; norm_num
      rw [hk8, Real.sqrt_mul hC8, Real.sqrt_sq (zpow_nonneg hκ.le (-4))]
    exact hcs.trans (hsqrt_le.trans_eq hsqrt_eq)
  exact ⟨hmarkov, hfourth⟩

/-- `L²` Cauchy–Schwarz eighth-moment tail bound (`app_d.tex:434`):
for any `err : Ω → ℝ` with `∫ err^2 ≤ M_2^2` (`M_2 ≥ 0`) and measurable event `E` with
`μ.real E ≤ (C_8 / δ^8) κ^{-8}` (`C_8 ≥ 0`, `κ > 0`, `δ > 0`):
`∫ ω in E, |err ω| ∂μ ≤ (M_2 * √C_8 / δ^4) * κ^{-4}`. -/
theorem jt_l2_eighth_moment_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (err : Ω → ℝ) (E : Set Ω) (hE : MeasurableSet E)
    (herr_abs : Integrable (fun ω => |err ω|) μ)
    (herr2 : Integrable (fun ω => err ω ^ 2) μ)
    (M_2 C_8 κ δ : ℝ) (hM2 : 0 ≤ M_2) (hC8 : 0 ≤ C_8) (hκ : 0 < κ) (hδ : 0 < δ)
    (hL2 : ∫ ω, err ω ^ 2 ∂μ ≤ M_2 ^ 2)
    (hprob : μ.real E ≤ (C_8 / δ ^ 8) * κ ^ (-8 : ℤ)) :
    ∫ ω in E, |err ω| ∂μ ≤ (M_2 * Real.sqrt C_8 / δ ^ 4) * κ ^ (-4 : ℤ) := by
  have hind_eq : ∫ ω in E, |err ω| ∂μ = ∫ ω, E.indicator (fun ω => |err ω|) ω ∂μ := by
    rw [integral_indicator hE]
  rw [hind_eq]
  set p := μ.real E
  set S := ∫ ω, err ω ^ 2 ∂μ
  have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
  have hS_nn : 0 ≤ S := integral_nonneg fun ω => sq_nonneg (err ω)
  have hind_int : Integrable (E.indicator (fun ω => |err ω|)) μ := herr_abs.indicator hE
  have hcs_main : ∫ ω, E.indicator (fun ω => |err ω|) ω ∂μ ≤ Real.sqrt S * Real.sqrt p := by
    have haux (t : ℝ) (ht : 0 < t) :
        ∫ ω, E.indicator (fun ω => |err ω|) ω ∂μ ≤ S / (2 * t) + (t / 2) * p := by
      have hpw : ∀ ω, E.indicator (fun ω => |err ω|) ω ≤
          err ω ^ 2 / (2 * t) + (t / 2) * E.indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one]
          have hden : 0 < 2 * t := by linarith
          have h1 : 2 * t * |err ω| ≤ |err ω| ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (|err ω| - t)]
          rw [sq_abs] at h1
          have h2 : err ω ^ 2 / (2 * t) + t / 2 = (err ω ^ 2 + t ^ 2) / (2 * t) := by field_simp
          rw [h2, le_div_iff₀ hden]; linarith
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero, add_zero]
          exact div_nonneg (sq_nonneg _) (by linarith)
      have h1_int : Integrable (fun ω => err ω ^ 2 / (2 * t)) μ := herr2.div_const (2 * t)
      have h2_int : Integrable (fun ω => (t / 2) * E.indicator (1 : Ω → ℝ) ω) μ :=
        ((integrable_const (1 : ℝ)).indicator hE).const_mul (t / 2)
      have hint_rhs : Integrable (fun ω => err ω ^ 2 / (2 * t) +
          (t / 2) * E.indicator (1 : Ω → ℝ) ω) μ := h1_int.add h2_int
      have hint := integral_mono hind_int hint_rhs hpw
      rw [integral_add h1_int h2_int,
        integral_div, integral_const_mul, integral_indicator_one hE] at hint
      exact hint
    by_cases hp0 : p = 0
    · rw [hp0, Real.sqrt_zero, mul_zero]
      by_contra hgt
      push_neg at hgt
      set I0 := ∫ ω, E.indicator (fun ω => |err ω|) ω ∂μ
      have h := haux ((S + 1) / I0) (div_pos (by linarith) hgt)
      rw [hp0, mul_zero, add_zero] at h
      have hsimp : S / (2 * ((S + 1) / I0)) = (S / (2 * (S + 1))) * I0 := by
        field_simp [hgt.ne', (show S + 1 ≠ 0 by linarith)]
      rw [hsimp] at h
      have hlt : S / (2 * (S + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      nlinarith
    · by_cases hS0 : S = 0
      · rw [hS0, Real.sqrt_zero, zero_mul]
        by_contra hgt
        push_neg at hgt
        set I0 := ∫ ω, E.indicator (fun ω => |err ω|) ω ∂μ
        have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
        have h := haux (I0 / p) (div_pos hgt hp_pos)
        rw [hS0, zero_div, zero_add] at h
        have hsimp : I0 / p / 2 * p = I0 / 2 := by field_simp [hp_pos.ne']
        linarith
      · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
        have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        set t := Real.sqrt S / Real.sqrt p
        have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hS_pos) (Real.sqrt_pos.mpr hp_pos)
        have h := haux t ht_pos
        have heval : S / (2 * t) + (t / 2) * p = Real.sqrt S * Real.sqrt p := by
          have hs2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nn
          have hp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_nn
          have hsp : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
          have hpp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
          dsimp only [t]
          field_simp [hsp, hpp]
          nlinarith
        linarith
  have hsqrtS : Real.sqrt S ≤ M_2 := by
    calc
      Real.sqrt S ≤ Real.sqrt (M_2 ^ 2) := Real.sqrt_le_sqrt hL2
      _ = M_2 := Real.sqrt_sq hM2
  have hsqrtp : Real.sqrt p ≤ (Real.sqrt C_8 / δ ^ 4) * κ ^ (-4 : ℤ) := by
    have h1 : Real.sqrt p ≤ Real.sqrt ((C_8 / δ ^ 8) * κ ^ (-8 : ℤ)) := Real.sqrt_le_sqrt hprob
    have hk8 : κ ^ (-8 : ℤ) = (κ ^ (-4 : ℤ)) ^ 2 := by
      rw [sq, ← zpow_add₀ hκ.ne']; norm_num
    have hd8 : δ ^ 8 = (δ ^ 4) ^ 2 := by ring
    have h2 : Real.sqrt ((C_8 / δ ^ 8) * κ ^ (-8 : ℤ)) = (Real.sqrt C_8 / δ ^ 4) * κ ^ (-4 : ℤ) := by
      rw [hk8, hd8, Real.sqrt_mul (div_nonneg hC8 (sq_nonneg _)), Real.sqrt_div hC8,
        Real.sqrt_sq (pow_nonneg hδ.le 4), Real.sqrt_sq (zpow_nonneg hκ.le (-4))]
    exact h1.trans_eq h2
  calc
    ∫ ω, E.indicator (fun ω => |err ω|) ω ∂μ
      ≤ Real.sqrt S * Real.sqrt p := hcs_main
    _ ≤ M_2 * ((Real.sqrt C_8 / δ ^ 4) * κ ^ (-4 : ℤ)) :=
        mul_le_mul hsqrtS hsqrtp (Real.sqrt_nonneg _) hM2
    _ = (M_2 * Real.sqrt C_8 / δ ^ 4) * κ ^ (-4 : ℤ) := by ring

/-! ### 4. Full observable expectation expansion `|E[ψ] - ψ_0 - κ^{-2} Lψ| ≤ B κ^{-4}` -/

/-- First Euler differential operator `Lψ = ∑_i m_i g_i + (1/2) ∑_{i,j} Sigma_{ij} H_{ij}`
retaining both the mean shift `m` and JT covariance `Σ` (`app_d.tex:433-436`). -/
def firstEulerOp {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (Sigma_mat : ι → ι → ℝ) (g : ι → ℝ) (H : ι → ι → ℝ) : ℝ :=
  (∑ i : ι, m i * g i) + (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H i j

/-- Cubic Taylor polynomial `P_3(Δ)` about the unit source `r = 1`. -/
def cubicTaylorPoly {ι : Type*} [Fintype ι]
    (ψ_0 : ℝ) (g : ι → ℝ) (H : ι → ι → ℝ) (T_3 : ι → ι → ι → ℝ) (Δ : ι → ℝ) : ℝ :=
  ψ_0 + (∑ i : ι, g i * Δ i) +
    (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * (Δ i * Δ j)) +
    (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * (Δ i * Δ j * Δ k))

/-- Complete observable expectation expansion (`app_d.tex:434-437`):
given any finite packet index `ι`, probability space `(Ω, μ)`, fluctuation `Δ : Ω → ι → ℝ`,
fluctuation norm `ρ : Ω → ℝ`, observable `ψ : Ω → ℝ` with cubic Taylor polynomial `P_3(Δ)`:
if on `{ρ ≤ δ}` the remainder obeys `|ψ - P_3| ≤ (M_4 / 24) ρ^4`, globally `∫ (ψ - P_3)^2 ≤ M_tail^2`,
`∫ ρ^8 ≤ C_8 κ^{-8}`, and `Δ` satisfies the JT mean-shift, covariance, and third-cumulant bounds
at scale `κ ≥ κ_0 > 0`, then
`|∫ ψ - ψ_0 - κ^{-2} Lψ| ≤ B κ^{-4}`
for an explicit `κ`-independent constant `B`. -/
theorem jt_euler_observable_expectation_expansion
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ : Ω → ℝ) (Δ : Ω → ι → ℝ) (ρ : Ω → ℝ)
    (ψ_0 : ℝ) (g : ι → ℝ) (H : ι → ι → ℝ) (T_3 : ι → ι → ι → ℝ)
    (m : ι → ℝ) (Sigma_mat : ι → ι → ℝ)
    (κ κ_0 δ M_4 M_tail C_8 c_1 c_2 c_3 : ℝ)
    (hκ0 : 0 < κ_0) (hκ : κ_0 ≤ κ) (hδ : 0 < δ)
    (hM4 : 0 ≤ M_4) (hMtail : 0 ≤ M_tail) (hC8 : 0 ≤ C_8)
    (hc1 : 0 ≤ c_1) (hc2 : 0 ≤ c_2) (hc3 : 0 ≤ c_3)
    (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ_meas : Measurable ρ)
    (hρ8_int : Integrable (fun ω => ρ ω ^ 8) μ)
    (hρ4_int : Integrable (fun ω => ρ ω ^ 4) μ)
    (hψ_int : Integrable ψ μ)
    (hΔ_int : ∀ i, Integrable (fun ω => Δ ω i) μ)
    (hΔ2_int : ∀ i j, Integrable (fun ω => Δ ω i * Δ ω j) μ)
    (hΔ3_int : ∀ i j k, Integrable (fun ω => Δ ω i * Δ ω j * Δ ω k) μ)
    (herr2_int : Integrable (fun ω => (ψ ω - cubicTaylorPoly ψ_0 g H T_3 (Δ ω)) ^ 2) μ)
    (hball : ∀ ω, ρ ω ≤ δ → |ψ ω - cubicTaylorPoly ψ_0 g H T_3 (Δ ω)| ≤ (M_4 / 24) * ρ ω ^ 4)
    (hL2 : ∫ ω, (ψ ω - cubicTaylorPoly ψ_0 g H T_3 (Δ ω)) ^ 2 ∂μ ≤ M_tail ^ 2)
    (h8 : ∫ ω, ρ ω ^ 8 ∂μ ≤ C_8 * κ ^ (-8 : ℤ))
    (hmean : ∀ i, |(∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * m i| ≤ c_1 * κ ^ (-4 : ℤ))
    (hcov : ∀ i j, |(∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) ∂μ) -
        κ ^ (-2 : ℤ) * Sigma_mat i j| ≤ c_2 * κ ^ (-4 : ℤ))
    (hk3 : ∀ i j k, |∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) *
        (Δ ω k - ∫ ω', Δ ω' k ∂μ) ∂μ| ≤ c_3 * κ ^ (-4 : ℤ)) :
    let M_b (i : ι) := |m i| + c_1 * κ_0 ^ (-2 : ℤ)
    let S_b (i j : ι) := |Sigma_mat i j| + c_2 * κ_0 ^ (-2 : ℤ)
    let B : ℝ :=
      (M_4 / 24 + M_tail / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H i j| * (c_2 + M_b i * M_b j)) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_3 i j k| *
        (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
          M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ)))
    |(∫ ω, ψ ω ∂μ) - ψ_0 - κ ^ (-2 : ℤ) * firstEulerOp m Sigma_mat g H| ≤ B * κ ^ (-4 : ℤ) := by
  dsimp only
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ0 hκ
  set P3 : Ω → ℝ := fun ω => cubicTaylorPoly ψ_0 g H T_3 (Δ ω)
  set err : Ω → ℝ := fun ω => ψ ω - P3 ω
  have hP3_int : Integrable P3 μ := by
    have h1 : Integrable (fun ω => ∑ i : ι, g i * Δ ω i) μ :=
      integrable_finset_sum _ fun i _ => (hΔ_int i).const_mul (g i)
    have h2 : Integrable (fun ω => (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, H i j * (Δ ω i * Δ ω j)) μ :=
      (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
        (hΔ2_int i j).const_mul (H i j)).const_mul (1 / 2 : ℝ)
    have h3 : Integrable (fun ω => (1 / 6 : ℝ) *
        ∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * (Δ ω i * Δ ω j * Δ ω k)) μ :=
      (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
        integrable_finset_sum _ fun k _ =>
          (hΔ3_int i j k).const_mul (T_3 i j k)).const_mul (1 / 6 : ℝ)
    exact (((integrable_const ψ_0).add h1).add h2).add h3
  have herr_int : Integrable err μ := hψ_int.sub hP3_int
  -- 1. Split ∫ |err| into ball {ρ ≤ δ} and tail {δ < ρ}
  set E : Set Ω := {ω | δ < ρ ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hρ_meas
  have hmf := jt_eighth_moment_markov_and_fourth μ ρ hρ_nn hρ_meas hρ8_int hρ4_int C_8 κ δ hC8 hκ_pos hδ h8
  have htail := jt_l2_eighth_moment_tail_bound μ err E hE herr_int.abs herr2_int
    M_tail C_8 κ δ hMtail hC8 hκ_pos hδ hL2 hmf.1
  have hball_int : ∫ ω in Eᶜ, |err ω| ∂μ ≤ (M_4 / 24) * Real.sqrt C_8 * κ ^ (-4 : ℤ) := by
    have h1 : ∫ ω in Eᶜ, |err ω| ∂μ = ∫ ω, Eᶜ.indicator (fun ω => |err ω|) ω ∂μ :=
      (integral_indicator hE.compl).symm
    rw [h1]
    have hpw : ∀ ω, Eᶜ.indicator (fun ω => |err ω|) ω ≤ (M_4 / 24) * ρ ω ^ 4 := by
      intro ω
      by_cases hω : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hω]
        have hle : ρ ω ≤ δ := not_lt.mp hω
        exact hball ω hle
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (div_nonneg hM4 (by norm_num)) (pow_nonneg (hρ_nn ω) 4)
    have hint := integral_mono (herr_int.abs.indicator hE.compl) (hρ4_int.const_mul (M_4 / 24)) hpw
    rw [integral_const_mul] at hint
    calc
      ∫ ω, Eᶜ.indicator (fun ω => |err ω|) ω ∂μ
        ≤ (M_4 / 24) * ∫ ω, ρ ω ^ 4 ∂μ := hint
      _ ≤ (M_4 / 24) * (Real.sqrt C_8 * κ ^ (-4 : ℤ)) :=
          mul_le_mul_of_nonneg_left hmf.2 (div_nonneg hM4 (by norm_num))
      _ = (M_4 / 24) * Real.sqrt C_8 * κ ^ (-4 : ℤ) := by ring
  have herr_bound : |∫ ω, err ω ∂μ| ≤ (M_4 / 24 + M_tail / δ ^ 4) * Real.sqrt C_8 * κ ^ (-4 : ℤ) := by
    have habs : |∫ ω, err ω ∂μ| ≤ ∫ ω, |err ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm err
    have hsplit : ∫ ω, |err ω| ∂μ = (∫ ω in E, |err ω| ∂μ) + (∫ ω in Eᶜ, |err ω| ∂μ) := by
      rw [← integral_add_compl hE herr_int.abs]
    have hsum : (M_tail * Real.sqrt C_8 / δ ^ 4) * κ ^ (-4 : ℤ) +
        (M_4 / 24) * Real.sqrt C_8 * κ ^ (-4 : ℤ) =
        (M_4 / 24 + M_tail / δ ^ 4) * Real.sqrt C_8 * κ ^ (-4 : ℤ) := by ring
    linarith
  -- 2. Evaluate ∫ P3 explicitly in terms of 1st, 2nd, 3rd raw moments
  have hP3_eval :
      ∫ ω, P3 ω ∂μ =
        ψ_0 + (∑ i : ι, g i * ∫ ω, Δ ω i ∂μ) +
        (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * ∫ ω, Δ ω i * Δ ω j ∂μ) +
        (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ) := by
    have h1 : Integrable (fun ω => ∑ i : ι, g i * Δ ω i) μ :=
      integrable_finset_sum _ fun i _ => (hΔ_int i).const_mul (g i)
    have h2 : Integrable (fun ω => (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, H i j * (Δ ω i * Δ ω j)) μ :=
      (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
        (hΔ2_int i j).const_mul (H i j)).const_mul (1 / 2 : ℝ)
    have h3 : Integrable (fun ω => (1 / 6 : ℝ) *
        ∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * (Δ ω i * Δ ω j * Δ ω k)) μ :=
      (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
        integrable_finset_sum _ fun k _ =>
          (hΔ3_int i j k).const_mul (T_3 i j k)).const_mul (1 / 6 : ℝ)
    have h01 : Integrable (fun ω => ψ_0 + ∑ i : ι, g i * Δ ω i) μ := (integrable_const ψ_0).add h1
    have h012 : Integrable (fun ω => ψ_0 + (∑ i : ι, g i * Δ ω i) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, H i j * (Δ ω i * Δ ω j)) μ := h01.add h2
    change ∫ ω, (ψ_0 + (∑ i : ι, g i * Δ ω i) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * (Δ ω i * Δ ω j)) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * (Δ ω i * Δ ω j * Δ ω k))) ∂μ = _
    rw [integral_add h012 h3, integral_add h01 h2, integral_add (integrable_const ψ_0) h1,
      integral_const, integral_const_mul, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [integral_finset_sum _ fun i _ => (hΔ_int i).const_mul (g i)]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hΔ2_int i j).const_mul (H i j)]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun k _ => (hΔ3_int i j k).const_mul (T_3 i j k)]
    simp_rw [integral_const_mul]
    congr 1
    · congr 1
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum _ fun j _ => (hΔ2_int i j).const_mul (H i j)]
      simp_rw [integral_const_mul]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ =>
        (hΔ3_int i j k).const_mul (T_3 i j k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum _ fun k _ => (hΔ3_int i j k).const_mul (T_3 i j k)]
      simp_rw [integral_const_mul]
  -- 3. Bound |∫ P3 - ψ_0 - κ^{-2} Lψ| via cumulant-to-moment scaling
  set M_b : ι → ℝ := fun i => |m i| + c_1 * κ_0 ^ (-2 : ℤ)
  set S_b : ι → ι → ℝ := fun i j => |Sigma_mat i j| + c_2 * κ_0 ^ (-2 : ℤ)
  have h1_term :
      |(∑ i : ι, g i * ∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * (∑ i : ι, m i * g i)| ≤
        (∑ i : ι, |g i| * c_1) * κ ^ (-4 : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    calc
      |∑ i : ι, (g i * ∫ ω, Δ ω i ∂μ - κ ^ (-2 : ℤ) * (m i * g i))|
        ≤ ∑ i : ι, |g i * ∫ ω, Δ ω i ∂μ - κ ^ (-2 : ℤ) * (m i * g i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, |g i| * c_1 * κ ^ (-4 : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have heq : g i * ∫ ω, Δ ω i ∂μ - κ ^ (-2 : ℤ) * (m i * g i) =
              g i * ((∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * m i) := by ring
          rw [heq, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hmean i) (abs_nonneg _)
  have h2_term :
      |(1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * ∫ ω, Δ ω i * Δ ω j ∂μ) -
        κ ^ (-2 : ℤ) * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H i j)| ≤
        (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H i j| * (c_2 + M_b i * M_b j)) * κ ^ (-4 : ℤ) := by
    have hrew :
        (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * ∫ ω, Δ ω i * Δ ω j ∂μ) -
          κ ^ (-2 : ℤ) * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H i j) =
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          H i j * ((∫ ω, Δ ω i * Δ ω j ∂μ) - κ ^ (-2 : ℤ) * Sigma_mat i j) := by
      rw [mul_left_comm (κ ^ (-2 : ℤ)) (1 / 2 : ℝ), ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_mul]
    calc
      |∑ i : ι, ∑ j : ι, H i j * ((∫ ω, Δ ω i * Δ ω j ∂μ) - κ ^ (-2 : ℤ) * Sigma_mat i j)|
        ≤ ∑ i : ι, |∑ j : ι, H i j * ((∫ ω, Δ ω i * Δ ω j ∂μ) - κ ^ (-2 : ℤ) * Sigma_mat i j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (∑ j : ι, |H i j| * (c_2 + M_b i * M_b j)) * κ ^ (-4 : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          calc
            |∑ j : ι, H i j * ((∫ ω, Δ ω i * Δ ω j ∂μ) - κ ^ (-2 : ℤ) * Sigma_mat i j)|
              ≤ ∑ j : ι, |H i j * ((∫ ω, Δ ω i * Δ ω j ∂μ) - κ ^ (-2 : ℤ) * Sigma_mat i j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : ι, |H i j| * (c_2 + M_b i * M_b j) * κ ^ (-4 : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul, mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [jt_second_moment_from_cov_mean μ (fun ω => Δ ω i) (fun ω => Δ ω j)
                  (hΔ_int i) (hΔ_int j) (hΔ2_int i j)]
                exact (jt_moment_scaling_from_cumulants κ κ_0 hκ0 hκ
                  (∫ ω, Δ ω i ∂μ) (∫ ω, Δ ω j ∂μ) (∫ ω, Δ ω i ∂μ) (m i) (m j) (m i)
                  (∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) ∂μ)
                  (∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω i - ∫ ω', Δ ω' i ∂μ) ∂μ)
                  (∫ ω, (Δ ω j - ∫ ω', Δ ω' j ∂μ) * (Δ ω i - ∫ ω', Δ ω' i ∂μ) ∂μ)
                  (Sigma_mat i j) (Sigma_mat i i) (Sigma_mat j i)
                  (∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) *
                    (Δ ω i - ∫ ω', Δ ω' i ∂μ) ∂μ)
                  c_1 c_2 c_3 hc1 hc2 hc3
                  (hmean i) (hmean j) (hmean i) (hcov i j) (hcov i i) (hcov j i) (hk3 i j i)).1
  have h3_term :
      |(1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ)| ≤
        (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_3 i j k| *
          (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
            M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ))) * κ ^ (-4 : ℤ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.sum_mul]
    calc
      |∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ|
        ≤ ∑ i : ι, |∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (∑ j : ι, ∑ k : ι, |T_3 i j k| *
            (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
              M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ))) * κ ^ (-4 : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          calc
            |∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ|
              ≤ ∑ j : ι, |∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : ι, (∑ k : ι, |T_3 i j k| *
                  (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
                    M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ))) * κ ^ (-4 : ℤ) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [Finset.sum_mul]
                calc
                  |∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ|
                    ≤ ∑ k : ι, |T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ k : ι, |T_3 i j k| *
                        (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
                          M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) := by
                      refine Finset.sum_le_sum fun k _ => ?_
                      rw [abs_mul, mul_assoc]
                      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                      rw [jt_third_moment_from_cumulant μ (fun ω => Δ ω i) (fun ω => Δ ω j)
                        (fun ω => Δ ω k) (hΔ_int i) (hΔ_int j) (hΔ_int k)
                        (hΔ2_int i j) (hΔ2_int i k) (hΔ2_int j k) (hΔ3_int i j k)]
                      exact (jt_moment_scaling_from_cumulants κ κ_0 hκ0 hκ
                        (∫ ω, Δ ω i ∂μ) (∫ ω, Δ ω j ∂μ) (∫ ω, Δ ω k ∂μ) (m i) (m j) (m k)
                        (∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) ∂μ)
                        (∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω k - ∫ ω', Δ ω' k ∂μ) ∂μ)
                        (∫ ω, (Δ ω j - ∫ ω', Δ ω' j ∂μ) * (Δ ω k - ∫ ω', Δ ω' k ∂μ) ∂μ)
                        (Sigma_mat i j) (Sigma_mat i k) (Sigma_mat j k)
                        (∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) *
                          (Δ ω k - ∫ ω', Δ ω' k ∂μ) ∂μ)
                        c_1 c_2 c_3 hc1 hc2 hc3
                        (hmean i) (hmean j) (hmean k) (hcov i j) (hcov i k) (hcov j k) (hk3 i j k)).2
  -- 4. Assemble ∫ ψ = ∫ err + ∫ P3
  have hψ_split : ∫ ω, ψ ω ∂μ = (∫ ω, err ω ∂μ) + (∫ ω, P3 ω ∂μ) := by
    have hsum : ψ = fun ω => err ω + P3 ω := by ext ω; simp [err]
    conv_lhs => rw [hsum]
    exact integral_add herr_int hP3_int
  have htotal :
      (∫ ω, ψ ω ∂μ) - ψ_0 - κ ^ (-2 : ℤ) * firstEulerOp m Sigma_mat g H =
        (∫ ω, err ω ∂μ) +
        ((∑ i : ι, g i * ∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * (∑ i : ι, m i * g i)) +
        ((1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * ∫ ω, Δ ω i * Δ ω j ∂μ) -
          κ ^ (-2 : ℤ) * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H i j)) +
        ((1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ)) := by
    rw [hψ_split, hP3_eval]
    unfold firstEulerOp
    ring
  rw [htotal]
  have ha1 := abs_add_le
    ((∫ ω, err ω ∂μ) +
      ((∑ i : ι, g i * ∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * (∑ i : ι, m i * g i)) +
      ((1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * ∫ ω, Δ ω i * Δ ω j ∂μ) -
        κ ^ (-2 : ℤ) * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H i j)))
    ((1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * ∫ ω, Δ ω i * Δ ω j * Δ ω k ∂μ))
  have ha2 := abs_add_le
    ((∫ ω, err ω ∂μ) +
      ((∑ i : ι, g i * ∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * (∑ i : ι, m i * g i)))
    ((1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, H i j * ∫ ω, Δ ω i * Δ ω j ∂μ) -
      κ ^ (-2 : ℤ) * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H i j))
  have ha3 := abs_add_le (∫ ω, err ω ∂μ)
    ((∑ i : ι, g i * ∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * (∑ i : ι, m i * g i))
  linarith

/-! ### 5. Target-ball denominator floor `E[D] ≥ d_0 / 2` -/

/-- Direct target-ball denominator floor (`app_d.tex:437-438`):
if `D ≥ 0` everywhere, `D ≥ (3/4) d_0` on the target ball `{ρ ≤ δ}` (`d_0 > 0`), and the eighth-moment
Markov bound obeys `(C_8 / δ^8) κ^{-8} ≤ 1/3`, then `∫ D ≥ d_0 / 2`. -/
theorem jt_target_ball_denominator_floor
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D ρ : Ω → ℝ) (hD_int : Integrable D μ) (hD_nn : ∀ ω, 0 ≤ D ω)
    (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ_meas : Measurable ρ)
    (hρ8_int : Integrable (fun ω => ρ ω ^ 8) μ)
    (hρ4_int : Integrable (fun ω => ρ ω ^ 4) μ)
    (d_0 C_8 κ δ : ℝ) (hd0 : 0 < d_0) (hC8 : 0 ≤ C_8) (hκ : 0 < κ) (hδ : 0 < δ)
    (hball_D : ∀ ω, ρ ω ≤ δ → (3 / 4 : ℝ) * d_0 ≤ D ω)
    (h8 : ∫ ω, ρ ω ^ 8 ∂μ ≤ C_8 * κ ^ (-8 : ℤ))
    (hsmall : (C_8 / δ ^ 8) * κ ^ (-8 : ℤ) ≤ 1 / 3) :
    d_0 / 2 ≤ ∫ ω, D ω ∂μ := by
  set E : Set Ω := {ω | δ < ρ ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hρ_meas
  have hmf := jt_eighth_moment_markov_and_fourth μ ρ hρ_nn hρ_meas hρ8_int hρ4_int C_8 κ δ hC8 hκ hδ h8
  have hp_le : μ.real E ≤ 1 / 3 := hmf.1.trans hsmall
  have hcompl_ge : (2 / 3 : ℝ) ≤ μ.real Eᶜ := by
    have hadd : μ.real E + μ.real Eᶜ = 1 := by
      have h1 : μ E + μ Eᶜ = μ Set.univ := by
        rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self]
      rw [measure_univ] at h1
      have hne1 : μ E ≠ ⊤ := measure_ne_top μ E
      have hne2 : μ Eᶜ ≠ ⊤ := measure_ne_top μ Eᶜ
      have h2 := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at h2
      exact h2
    linarith
  have hpw : ∀ ω, Eᶜ.indicator (fun _ => (3 / 4 : ℝ) * d_0) ω ≤ D ω := by
    intro ω
    by_cases hω : ω ∈ Eᶜ
    · rw [Set.indicator_of_mem hω]
      exact hball_D ω (not_lt.mp hω)
    · rw [Set.indicator_of_notMem hω]
      exact hD_nn ω
  have hint := integral_mono ((integrable_const ((3 / 4 : ℝ) * d_0)).indicator hE.compl) hD_int hpw
  rw [integral_indicator_const _ hE.compl, smul_eq_mul] at hint
  have hmul : d_0 / 2 ≤ μ.real Eᶜ * ((3 / 4 : ℝ) * d_0) := by nlinarith
  exact hmul.trans hint

/-- Asymptotic expansion-induced denominator floor: from `|ED - D_0 - κ^{-2} L_D| ≤ B_D κ^{-4}`
with `D_0 ≥ d_0 > 0`, `B_D ≥ 0`, and `κ ≥ max 1 (√(4 (|L_D| + B_D) / d_0))`, we have
`ED ≥ d_0 / 2 > 0`. -/
theorem jt_expansion_denominator_floor
    (ED D_0 L_D B_D d_0 κ : ℝ)
    (hd0 : 0 < d_0) (hD0 : d_0 ≤ D_0) (hBD : 0 ≤ B_D)
    (hκ1 : 1 ≤ κ)
    (hκ_big : 4 * (|L_D| + B_D) / d_0 ≤ κ ^ 2)
    (hD_exp : |ED - D_0 - κ ^ (-2 : ℤ) * L_D| ≤ B_D * κ ^ (-4 : ℤ)) :
    d_0 / 2 ≤ ED := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
  have hκ4_le_κ2 : κ ^ (-4 : ℤ) ≤ κ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    have h1 : κ ^ 2 ≤ κ ^ 4 := by
      have hκ2_ge1 : 1 ≤ κ ^ 2 := by nlinarith
      nlinarith
    exact inv_anti₀ hκ2_pos h1
  have hκ2_inv : κ ^ (-2 : ℤ) = (κ ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hshift : (|L_D| + B_D) * κ ^ (-2 : ℤ) ≤ d_0 / 4 := by
    rw [hκ2_inv, mul_inv_le_iff₀ hκ2_pos]
    have hmul := (div_le_iff₀ hd0).mp hκ_big
    linarith
  have habs_lo := (abs_le.mp hD_exp).1
  have hL_ge : -(|L_D| * κ ^ (-2 : ℤ)) ≤ κ ^ (-2 : ℤ) * L_D := by
    have h := neg_abs_le L_D
    have h2 := mul_le_mul_of_nonneg_left h (zpow_nonneg hκ_pos.le (-2))
    linarith
  have hB_le : B_D * κ ^ (-4 : ℤ) ≤ B_D * κ ^ (-2 : ℤ) :=
    mul_le_mul_of_nonneg_left hκ4_le_κ2 hBD
  linarith

/-! ### 6. Exact quotient subtraction & uniform `O(κ^{-4})` remainder -/

/-- Exact quotient subtraction identity and uniform `O(κ^{-4})` remainder (`app_d.tex:438-439`):
for ANY `EN, ED, N_0, D_0, L_N, L_D, B_N, B_D, d_0, κ, κ_0` satisfying:
- `|EN - N_0 - κ^{-2} L_N| ≤ B_N κ^{-4}`, `|ED - D_0 - κ^{-2} L_D| ≤ B_D κ^{-4}`,
- `D_0 ≥ d_0 > 0`, `ED ≥ d_0 / 2`, `κ ≥ κ_0 > 0`:
1. Exact rational subtraction identity;
2. Uniform `O(κ^{-4})` bound `≤ C_quot κ^{-4}` with explicit `κ`-independent constant `C_quot`. -/
theorem jt_quotient_euler_identity_and_uniform_remainder
    (EN ED N_0 D_0 L_N L_D B_N B_D d_0 κ κ_0 : ℝ)
    (hd0 : 0 < d_0) (hD0 : d_0 ≤ D_0) (hED : d_0 / 2 ≤ ED)
    (hκ0 : 0 < κ_0) (hκ : κ_0 ≤ κ) (hBN : 0 ≤ B_N) (hBD : 0 ≤ B_D)
    (hN_exp : |EN - N_0 - κ ^ (-2 : ℤ) * L_N| ≤ B_N * κ ^ (-4 : ℤ))
    (hD_exp : |ED - D_0 - κ ^ (-2 : ℤ) * L_D| ≤ B_D * κ ^ (-4 : ℤ)) :
    let e_N := EN - N_0 - κ ^ (-2 : ℤ) * L_N
    let e_D := ED - D_0 - κ ^ (-2 : ℤ) * L_D
    let coeff := (L_N * D_0 - N_0 * L_D) / D_0 ^ 2
    let C_quot := (2 / d_0 ^ 3) *
      (d_0 * (B_N * D_0 + |N_0| * B_D) +
        |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)))
    (EN / ED - N_0 / D_0 - κ ^ (-2 : ℤ) * coeff =
      (e_N * D_0 - N_0 * e_D) / (D_0 * ED) -
        κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D)) /
          (D_0 ^ 2 * ED)) ∧
    (|EN / ED - N_0 / D_0 - κ ^ (-2 : ℤ) * coeff| ≤ C_quot * κ ^ (-4 : ℤ)) := by
  dsimp only
  set e_N := EN - N_0 - κ ^ (-2 : ℤ) * L_N
  set e_D := ED - D_0 - κ ^ (-2 : ℤ) * L_D
  have hD0_pos : 0 < D_0 := lt_of_lt_of_le hd0 hD0
  have hED_pos : 0 < ED := lt_of_lt_of_le (by linarith) hED
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ0 hκ
  have hκ2_pos : 0 < κ ^ (-2 : ℤ) := zpow_pos hκ_pos (-2)
  have hκ4_pos : 0 < κ ^ (-4 : ℤ) := zpow_pos hκ_pos (-4)
  have hκ4_eq : κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) = κ ^ (-4 : ℤ) := by
    rw [← zpow_add₀ hκ_pos.ne']; norm_num
  have hκ2_le : κ ^ (-2 : ℤ) ≤ κ_0 ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    exact inv_anti₀ (sq_pos_of_pos hκ0) (sq_le_sq' (by linarith) hκ)
  have hident :
      EN / ED - N_0 / D_0 - κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) / D_0 ^ 2) =
        (e_N * D_0 - N_0 * e_D) / (D_0 * ED) -
          κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D)) /
            (D_0 ^ 2 * ED) := by
    have hEN_eq : EN = N_0 + κ ^ (-2 : ℤ) * L_N + e_N := by simp [e_N]
    have hED_eq : ED = D_0 + κ ^ (-2 : ℤ) * L_D + e_D := by simp [e_D]
    set u := κ ^ (-2 : ℤ)
    field_simp [hD0_pos.ne', hED_pos.ne']
    rw [hEN_eq]
    conv_lhs => rw [hED_eq]
    ring
  refine ⟨hident, ?_⟩
  rw [hident]
  have hden1 : d_0 ^ 2 / 2 ≤ D_0 * ED := by nlinarith
  have hden2 : d_0 ^ 3 / 2 ≤ D_0 ^ 2 * ED := by
    have hsq : d_0 ^ 2 ≤ D_0 ^ 2 := by nlinarith
    nlinarith
  have hnum1 : |e_N * D_0 - N_0 * e_D| ≤ (B_N * D_0 + |N_0| * B_D) * κ ^ (-4 : ℤ) := by
    calc
      |e_N * D_0 - N_0 * e_D| ≤ |e_N * D_0| + |N_0 * e_D| := abs_sub _ _
      _ = |e_N| * D_0 + |N_0| * |e_D| := by rw [abs_mul, abs_mul, abs_of_pos hD0_pos]
      _ ≤ (B_N * κ ^ (-4 : ℤ)) * D_0 + |N_0| * (B_D * κ ^ (-4 : ℤ)) :=
          add_le_add (mul_le_mul_of_nonneg_right hN_exp hD0_pos.le)
            (mul_le_mul_of_nonneg_left hD_exp (abs_nonneg _))
      _ = (B_N * D_0 + |N_0| * B_D) * κ ^ (-4 : ℤ) := by ring
  have hterm1 : |(e_N * D_0 - N_0 * e_D) / (D_0 * ED)| ≤
      (2 / d_0 ^ 2) * (B_N * D_0 + |N_0| * B_D) * κ ^ (-4 : ℤ) := by
    rw [abs_div, abs_of_pos (mul_pos hD0_pos hED_pos)]
    have hinv : (D_0 * ED)⁻¹ ≤ 2 / d_0 ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos hD0_pos hED_pos)]
      have h1 : 1 ≤ (2 / d_0 ^ 2) * (d_0 ^ 2 / 2) := by
        field_simp [hd0.ne']
        norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left hden1 (by positivity))
    calc
      |e_N * D_0 - N_0 * e_D| / (D_0 * ED)
        = |e_N * D_0 - N_0 * e_D| * (D_0 * ED)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((B_N * D_0 + |N_0| * B_D) * κ ^ (-4 : ℤ)) * (2 / d_0 ^ 2) :=
          mul_le_mul hnum1 hinv (inv_nonneg.mpr (mul_pos hD0_pos hED_pos).le)
            (mul_nonneg (add_nonneg (mul_nonneg hBN hD0_pos.le) (mul_nonneg (abs_nonneg _) hBD))
              hκ4_pos.le)
      _ = (2 / d_0 ^ 2) * (B_N * D_0 + |N_0| * B_D) * κ ^ (-4 : ℤ) := by ring
  have hmid : |κ ^ (-2 : ℤ) * L_D + e_D| ≤ (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ) := by
    have h2 : |e_D| ≤ (B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ) := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ2_le hBD) hκ2_pos.le
      calc
        |e_D| ≤ B_D * κ ^ (-4 : ℤ) := hD_exp
        _ = B_D * κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ) := by rw [← hκ4_eq]; ring
        _ ≤ B_D * κ_0 ^ (-2 : ℤ) * κ ^ (-2 : ℤ) := by linarith
    calc
      |κ ^ (-2 : ℤ) * L_D + e_D| ≤ |κ ^ (-2 : ℤ) * L_D| + |e_D| := abs_add_le _ _
      _ = |L_D| * κ ^ (-2 : ℤ) + |e_D| := by rw [abs_mul, abs_of_pos hκ2_pos, mul_comm]
      _ ≤ |L_D| * κ ^ (-2 : ℤ) + (B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ) := add_le_add le_rfl h2
      _ = (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ) := by ring
  have hnum2 :
      |κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D))| ≤
        |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) := by
    rw [abs_mul, abs_mul, abs_of_pos hκ2_pos]
    calc
      κ ^ (-2 : ℤ) * (|L_N * D_0 - N_0 * L_D| * |κ ^ (-2 : ℤ) * L_D + e_D|)
        ≤ κ ^ (-2 : ℤ) * (|L_N * D_0 - N_0 * L_D| * ((|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-2 : ℤ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (abs_nonneg _)) hκ2_pos.le
      _ = |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * (κ ^ (-2 : ℤ) * κ ^ (-2 : ℤ)) := by
          ring
      _ = |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) := by rw [hκ4_eq]
  have hterm2 :
      |κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D)) / (D_0 ^ 2 * ED)| ≤
        (2 / d_0 ^ 3) * |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) := by
    rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hD0_pos) hED_pos)]
    have hinv : (D_0 ^ 2 * ED)⁻¹ ≤ 2 / d_0 ^ 3 := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos (sq_pos_of_pos hD0_pos) hED_pos)]
      have h1 : 1 ≤ (2 / d_0 ^ 3) * (d_0 ^ 3 / 2) := by
        field_simp [hd0.ne']
        norm_num
      exact h1.trans (mul_le_mul_of_nonneg_left hden2 (by positivity))
    calc
      |κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D))| / (D_0 ^ 2 * ED)
        = |κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D))| *
            (D_0 ^ 2 * ED)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (|L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ)) *
            (2 / d_0 ^ 3) :=
          mul_le_mul hnum2 hinv (inv_nonneg.mpr (mul_pos (sq_pos_of_pos hD0_pos) hED_pos).le)
            (by positivity)
      _ = (2 / d_0 ^ 3) * |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) *
            κ ^ (-4 : ℤ) := by ring
  have htri := abs_sub
    ((e_N * D_0 - N_0 * e_D) / (D_0 * ED))
    (κ ^ (-2 : ℤ) * ((L_N * D_0 - N_0 * L_D) * (κ ^ (-2 : ℤ) * L_D + e_D)) / (D_0 ^ 2 * ED))
  have hcombine :
      (2 / d_0 ^ 2) * (B_N * D_0 + |N_0| * B_D) * κ ^ (-4 : ℤ) +
        (2 / d_0 ^ 3) * |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)) * κ ^ (-4 : ℤ) =
      (2 / d_0 ^ 3) *
        (d_0 * (B_N * D_0 + |N_0| * B_D) +
          |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ))) * κ ^ (-4 : ℤ) := by
    field_simp [hd0.ne']
  linarith

/-- Explicit decomposition of the first Euler quotient coefficient into its mean-shift
contribution and its JT-covariance contribution (`app_o.tex:664-665`, `app_d.tex:433-436`). -/
theorem jt_first_euler_coeff_mean_cov_split {ι : Type*} [Fintype ι]
    (N_0 D_0 : ℝ) (hD0 : D_0 ≠ 0)
    (m : ι → ℝ) (Sigma_mat : ι → ι → ℝ)
    (g_N g_D : ι → ℝ) (H_N H_D : ι → ι → ℝ) :
    (firstEulerOp m Sigma_mat g_N H_N * D_0 - N_0 * firstEulerOp m Sigma_mat g_D H_D) / D_0 ^ 2 =
      (∑ i : ι, m i * ((g_N i * D_0 - N_0 * g_D i) / D_0 ^ 2)) +
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * ((H_N i j * D_0 - N_0 * H_D i j) / D_0 ^ 2) := by
  unfold firstEulerOp
  have h1 :
      (∑ i : ι, m i * ((g_N i * D_0 - N_0 * g_D i) / D_0 ^ 2)) =
        ((∑ i : ι, m i * g_N i) * D_0 - N_0 * (∑ i : ι, m i * g_D i)) / D_0 ^ 2 := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by field_simp [hD0]
  have h2 :
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * ((H_N i j * D_0 - N_0 * H_D i j) / D_0 ^ 2) =
        (((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H_N i j) * D_0 -
          N_0 * ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * H_D i j)) / D_0 ^ 2 := by
    have hinner :
        (∑ i : ι, ∑ j : ι, Sigma_mat i j * ((H_N i j * D_0 - N_0 * H_D i j) / D_0 ^ 2)) =
          ((∑ i : ι, ∑ j : ι, Sigma_mat i j * H_N i j) * D_0 -
            N_0 * (∑ i : ι, ∑ j : ι, Sigma_mat i j * H_D i j)) / D_0 ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by field_simp [hD0]
    rw [hinner]
    field_simp [hD0]
  rw [h1, h2]
  field_simp [hD0]
  ring

/-- End-to-end composed return for `prop:replica` (v) (`app_o.tex:662-666`, `app_d.tex:430-439`):
on ONE shared probability space `(Ω, μ)` with ONE shared fluctuation vector `Δ : Ω → ι → ℝ`,
norm `ρ : Ω → ℝ`, numerator `N : Ω → ℝ`, and nonnegative event-probability denominator `D : Ω → ℝ`:
combining the third-order Taylor expansions on `{ρ ≤ δ}`, the eighth-moment tail `E[ρ^8] ≤ C_8 κ^{-8}`,
the mean-shift + JT-covariance + third-cumulant scalings, the target-ball denominator floor
`E[D] ≥ d_0 / 2`, and exact quotient subtraction yields:
1. `d_0 / 2 ≤ ∫ D`;
2. `|(∫ N) / (∫ D) - N_0 / D_0 - κ^{-2} coeff| ≤ C_quot κ^{-4}` with explicit `κ`-independent
   `C_quot`, where `coeff = (L_N D_0 - N_0 L_D) / D_0^2` decomposes explicitly into its mean-shift
   and JT-covariance contributions. -/
theorem jt_eow_normalized_observable_first_euler_return
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N D : Ω → ℝ) (Δ : Ω → ι → ℝ) (ρ : Ω → ℝ)
    (N_0 D_0 : ℝ) (g_N g_D : ι → ℝ) (H_N H_D : ι → ι → ℝ) (T_N T_D : ι → ι → ι → ℝ)
    (m : ι → ℝ) (Sigma_mat : ι → ι → ℝ)
    (d_0 κ κ_0 δ M_4N M_4D M_tailN M_tailD C_8 c_1 c_2 c_3 : ℝ)
    (hd0 : 0 < d_0) (hD0 : d_0 ≤ D_0)
    (hκ0 : 0 < κ_0) (hκ : κ_0 ≤ κ) (hδ : 0 < δ)
    (hM4N : 0 ≤ M_4N) (hM4D : 0 ≤ M_4D) (hMtN : 0 ≤ M_tailN) (hMtD : 0 ≤ M_tailD)
    (hC8 : 0 ≤ C_8) (hc1 : 0 ≤ c_1) (hc2 : 0 ≤ c_2) (hc3 : 0 ≤ c_3)
    (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ_meas : Measurable ρ)
    (hρ8_int : Integrable (fun ω => ρ ω ^ 8) μ)
    (hρ4_int : Integrable (fun ω => ρ ω ^ 4) μ)
    (hN_int : Integrable N μ) (hD_int : Integrable D μ) (hD_nn : ∀ ω, 0 ≤ D ω)
    (hΔ_int : ∀ i, Integrable (fun ω => Δ ω i) μ)
    (hΔ2_int : ∀ i j, Integrable (fun ω => Δ ω i * Δ ω j) μ)
    (hΔ3_int : ∀ i j k, Integrable (fun ω => Δ ω i * Δ ω j * Δ ω k) μ)
    (herrN2 : Integrable (fun ω => (N ω - cubicTaylorPoly N_0 g_N H_N T_N (Δ ω)) ^ 2) μ)
    (herrD2 : Integrable (fun ω => (D ω - cubicTaylorPoly D_0 g_D H_D T_D (Δ ω)) ^ 2) μ)
    (hballN : ∀ ω, ρ ω ≤ δ → |N ω - cubicTaylorPoly N_0 g_N H_N T_N (Δ ω)| ≤ (M_4N / 24) * ρ ω ^ 4)
    (hballD : ∀ ω, ρ ω ≤ δ → |D ω - cubicTaylorPoly D_0 g_D H_D T_D (Δ ω)| ≤ (M_4D / 24) * ρ ω ^ 4)
    (hballD_floor : ∀ ω, ρ ω ≤ δ → (3 / 4 : ℝ) * d_0 ≤ D ω)
    (hL2N : ∫ ω, (N ω - cubicTaylorPoly N_0 g_N H_N T_N (Δ ω)) ^ 2 ∂μ ≤ M_tailN ^ 2)
    (hL2D : ∫ ω, (D ω - cubicTaylorPoly D_0 g_D H_D T_D (Δ ω)) ^ 2 ∂μ ≤ M_tailD ^ 2)
    (h8 : ∫ ω, ρ ω ^ 8 ∂μ ≤ C_8 * κ ^ (-8 : ℤ))
    (hsmall : (C_8 / δ ^ 8) * κ ^ (-8 : ℤ) ≤ 1 / 3)
    (hmean : ∀ i, |(∫ ω, Δ ω i ∂μ) - κ ^ (-2 : ℤ) * m i| ≤ c_1 * κ ^ (-4 : ℤ))
    (hcov : ∀ i j, |(∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) ∂μ) -
        κ ^ (-2 : ℤ) * Sigma_mat i j| ≤ c_2 * κ ^ (-4 : ℤ))
    (hk3 : ∀ i j k, |∫ ω, (Δ ω i - ∫ ω', Δ ω' i ∂μ) * (Δ ω j - ∫ ω', Δ ω' j ∂μ) *
        (Δ ω k - ∫ ω', Δ ω' k ∂μ) ∂μ| ≤ c_3 * κ ^ (-4 : ℤ)) :
    let M_b (i : ι) := |m i| + c_1 * κ_0 ^ (-2 : ℤ)
    let S_b (i j : ι) := |Sigma_mat i j| + c_2 * κ_0 ^ (-2 : ℤ)
    let B_N : ℝ :=
      (M_4N / 24 + M_tailN / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g_N i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H_N i j| * (c_2 + M_b i * M_b j)) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_N i j k| *
        (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
          M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ)))
    let B_D : ℝ :=
      (M_4D / 24 + M_tailD / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g_D i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H_D i j| * (c_2 + M_b i * M_b j)) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_D i j k| *
        (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
          M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ)))
    let L_N := firstEulerOp m Sigma_mat g_N H_N
    let L_D := firstEulerOp m Sigma_mat g_D H_D
    let coeff := (L_N * D_0 - N_0 * L_D) / D_0 ^ 2
    let C_quot := (2 / d_0 ^ 3) *
      (d_0 * (B_N * D_0 + |N_0| * B_D) +
        |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)))
    (d_0 / 2 ≤ ∫ ω, D ω ∂μ) ∧
    (coeff =
      (∑ i : ι, m i * ((g_N i * D_0 - N_0 * g_D i) / D_0 ^ 2)) +
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * ((H_N i j * D_0 - N_0 * H_D i j) / D_0 ^ 2)) ∧
    (|(∫ ω, N ω ∂μ) / (∫ ω, D ω ∂μ) - N_0 / D_0 - κ ^ (-2 : ℤ) * coeff| ≤
      C_quot * κ ^ (-4 : ℤ)) := by
  dsimp only
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ0 hκ
  have hD0_pos : 0 < D_0 := lt_of_lt_of_le hd0 hD0
  have hED_floor : d_0 / 2 ≤ ∫ ω, D ω ∂μ :=
    jt_target_ball_denominator_floor μ D ρ hD_int hD_nn hρ_nn hρ_meas hρ8_int hρ4_int
      d_0 C_8 κ δ hd0 hC8 hκ_pos hδ hballD_floor h8 hsmall
  have hN_exp := jt_euler_observable_expectation_expansion μ N Δ ρ N_0 g_N H_N T_N m Sigma_mat
    κ κ_0 δ M_4N M_tailN C_8 c_1 c_2 c_3 hκ0 hκ hδ hM4N hMtN hC8 hc1 hc2 hc3
    hρ_nn hρ_meas hρ8_int hρ4_int hN_int hΔ_int hΔ2_int hΔ3_int herrN2 hballN hL2N h8 hmean hcov hk3
  have hD_exp := jt_euler_observable_expectation_expansion μ D Δ ρ D_0 g_D H_D T_D m Sigma_mat
    κ κ_0 δ M_4D M_tailD C_8 c_1 c_2 c_3 hκ0 hκ hδ hM4D hMtD hC8 hc1 hc2 hc3
    hρ_nn hρ_meas hρ8_int hρ4_int hD_int hΔ_int hΔ2_int hΔ3_int herrD2 hballD hL2D h8 hmean hcov hk3
  have hBN_nn : 0 ≤
      (M_4N / 24 + M_tailN / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g_N i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H_N i j| * (c_2 + (|m i| + c_1 * κ_0 ^ (-2 : ℤ)) *
        (|m j| + c_1 * κ_0 ^ (-2 : ℤ)))) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_N i j k| *
        (c_3 + (|m i| + c_1 * κ_0 ^ (-2 : ℤ)) * (|Sigma_mat j k| + c_2 * κ_0 ^ (-2 : ℤ)) +
          (|m j| + c_1 * κ_0 ^ (-2 : ℤ)) * (|Sigma_mat i k| + c_2 * κ_0 ^ (-2 : ℤ)) +
          (|m k| + c_1 * κ_0 ^ (-2 : ℤ)) * (|Sigma_mat i j| + c_2 * κ_0 ^ (-2 : ℤ)) +
          (|m i| + c_1 * κ_0 ^ (-2 : ℤ)) * (|m j| + c_1 * κ_0 ^ (-2 : ℤ)) *
            (|m k| + c_1 * κ_0 ^ (-2 : ℤ)) * κ_0 ^ (-2 : ℤ))) := by
    have hκ02_nn : 0 ≤ κ_0 ^ (-2 : ℤ) := zpow_nonneg hκ0.le (-2)
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) ?_
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) hc1
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (by positivity))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (by positivity))
  have hBD_nn : 0 ≤
      (M_4D / 24 + M_tailD / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g_D i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H_D i j| * (c_2 + (|m i| + c_1 * κ_0 ^ (-2 : ℤ)) *
        (|m j| + c_1 * κ_0 ^ (-2 : ℤ)))) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_D i j k| *
        (c_3 + (|m i| + c_1 * κ_0 ^ (-2 : ℤ)) * (|Sigma_mat j k| + c_2 * κ_0 ^ (-2 : ℤ)) +
          (|m j| + c_1 * κ_0 ^ (-2 : ℤ)) * (|Sigma_mat i k| + c_2 * κ_0 ^ (-2 : ℤ)) +
          (|m k| + c_1 * κ_0 ^ (-2 : ℤ)) * (|Sigma_mat i j| + c_2 * κ_0 ^ (-2 : ℤ)) +
          (|m i| + c_1 * κ_0 ^ (-2 : ℤ)) * (|m j| + c_1 * κ_0 ^ (-2 : ℤ)) *
            (|m k| + c_1 * κ_0 ^ (-2 : ℤ)) * κ_0 ^ (-2 : ℤ))) := by
    have hκ02_nn : 0 ≤ κ_0 ^ (-2 : ℤ) := zpow_nonneg hκ0.le (-2)
    refine add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) ?_
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) hc1
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (by positivity))
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (by positivity))
  have hquot := jt_quotient_euler_identity_and_uniform_remainder
    (∫ ω, N ω ∂μ) (∫ ω, D ω ∂μ) N_0 D_0
    (firstEulerOp m Sigma_mat g_N H_N) (firstEulerOp m Sigma_mat g_D H_D)
    _ _ d_0 κ κ_0 hd0 hD0 hED_floor hκ0 hκ hBN_nn hBD_nn hN_exp hD_exp
  have hsplit := jt_first_euler_coeff_mean_cov_split N_0 D_0 hD0_pos.ne' m Sigma_mat g_N g_D H_N H_D
  exact ⟨hED_floor, hsplit, hquot.2⟩

/-- Directional `C^4` Taylor-to-ball bridge wiring `jt_taylor3_remainder_bound` directly to
`cubicTaylorPoly`: if along the ray `s ∈ [0, 1]` from `r = 1` to `1 + Δ ω` the observable `ψ ω`
is realized by `h ω 1 = ψ ω` with 4 derivatives `(h1 ω, h2 ω, h3 ω, h4 ω)` matching the Taylor
jet `(ψ_0, g, H, T_3)` at `s = 0` and uniform 4th-derivative bound `|h4 ω s| ≤ M_4 * ρ ω ^ 4`
whenever `ρ ω ≤ δ`, then `|ψ ω - cubicTaylorPoly ψ_0 g H T_3 (Δ ω)| ≤ (M_4 / 24) * ρ ω ^ 4`
on `{ρ ω ≤ δ}`. -/
theorem jt_directional_taylor3_ball_bound
    {Ω ι : Type*} [Fintype ι]
    (ψ : Ω → ℝ) (Δ : Ω → ι → ℝ) (ρ : Ω → ℝ)
    (ψ_0 : ℝ) (g : ι → ℝ) (H : ι → ι → ℝ) (T_3 : ι → ι → ι → ℝ)
    (δ M_4 : ℝ) (hM4 : 0 ≤ M_4)
    (h h1 h2 h3 h4 : Ω → ℝ → ℝ)
    (h_end : ∀ ω, ρ ω ≤ δ → h ω 1 = ψ ω)
    (h_0 : ∀ ω, ρ ω ≤ δ → h ω 0 = ψ_0)
    (h_1 : ∀ ω, ρ ω ≤ δ → h1 ω 0 = ∑ i : ι, g i * Δ ω i)
    (h_2 : ∀ ω, ρ ω ≤ δ → h2 ω 0 = ∑ i : ι, ∑ j : ι, H i j * (Δ ω i * Δ ω j))
    (h_3 : ∀ ω, ρ ω ≤ δ → h3 ω 0 = ∑ i : ι, ∑ j : ι, ∑ k : ι, T_3 i j k * (Δ ω i * Δ ω j * Δ ω k))
    (hd1 : ∀ ω, ρ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h ω) (h1 ω s) s)
    (hd2 : ∀ ω, ρ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h1 ω) (h2 ω s) s)
    (hd3 : ∀ ω, ρ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h2 ω) (h3 ω s) s)
    (hd4 : ∀ ω, ρ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h3 ω) (h4 ω s) s)
    (hcont4 : ∀ ω, ρ ω ≤ δ → ContinuousOn (h4 ω) (Set.Icc (0 : ℝ) 1))
    (hbound4 : ∀ ω, ρ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, |h4 ω s| ≤ M_4 * ρ ω ^ 4) :
    ∀ ω, ρ ω ≤ δ → |ψ ω - cubicTaylorPoly ψ_0 g H T_3 (Δ ω)| ≤ (M_4 / 24) * ρ ω ^ 4 := by
  intro ω hω
  have hMρ : 0 ≤ M_4 * ρ ω ^ 4 := mul_nonneg hM4 (by positivity)
  have ht := jt_taylor3_remainder_bound (h ω) (h1 ω) (h2 ω) (h3 ω) (h4 ω) (M_4 * ρ ω ^ 4) hMρ
    (hd1 ω hω) (hd2 ω hω) (hd3 ω hω) (hd4 ω hω) (hcont4 ω hω) (hbound4 ω hω)
  rw [h_end ω hω, h_0 ω hω, h_1 ω hω, h_2 ω hω, h_3 ω hω] at ht
  unfold cubicTaylorPoly
  have hrhs : (M_4 * ρ ω ^ 4) / 24 = (M_4 / 24) * ρ ω ^ 4 := by ring
  rwa [hrhs] at ht

/-- Uniform large-`κ` family return for `prop:replica` (v) (`app_o.tex:662-666`,
`JT_ACTUAL_FIRST_EULER_OWN_CONTINUUM_RETURN_v01.json:6`):
for ANY `κ`-indexed family of probability spaces `(Ω_κ, μ_κ)` with shared fluctuation vectors `Δ_κ`,
norms `ρ_κ`, observables `(N_κ, D_κ)`, and directional `C^4` paths `(hN_κ, ..., h4N_κ)` and
`(hD_κ, ..., h4D_κ)` satisfying the fixed `κ`-independent bounds for all `κ ≥ κ_0`,
the explicit finite threshold `κ_2 := max κ_0 (max 1 (3 * C_8 / δ ^ 8))` satisfies `κ_2 ≥ κ_0`,
automatically discharges the target-ball probability condition `(C_8 / δ^8) κ^{-8} ≤ 1/3`,
wires `jt_directional_taylor3_ball_bound` (hence `jt_taylor3_remainder_bound`) to derive both
sharp `M_4 / 24` remainder bounds, and establishes uniformly for ALL `κ ≥ κ_2`:
1. `d_0 / 2 ≤ ∫ D_κ ∂μ_κ`;
2. `coeff = mean_shift_part + covariance_part`;
3. `|(∫ N_κ ∂μ_κ) / (∫ D_κ ∂μ_κ) - N_0 / D_0 - κ^{-2} * coeff| ≤ C_quot * κ^{-4}`,
with `coeff` and `C_quot` strictly independent of `κ` and `μ_κ`. -/
theorem jt_eow_uniform_large_kappa_family_return
    {ι : Type*} [Fintype ι]
    (Ω : ℝ → Type*) [∀ κ, MeasurableSpace (Ω κ)]
    (μ : ∀ κ, Measure (Ω κ)) [∀ κ, IsProbabilityMeasure (μ κ)]
    (N D : ∀ κ, Ω κ → ℝ) (Δ : ∀ κ, Ω κ → ι → ℝ) (ρ : ∀ κ, Ω κ → ℝ)
    (N_0 D_0 d_0 : ℝ) (g_N g_D : ι → ℝ) (H_N H_D : ι → ι → ℝ) (T_N T_D : ι → ι → ι → ℝ)
    (m : ι → ℝ) (Sigma_mat : ι → ι → ℝ)
    (κ_0 δ M_4N M_4D M_tailN M_tailD C_8 c_1 c_2 c_3 : ℝ)
    (hκ0 : 0 < κ_0) (hd0 : 0 < d_0) (hD0 : d_0 ≤ D_0) (hδ : 0 < δ)
    (hM4N : 0 ≤ M_4N) (hM4D : 0 ≤ M_4D) (hMtN : 0 ≤ M_tailN) (hMtD : 0 ≤ M_tailD)
    (hC8 : 0 ≤ C_8) (hc1 : 0 ≤ c_1) (hc2 : 0 ≤ c_2) (hc3 : 0 ≤ c_3)
    (hN h1N h2N h3N h4N hD_ray h1D h2D h3D h4D : ∀ κ, Ω κ → ℝ → ℝ)
    (hN_end : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → hN κ ω 1 = N κ ω)
    (hN_0 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → hN κ ω 0 = N_0)
    (hN_1 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → h1N κ ω 0 = ∑ i : ι, g_N i * Δ κ ω i)
    (hN_2 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → h2N κ ω 0 = ∑ i : ι, ∑ j : ι, H_N i j * (Δ κ ω i * Δ κ ω j))
    (hN_3 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → h3N κ ω 0 = ∑ i : ι, ∑ j : ι, ∑ k : ι, T_N i j k * (Δ κ ω i * Δ κ ω j * Δ κ ω k))
    (hdN1 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (hN κ ω) (h1N κ ω s) s)
    (hdN2 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h1N κ ω) (h2N κ ω s) s)
    (hdN3 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h2N κ ω) (h3N κ ω s) s)
    (hdN4 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h3N κ ω) (h4N κ ω s) s)
    (hcontN4 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ContinuousOn (h4N κ ω) (Set.Icc (0 : ℝ) 1))
    (hboundN4 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, |h4N κ ω s| ≤ M_4N * ρ κ ω ^ 4)
    (hD_end : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → hD_ray κ ω 1 = D κ ω)
    (hD_0 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → hD_ray κ ω 0 = D_0)
    (hD_1 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → h1D κ ω 0 = ∑ i : ι, g_D i * Δ κ ω i)
    (hD_2 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → h2D κ ω 0 = ∑ i : ι, ∑ j : ι, H_D i j * (Δ κ ω i * Δ κ ω j))
    (hD_3 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → h3D κ ω 0 = ∑ i : ι, ∑ j : ι, ∑ k : ι, T_D i j k * (Δ κ ω i * Δ κ ω j * Δ κ ω k))
    (hdD1 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (hD_ray κ ω) (h1D κ ω s) s)
    (hdD2 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h1D κ ω) (h2D κ ω s) s)
    (hdD3 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h2D κ ω) (h3D κ ω s) s)
    (hdD4 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (h3D κ ω) (h4D κ ω s) s)
    (hcontD4 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ContinuousOn (h4D κ ω) (Set.Icc (0 : ℝ) 1))
    (hboundD4 : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → ∀ s ∈ Set.Icc (0 : ℝ) 1, |h4D κ ω s| ≤ M_4D * ρ κ ω ^ 4)
    (hρ_nn : ∀ κ, κ_0 ≤ κ → ∀ ω, 0 ≤ ρ κ ω)
    (hρ_meas : ∀ κ, κ_0 ≤ κ → Measurable (ρ κ))
    (hρ8_int : ∀ κ, κ_0 ≤ κ → Integrable (fun ω => ρ κ ω ^ 8) (μ κ))
    (hρ4_int : ∀ κ, κ_0 ≤ κ → Integrable (fun ω => ρ κ ω ^ 4) (μ κ))
    (hN_int : ∀ κ, κ_0 ≤ κ → Integrable (N κ) (μ κ))
    (hD_int : ∀ κ, κ_0 ≤ κ → Integrable (D κ) (μ κ))
    (hD_nn : ∀ κ, κ_0 ≤ κ → ∀ ω, 0 ≤ D κ ω)
    (hΔ_int : ∀ κ, κ_0 ≤ κ → ∀ i, Integrable (fun ω => Δ κ ω i) (μ κ))
    (hΔ2_int : ∀ κ, κ_0 ≤ κ → ∀ i j, Integrable (fun ω => Δ κ ω i * Δ κ ω j) (μ κ))
    (hΔ3_int : ∀ κ, κ_0 ≤ κ → ∀ i j k, Integrable (fun ω => Δ κ ω i * Δ κ ω j * Δ κ ω k) (μ κ))
    (herrN2 : ∀ κ, κ_0 ≤ κ → Integrable (fun ω => (N κ ω - cubicTaylorPoly N_0 g_N H_N T_N (Δ κ ω)) ^ 2) (μ κ))
    (herrD2 : ∀ κ, κ_0 ≤ κ → Integrable (fun ω => (D κ ω - cubicTaylorPoly D_0 g_D H_D T_D (Δ κ ω)) ^ 2) (μ κ))
    (hballD_floor : ∀ κ, κ_0 ≤ κ → ∀ ω, ρ κ ω ≤ δ → (3 / 4 : ℝ) * d_0 ≤ D κ ω)
    (hL2N : ∀ κ, κ_0 ≤ κ → ∫ ω, (N κ ω - cubicTaylorPoly N_0 g_N H_N T_N (Δ κ ω)) ^ 2 ∂(μ κ) ≤ M_tailN ^ 2)
    (hL2D : ∀ κ, κ_0 ≤ κ → ∫ ω, (D κ ω - cubicTaylorPoly D_0 g_D H_D T_D (Δ κ ω)) ^ 2 ∂(μ κ) ≤ M_tailD ^ 2)
    (h8 : ∀ κ, κ_0 ≤ κ → ∫ ω, ρ κ ω ^ 8 ∂(μ κ) ≤ C_8 * κ ^ (-8 : ℤ))
    (hmean : ∀ κ, κ_0 ≤ κ → ∀ i, |(∫ ω, Δ κ ω i ∂(μ κ)) - κ ^ (-2 : ℤ) * m i| ≤ c_1 * κ ^ (-4 : ℤ))
    (hcov : ∀ κ, κ_0 ≤ κ → ∀ i j, |(∫ ω, (Δ κ ω i - ∫ ω', Δ κ ω' i ∂(μ κ)) *
        (Δ κ ω j - ∫ ω', Δ κ ω' j ∂(μ κ)) ∂(μ κ)) - κ ^ (-2 : ℤ) * Sigma_mat i j| ≤ c_2 * κ ^ (-4 : ℤ))
    (hk3 : ∀ κ, κ_0 ≤ κ → ∀ i j k, |∫ ω, (Δ κ ω i - ∫ ω', Δ κ ω' i ∂(μ κ)) *
        (Δ κ ω j - ∫ ω', Δ κ ω' j ∂(μ κ)) *
        (Δ κ ω k - ∫ ω', Δ κ ω' k ∂(μ κ)) ∂(μ κ)| ≤ c_3 * κ ^ (-4 : ℤ)) :
    let M_b (i : ι) := |m i| + c_1 * κ_0 ^ (-2 : ℤ)
    let S_b (i j : ι) := |Sigma_mat i j| + c_2 * κ_0 ^ (-2 : ℤ)
    let B_N : ℝ :=
      (M_4N / 24 + M_tailN / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g_N i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H_N i j| * (c_2 + M_b i * M_b j)) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_N i j k| *
        (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
          M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ)))
    let B_D : ℝ :=
      (M_4D / 24 + M_tailD / δ ^ 4) * Real.sqrt C_8 +
      (∑ i : ι, |g_D i| * c_1) +
      (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, |H_D i j| * (c_2 + M_b i * M_b j)) +
      (1 / 6 : ℝ) * (∑ i : ι, ∑ j : ι, ∑ k : ι, |T_D i j k| *
        (c_3 + M_b i * S_b j k + M_b j * S_b i k + M_b k * S_b i j +
          M_b i * M_b j * M_b k * κ_0 ^ (-2 : ℤ)))
    let L_N := firstEulerOp m Sigma_mat g_N H_N
    let L_D := firstEulerOp m Sigma_mat g_D H_D
    let coeff := (L_N * D_0 - N_0 * L_D) / D_0 ^ 2
    let C_quot := (2 / d_0 ^ 3) *
      (d_0 * (B_N * D_0 + |N_0| * B_D) +
        |L_N * D_0 - N_0 * L_D| * (|L_D| + B_D * κ_0 ^ (-2 : ℤ)))
    let κ_2 := max κ_0 (max 1 (3 * C_8 / δ ^ 8))
    κ_0 ≤ κ_2 ∧
    ∀ κ, κ_2 ≤ κ →
      (d_0 / 2 ≤ ∫ ω, D κ ω ∂(μ κ)) ∧
      (coeff =
        (∑ i : ι, m i * ((g_N i * D_0 - N_0 * g_D i) / D_0 ^ 2)) +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Sigma_mat i j * ((H_N i j * D_0 - N_0 * H_D i j) / D_0 ^ 2)) ∧
      (|(∫ ω, N κ ω ∂(μ κ)) / (∫ ω, D κ ω ∂(μ κ)) - N_0 / D_0 - κ ^ (-2 : ℤ) * coeff| ≤
        C_quot * κ ^ (-4 : ℤ)) := by
  dsimp only
  set κ_2 := max κ_0 (max 1 (3 * C_8 / δ ^ 8))
  refine ⟨le_max_left _ _, fun κ hκ2 => ?_⟩
  have hκ : κ_0 ≤ κ := (le_max_left _ _).trans hκ2
  have hκ1 : 1 ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ2
  have hκC : 3 * C_8 / δ ^ 8 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ2
  have hκ_pos : 0 < κ := by linarith
  have hsmall : (C_8 / δ ^ 8) * κ ^ (-8 : ℤ) ≤ 1 / 3 := by
    have hpow : κ ≤ κ ^ (8 : ℕ) := by
      have := pow_le_pow_right₀ hκ1 (by decide : 1 ≤ 8)
      simpa only [pow_one] using this
    have hκ8_pos : 0 < κ ^ (8 : ℕ) := pow_pos hκ_pos 8
    have h1 : 3 * (C_8 / δ ^ 8) ≤ κ ^ (8 : ℕ) := by
      have : 3 * (C_8 / δ ^ 8) = 3 * C_8 / δ ^ 8 := by ring
      linarith
    rw [zpow_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ hκ8_pos).mpr (by linarith)
  have hballN : ∀ ω, ρ κ ω ≤ δ → |N κ ω - cubicTaylorPoly N_0 g_N H_N T_N (Δ κ ω)| ≤ (M_4N / 24) * ρ κ ω ^ 4 :=
    jt_directional_taylor3_ball_bound (N κ) (Δ κ) (ρ κ) N_0 g_N H_N T_N δ M_4N hM4N
      (hN κ) (h1N κ) (h2N κ) (h3N κ) (h4N κ)
      (hN_end κ hκ) (hN_0 κ hκ) (hN_1 κ hκ) (hN_2 κ hκ) (hN_3 κ hκ)
      (hdN1 κ hκ) (hdN2 κ hκ) (hdN3 κ hκ) (hdN4 κ hκ) (hcontN4 κ hκ) (hboundN4 κ hκ)
  have hballD : ∀ ω, ρ κ ω ≤ δ → |D κ ω - cubicTaylorPoly D_0 g_D H_D T_D (Δ κ ω)| ≤ (M_4D / 24) * ρ κ ω ^ 4 :=
    jt_directional_taylor3_ball_bound (D κ) (Δ κ) (ρ κ) D_0 g_D H_D T_D δ M_4D hM4D
      (hD_ray κ) (h1D κ) (h2D κ) (h3D κ) (h4D κ)
      (hD_end κ hκ) (hD_0 κ hκ) (hD_1 κ hκ) (hD_2 κ hκ) (hD_3 κ hκ)
      (hdD1 κ hκ) (hdD2 κ hκ) (hdD3 κ hκ) (hdD4 κ hκ) (hcontD4 κ hκ) (hboundD4 κ hκ)
  exact jt_eow_normalized_observable_first_euler_return (μ κ) (N κ) (D κ) (Δ κ) (ρ κ)
    N_0 D_0 g_N g_D H_N H_D T_N T_D m Sigma_mat
    d_0 κ κ_0 δ M_4N M_4D M_tailN M_tailD C_8 c_1 c_2 c_3
    hd0 hD0 hκ0 hκ hδ hM4N hM4D hMtN hMtD hC8 hc1 hc2 hc3
    (hρ_nn κ hκ) (hρ_meas κ hκ) (hρ8_int κ hκ) (hρ4_int κ hκ)
    (hN_int κ hκ) (hD_int κ hκ) (hD_nn κ hκ)
    (hΔ_int κ hκ) (hΔ2_int κ hκ) (hΔ3_int κ hκ)
    (herrN2 κ hκ) (herrD2 κ hκ) hballN hballD
    (hballD_floor κ hκ) (hL2N κ hκ) (hL2D κ hκ) (h8 κ hκ) hsmall
    (hmean κ hκ) (hcov κ hκ) (hk3 κ hκ)

#print axioms jt_taylor3_remainder_bound
#print axioms jt_directional_taylor3_ball_bound
#print axioms jt_second_moment_from_cov_mean
#print axioms jt_third_moment_from_cumulant
#print axioms jt_moment_scaling_from_cumulants
#print axioms jt_eighth_moment_markov_and_fourth
#print axioms jt_l2_eighth_moment_tail_bound
#print axioms jt_euler_observable_expectation_expansion
#print axioms jt_target_ball_denominator_floor
#print axioms jt_expansion_denominator_floor
#print axioms jt_quotient_euler_identity_and_uniform_remainder
#print axioms jt_first_euler_coeff_mean_cov_split
#print axioms jt_eow_normalized_observable_first_euler_return
#print axioms jt_eow_uniform_large_kappa_family_return

end SixBirdsBH.Replica.Gravitational.JtEowEulerQuotient
