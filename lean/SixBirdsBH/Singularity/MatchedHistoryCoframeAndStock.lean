import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import SixBirdsBH.Singularity.MatchedHistoryAssembly

/-!
# Full 4D AL.1–AL.2 Coframe Budget, Frozen Weyl Stock Lapse, `ℓ = 1` Stock Operator,
and Rank 7b Blend, Retirement Taper, & Overlap Controls (`prop:source`, `thm:history`)

Kernel-checked Lean 4 mechanization of the remaining exact derivations behind
`verify_material_coframe_return`, `verify_stock_lapse`, `verify_stock_operator`,
`verify_rank_7_blend`, and `verify_gap_finite_strip_overlap`:

1. **Full 4D AL.1–AL.2 Nonspherical Coframe Budget & Kinetic Positivity:**
   - Constructs `alGeometry`, `alOriginal = alGeometry - known`, `alAngularTrace`,
     trace-free `alAnisotropy`, both mixed rows `alMixed`, `alPGamma`, `alRadialScale`,
     `alFrameScale`, and `alNormalizedBlock = frame_scale * (original + P_γ • g_null) * frame_scale`
     from arbitrary `X > 0, Z > 0`, `γ ∈ [0, 1]`, `Ric_KN, Ric_angular : ℝ`, and arbitrary
     symmetric `4×4` `known`.
   - Proves `Tr(alAnisotropy) = 0`, exact `2×2` block decomposition with both mixed rows and
     anisotropic angular block retained, exact eigenvalues `1 ∓ γ/2`, exact inverse-cost eigenvalues
     `(1 ∓ γ) / (1 ∓ γ/2) ≥ 0` and PSD form `2 I - R⁻¹ ≥ 0`, exact Schur cost
     `2 ‖radial_scale * mixed * y‖² = 2 ((m0 · y)² / X + (m1 · y)² / Z)` for every `y : Fin 2 → ℝ`,
     full `4×4` strict kinetic positivity `vᵀ block v > 0` for all `v ≠ 0` under the angular Schur
     reserve, and a sharp negative control showing failure when the Schur reserve is violated.
2. **Complete Frozen Weyl Stock Lapse:**
   - Proves via `HasDerivAt`: `seedLapse' / seedLapse = a_s s^(-2 - k)`,
     `radius' = 1 + x + 2 y > 0`, exact fixed-label Weyl slope formula and strict positivity on
     the entire valid branch `x, y ≥ 0, x + y < 1`.
   - Proves post-pulse Weyl primitives `c_post, d_post ≤ 0` (`c' = -M_0, d'' = -2 M_0 - ν`),
     sublinear freeze majorant `elapsed_frozen ≤ (q_∞ + |offset|) r^α`, exact 5-monomial radial
     expansion, and uniform `r^(-1 - β)` decay for all `0 < β < 1, r ≥ 1`.
   - Proves `q ∈ [0, 1/2] ⇒ (1 - q)³ ≥ 1 - 3 q`, the `18 q / r` Weyl correction bound, the full
     uniform remainder bound `|slope - a_s r^(-2 - k)| ≤ (5 a_s + 18) W r^(-2 - β)` (wiring
     directly into `MatchedHistoryAssembly.matched_stock_collar_positive_ricci_and_early_schedule`),
     radial FTC normalization `d/dr exp(-∫_r^∞ f_+) / exp(-∫_r^∞ f_+) = f_+(r)` for continuous
     integrable `f_+`, and shielded collar radial jets (`actual = B_plus, actual' = B_plus'`).
3. **Exact `ℓ = 1` Stock Operator Reduction:**
   - Proves via `HasDerivAt` and `deriv` that for twice-differentiable `r(x) ≠ 0` and `ψ(x)`,
     `r * (r⁻² ∂_x (r² ∂_x (ψ / r))) = ψ'' - (r'' / r) ψ`, yielding exact
     `reduced - ψ_tt = H_stock ψ` with angular eigenvalue `-2` and conformal curvature
     `B² C (2 / r² + M² R_g0 / 6)`.
4. **Complete Rank 7b Blend, Envelopes, Retirement Taper & Overlaps:**
   - Proves smooth blend `HasDerivAt` formula and exact `C¹` endpoint jets at `-U / 4` and
     `-U / 8`, exact Lebesgue improper integrals `∫_{-∞}^{-U/4} ε/u² = 4 ε / U` and
     `∫_{-∞}^{-U/8} ε/u² = 8 ε / U`, amplitude envelope `8 ε / U + (ε / U²)(t + U / 8)` and
     `Filter.Tendsto` to `0` as `U → +∞`.
   - Proves strict positivity of first and second derivatives of `ε / u²` on `u < 0`, exact `C¹`
     envelope coefficients `(64, 1024, 504)` and uniform derivative bound
     `(1024 + 504 C_φ) ε / U³`, and strict left-endpoint ordering.
   - Proves retirement taper `q(u) = (1 + E((u - t) / L))^(-σ)` exact `HasDerivAt` formulas and
     uniform majorants `(σ/L, (σ(σ+1) + σ C_φ)/L², σ²/L², c σ/L)`, `λ` derivative budget
     `(1 + C_φ) c + c²`, FTC total variation `2 (1 - λ_*) + 1 - q_final < 2 · envelope + 1`,
     open overlap margin `5 / 4`, and strict gap-finite-strip overlap `7 R_I^α / 4 > 2 U_0` with
     exact equality failure control.
5. **Master Return Theorem:**
   - Bundles all four components and wires the derived frozen Weyl slope bound directly into
     `SixBirdsBH.Singularity.MatchedHistory.matched_stock_collar_positive_ricci_and_early_schedule`.
-/

noncomputable section

open scoped BigOperators Matrix
open SixBirdsBH.Singularity.MatchedHistory

namespace SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock

/-! ### Section 1: Full 4D AL.1–AL.2 Nonspherical Coframe Budget & Kinetic Positivity -/

/-- AL.1–AL.2 background geometry matrix in the 4D physical null frame. -/
def alGeometry (X Z Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![X + known 0 0, Ric_KN, 0, 0;
     Ric_KN, Z + known 1 1, 0, 0;
     0, 0, Ric_angular, 0;
     0, 0, 0, Ric_angular]

/-- Residual `original = geometry - known`. -/
def alOriginal (X Z Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  alGeometry X Z Ric_KN Ric_angular known - known

/-- Angular trace `known 2 2 + known 3 3` charged once in AL.2. -/
def alAngularTrace (known : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  known 2 2 + known 3 3

/-- Trace-free `2×2` angular anisotropy `known[2:, 2:] - (angular_trace / 2) • I_2`. -/
def alAnisotropy (known : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![known 2 2 - alAngularTrace known / 2, known 2 3;
     known 3 2, known 3 3 - alAngularTrace known / 2]

/-- Both mixed radial-angular rows `original[:2, 2:]`. -/
def alMixed (X Z Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let orig := alOriginal X Z Ric_KN Ric_angular known
  !![orig 0 2, orig 0 3;
     orig 1 2, orig 1 3]

/-- Potential `P_γ = original 0 1 + γ * √(X * Z) / 2`. -/
def alPGamma (X Z γ Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  alOriginal X Z Ric_KN Ric_angular known 0 1 + γ * Real.sqrt (X * Z) / 2

/-- Radial scaling matrix `diag(1 / √X, 1 / √Z)`. -/
def alRadialScale (X Z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / Real.sqrt X, 1 / Real.sqrt Z]

/-- Full 4D frame scaling matrix `diag(1 / √X, 1 / √Z, 1, 1)`. -/
def alFrameScale (X Z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1 / Real.sqrt X, 1 / Real.sqrt Z, 1, 1]

/-- Normalized `4×4` coframe kinetic block `frame_scale * (original + P_γ • g_null) * frame_scale`. -/
def alNormalizedBlock (X Z γ Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  alFrameScale X Z *
    (alOriginal X Z Ric_KN Ric_angular known +
      alPGamma X Z γ Ric_KN Ric_angular known • nullMetric4D) *
    alFrameScale X Z

/-- Combined AL.2 angular pressure `Ric_angular + Ric_KN - known 0 1 - angular_trace / 2 + γ √(XZ) / 2`. -/
def alPressure (X Z γ Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Ric_angular + Ric_KN - known 0 1 - alAngularTrace known / 2 + γ * Real.sqrt (X * Z) / 2

/-- Combined `2×2` anisotropic angular block `pressure • I_2 - anisotropy`. -/
def alAngularBlock (X Z γ Ric_KN Ric_angular : ℝ) (known : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  alPressure X Z γ Ric_KN Ric_angular known • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alAnisotropy known

/-- Theorem 1a (Full 4D AL.1–AL.2 nonspherical coframe budget & kinetic positivity):
Starting from arbitrary `X > 0, Z > 0`, `γ ∈ [0, 1]`, `Ric_KN, Ric_angular : ℝ`, and arbitrary
symmetric `4×4` `known` (`knownᵀ = known`), proves:
1. `Tr(alAnisotropy known) = 0`;
2. Exact `2×2` block decomposition of `alNormalizedBlock`: top-left `= alRadialBlock γ`,
   top-right `= alRadialScale X Z * alMixed`, bottom-right `= alAngularBlock`, and symmetry;
3. Exact radial eigenvalues `1 ∓ γ/2`, radial floor `wᵀ R w ≥ (1/2) ‖w‖²`, exact inverse-cost
   eigenvalues `(1 ∓ γ) / (1 ∓ γ/2) ≥ 0`, and PSD bound `zᵀ (2 I - R⁻¹) z ≥ 0`;
4. Exact Schur cost `2 ‖radial_scale * mixed * y‖² = 2 ((m0 · y)² / X + (m1 · y)² / Z)` for every
   `y : Fin 2 → ℝ`;
5. Full `4×4` quadratic-form strict positivity `vᵀ block v > 0` for EVERY `v ≠ 0` whenever the
   anisotropic angular block dominates the Schur cost `2 ((m0 · y)² / X + (m1 · y)² / Z)` on every
   `y ≠ 0`. -/
theorem al_nonspherical_coframe_block_and_schur_positivity
    (X Z γ Ric_KN Ric_angular : ℝ)
    (known : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : 0 < X) (hZ : 0 < Z) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hknown : knownᵀ = known) :
    Matrix.trace (alAnisotropy known) = 0 ∧
    (alNormalizedBlock X Z γ Ric_KN Ric_angular known).submatrix
        (Fin.castAdd 2) (Fin.castAdd 2) = alRadialBlock γ ∧
    (alNormalizedBlock X Z γ Ric_KN Ric_angular known).submatrix
        (Fin.castAdd 2) (Fin.natAdd 2) =
      alRadialScale X Z * alMixed X Z Ric_KN Ric_angular known ∧
    (alNormalizedBlock X Z γ Ric_KN Ric_angular known).submatrix
        (Fin.natAdd 2) (Fin.natAdd 2) =
      alAngularBlock X Z γ Ric_KN Ric_angular known ∧
    (alNormalizedBlock X Z γ Ric_KN Ric_angular known)ᵀ =
      alNormalizedBlock X Z γ Ric_KN Ric_angular known ∧
    (alRadialBlock γ *ᵥ ![1, 1] = (1 - γ / 2) • ![1, 1] ∧
      alRadialBlock γ *ᵥ ![1, -1] = (1 + γ / 2) • ![1, -1] ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, 1] =
        ((1 - γ) / (1 - γ / 2)) • ![1, 1] ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, -1] =
        ((1 + γ) / (1 + γ / 2)) • ![1, -1] ∧
      0 ≤ (1 - γ) / (1 - γ / 2) ∧ 0 ≤ (1 + γ) / (1 + γ / 2)) ∧
    (∀ w : Fin 2 → ℝ,
      (1 / 2 : ℝ) * dotProduct w w ≤ dotProduct w (alRadialBlock γ *ᵥ w)) ∧
    (∀ z : Fin 2 → ℝ,
      0 ≤ dotProduct z (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ z)) ∧
    (∀ y : Fin 2 → ℝ,
      let mixed := alMixed X Z Ric_KN Ric_angular known
      let m0 : Fin 2 → ℝ := fun j => mixed 0 j
      let m1 : Fin 2 → ℝ := fun j => mixed 1 j
      let nr := alRadialScale X Z *ᵥ (mixed *ᵥ y)
      2 * dotProduct nr nr = 2 * ((dotProduct m0 y) ^ 2 / X + (dotProduct m1 y) ^ 2 / Z)) ∧
    ((∀ y : Fin 2 → ℝ, y ≠ 0 →
        let mixed := alMixed X Z Ric_KN Ric_angular known
        let m0 : Fin 2 → ℝ := fun j => mixed 0 j
        let m1 : Fin 2 → ℝ := fun j => mixed 1 j
        2 * ((dotProduct m0 y) ^ 2 / X + (dotProduct m1 y) ^ 2 / Z) <
          dotProduct y (alAngularBlock X Z γ Ric_KN Ric_angular known *ᵥ y)) →
      ∀ v : Fin 4 → ℝ, v ≠ 0 →
        0 < dotProduct v (alNormalizedBlock X Z γ Ric_KN Ric_angular known *ᵥ v)) := by
  have hsym : ∀ i j : Fin 4, known j i = known i j := fun i j => by
    have h := congrFun (congrFun hknown i) j
    simpa [Matrix.transpose_apply] using h
  have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hsqrtZ_pos : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ
  have hsqrtX_ne : Real.sqrt X ≠ 0 := ne_of_gt hsqrtX_pos
  have hsqrtZ_ne : Real.sqrt Z ≠ 0 := ne_of_gt hsqrtZ_pos
  have hsqrtXZ : Real.sqrt (X * Z) = Real.sqrt X * Real.sqrt Z := Real.sqrt_mul (le_of_lt hX) Z
  have hTrace : Matrix.trace (alAnisotropy known) = 0 := by
    simp [alAnisotropy, alAngularTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  have hdiag_mul : ∀ (d : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4),
      (Matrix.diagonal d * M * Matrix.diagonal d) i j = d i * M i j * d j := by
    intro d M i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hTL : (alNormalizedBlock X Z γ Ric_KN Ric_angular known).submatrix
      (Fin.castAdd 2) (Fin.castAdd 2) = alRadialBlock γ := by
    ext i j
    have h10 : known 1 0 = known 0 1 := hsym 0 1
    simp only [Matrix.submatrix_apply, alNormalizedBlock, alFrameScale, hdiag_mul]
    fin_cases i <;> fin_cases j
    · simp [alOriginal, alGeometry, alPGamma, nullMetric4D, alRadialBlock]
      field_simp [hsqrtX_ne]
      exact (Real.sq_sqrt (le_of_lt hX)).symm
    · simp [alOriginal, alGeometry, alPGamma, nullMetric4D, alRadialBlock, hsqrtXZ]
      field_simp [hsqrtX_ne, hsqrtZ_ne]
      ring
    · simp [alOriginal, alGeometry, alPGamma, nullMetric4D, alRadialBlock, h10, hsqrtXZ]
      field_simp [hsqrtX_ne, hsqrtZ_ne]
      ring
    · simp [alOriginal, alGeometry, alPGamma, nullMetric4D, alRadialBlock]
      field_simp [hsqrtZ_ne]
      exact (Real.sq_sqrt (le_of_lt hZ)).symm
  have hTR : (alNormalizedBlock X Z γ Ric_KN Ric_angular known).submatrix
      (Fin.castAdd 2) (Fin.natAdd 2) =
      alRadialScale X Z * alMixed X Z Ric_KN Ric_angular known := by
    ext i j
    simp only [Matrix.submatrix_apply, alNormalizedBlock, alFrameScale, hdiag_mul,
      alRadialScale, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.castAdd, Fin.natAdd, alOriginal, alGeometry, alPGamma, nullMetric4D, alMixed]
  have hBR : (alNormalizedBlock X Z γ Ric_KN Ric_angular known).submatrix
      (Fin.natAdd 2) (Fin.natAdd 2) =
      alAngularBlock X Z γ Ric_KN Ric_angular known := by
    ext i j
    simp only [Matrix.submatrix_apply, alNormalizedBlock, alFrameScale, hdiag_mul]
    fin_cases i <;> fin_cases j <;>
      (simp [Fin.natAdd, alOriginal, alGeometry, alPGamma, nullMetric4D, alAngularBlock,
        alPressure, alAngularTrace, alAnisotropy];
       try ring)
  have hBlockSym : (alNormalizedBlock X Z γ Ric_KN Ric_angular known)ᵀ =
      alNormalizedBlock X Z γ Ric_KN Ric_angular known := by
    have h10 : known 1 0 = known 0 1 := hsym 0 1
    have h20 : known 2 0 = known 0 2 := hsym 0 2
    have h30 : known 3 0 = known 0 3 := hsym 0 3
    have h21 : known 2 1 = known 1 2 := hsym 1 2
    have h31 : known 3 1 = known 1 3 := hsym 1 3
    have h32 : known 3 2 = known 2 3 := hsym 2 3
    ext i j
    simp only [Matrix.transpose_apply, alNormalizedBlock, alFrameScale, hdiag_mul]
    fin_cases i <;> fin_cases j <;>
      (simp [alOriginal, alGeometry, alPGamma, nullMetric4D, h10, h20, h30, h21, h31, h32];
       try ring)
  have hden_ne : 1 - γ ^ 2 / 4 ≠ 0 := by nlinarith
  have hden4 : 4 - γ ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - γ ≠ 0 := by linarith
  have h2p : 2 + γ ≠ 0 := by linarith
  have h1m_pos : 0 < 1 - γ / 2 := by linarith
  have h1p_pos : 0 < 1 + γ / 2 := by linarith
  have hEigP : alRadialBlock γ *ᵥ ![1, 1] = (1 - γ / 2) • ![1, 1] := by
    ext i; fin_cases i <;>
      (simp [alRadialBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hEigM : alRadialBlock γ *ᵥ ![1, -1] = (1 + γ / 2) • ![1, -1] := by
    ext i; fin_cases i <;>
      (simp [alRadialBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hCostP : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, 1] =
      ((1 - γ) / (1 - γ / 2)) • ![1, 1] := by
    ext i; fin_cases i <;>
      (simp [alRadialBlockInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
       field_simp [hden_ne, hden4, h2m, ne_of_gt h1m_pos]; ring)
  have hCostM : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, -1] =
      ((1 + γ) / (1 + γ / 2)) • ![1, -1] := by
    ext i; fin_cases i <;>
      (simp [alRadialBlockInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
       field_simp [hden_ne, hden4, h2p, ne_of_gt h1p_pos]; ring)
  have hCostP_nn : 0 ≤ (1 - γ) / (1 - γ / 2) := div_nonneg (by linarith) (le_of_lt h1m_pos)
  have hCostM_nn : 0 ≤ (1 + γ) / (1 + γ / 2) := div_nonneg (by linarith) (le_of_lt h1p_pos)
  have hRadFloor : ∀ w : Fin 2 → ℝ,
      (1 / 2 : ℝ) * dotProduct w w ≤ dotProduct w (alRadialBlock γ *ᵥ w) := by
    intro w
    have hdiff :
        dotProduct w (alRadialBlock γ *ᵥ w) - (1 / 2 : ℝ) * dotProduct w w =
          (1 / 2 : ℝ) * (1 - γ) * (w 0 ^ 2 + w 1 ^ 2) + (γ / 2) * (w 0 - w 1) ^ 2 := by
      simp [alRadialBlock, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - γ) * (w 0 ^ 2 + w 1 ^ 2) + (γ / 2) * (w 0 - w 1) ^ 2 := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - γ) * (w 0 ^ 2 + w 1 ^ 2) := by
        apply mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        positivity
      have h2 : 0 ≤ (γ / 2) * (w 0 - w 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    linarith
  have hInvCostPSD : ∀ z : Fin 2 → ℝ,
      0 ≤ dotProduct z (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ z) := by
    intro z
    have hdecomp :
        dotProduct z (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ z) =
          ((1 - γ) / (2 * (1 - γ / 2))) * (z 0 + z 1) ^ 2 +
          ((1 + γ) / (2 * (1 + γ / 2))) * (z 0 - z 1) ^ 2 := by
      simp [alRadialBlockInv, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      field_simp [hden_ne, hden4, h2m, h2p, ne_of_gt h1m_pos, ne_of_gt h1p_pos]
      ring
    rw [hdecomp]
    have h1 : 0 ≤ ((1 - γ) / (2 * (1 - γ / 2))) * (z 0 + z 1) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have h2 : 0 ≤ ((1 + γ) / (2 * (1 + γ / 2))) * (z 0 - z 1) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith
  have hSchurCost : ∀ y : Fin 2 → ℝ,
      let mixed := alMixed X Z Ric_KN Ric_angular known
      let m0 : Fin 2 → ℝ := fun j => mixed 0 j
      let m1 : Fin 2 → ℝ := fun j => mixed 1 j
      let nr := alRadialScale X Z *ᵥ (mixed *ᵥ y)
      2 * dotProduct nr nr = 2 * ((dotProduct m0 y) ^ 2 / X + (dotProduct m1 y) ^ 2 / Z) := by
    intro y
    dsimp only
    simp only [dotProduct, Fin.sum_univ_two]
    rw [alRadialScale, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq_div : ∀ a b : ℝ, b ≠ 0 → (1 / b * a) * (1 / b * a) = a ^ 2 / b ^ 2 := by
      intro a b hb; field_simp [hb]
    rw [hsq_div _ _ hsqrtX_ne, hsq_div _ _ hsqrtZ_ne,
      Real.sq_sqrt (le_of_lt hX), Real.sq_sqrt (le_of_lt hZ)]
  have hPosDef :
      (∀ y : Fin 2 → ℝ, y ≠ 0 →
        let mixed := alMixed X Z Ric_KN Ric_angular known
        let m0 : Fin 2 → ℝ := fun j => mixed 0 j
        let m1 : Fin 2 → ℝ := fun j => mixed 1 j
        2 * ((dotProduct m0 y) ^ 2 / X + (dotProduct m1 y) ^ 2 / Z) <
          dotProduct y (alAngularBlock X Z γ Ric_KN Ric_angular known *ᵥ y)) →
      ∀ v : Fin 4 → ℝ, v ≠ 0 →
        0 < dotProduct v (alNormalizedBlock X Z γ Ric_KN Ric_angular known *ᵥ v) := by
    intro hSchur v hv
    let u : Fin 2 → ℝ := fun i => v (Fin.castAdd 2 i)
    let y : Fin 2 → ℝ := fun i => v (Fin.natAdd 2 i)
    let R := alRadialBlock γ
    let Rinv := alRadialBlockInv γ
    let B := alRadialScale X Z * alMixed X Z Ric_KN Ric_angular known
    let A := alAngularBlock X Z γ Ric_KN Ric_angular known
    let M := alNormalizedBlock X Z γ Ric_KN Ric_angular known
    have hBL : M.submatrix (Fin.natAdd 2) (Fin.castAdd 2) = Bᵀ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
      have h1 : M (Fin.natAdd 2 i) (Fin.castAdd 2 j) = M (Fin.castAdd 2 j) (Fin.natAdd 2 i) := by
        have h := congrFun (congrFun hBlockSym (Fin.castAdd 2 j)) (Fin.natAdd 2 i)
        simpa [Matrix.transpose_apply] using h
      have h2 : M (Fin.castAdd 2 j) (Fin.natAdd 2 i) = B j i := congrFun (congrFun hTR j) i
      exact h1.trans h2
    have hQuadSplit :
        dotProduct v (M *ᵥ v) =
          dotProduct u (R *ᵥ u) + 2 * dotProduct u (B *ᵥ y) + dotProduct y (A *ᵥ y) := by
      have hM00 : M 0 0 = R 0 0 := congrFun (congrFun hTL 0) 0
      have hM01 : M 0 1 = R 0 1 := congrFun (congrFun hTL 0) 1
      have hM10 : M 1 0 = R 1 0 := congrFun (congrFun hTL 1) 0
      have hM11 : M 1 1 = R 1 1 := congrFun (congrFun hTL 1) 1
      have hM02 : M 0 2 = B 0 0 := congrFun (congrFun hTR 0) 0
      have hM03 : M 0 3 = B 0 1 := congrFun (congrFun hTR 0) 1
      have hM12 : M 1 2 = B 1 0 := congrFun (congrFun hTR 1) 0
      have hM13 : M 1 3 = B 1 1 := congrFun (congrFun hTR 1) 1
      have hM20 : M 2 0 = B 0 0 := congrFun (congrFun hBL 0) 0
      have hM21 : M 2 1 = B 1 0 := congrFun (congrFun hBL 0) 1
      have hM30 : M 3 0 = B 0 1 := congrFun (congrFun hBL 1) 0
      have hM31 : M 3 1 = B 1 1 := congrFun (congrFun hBL 1) 1
      have hM22 : M 2 2 = A 0 0 := congrFun (congrFun hBR 0) 0
      have hM23 : M 2 3 = A 0 1 := congrFun (congrFun hBR 0) 1
      have hM32 : M 3 2 = A 1 0 := congrFun (congrFun hBR 1) 0
      have hM33 : M 3 3 = A 1 1 := congrFun (congrFun hBR 1) 1
      simp only [u, y, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two,
        Fin.castAdd, Fin.natAdd, Fin.val_zero, Fin.val_one]
      change v 0 * (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 + M 0 3 * v 3) +
        v 1 * (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 + M 1 3 * v 3) +
        v 2 * (M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 + M 2 3 * v 3) +
        v 3 * (M 3 0 * v 0 + M 3 1 * v 1 + M 3 2 * v 2 + M 3 3 * v 3) =
        v 0 * (R 0 0 * v 0 + R 0 1 * v 1) + v 1 * (R 1 0 * v 0 + R 1 1 * v 1) +
        2 * (v 0 * (B 0 0 * v 2 + B 0 1 * v 3) + v 1 * (B 1 0 * v 2 + B 1 1 * v 3)) +
        (v 2 * (A 0 0 * v 2 + A 0 1 * v 3) + v 3 * (A 1 0 * v 2 + A 1 1 * v 3))
      rw [hM00, hM01, hM10, hM11, hM02, hM03, hM12, hM13, hM20, hM21, hM30, hM31,
        hM22, hM23, hM32, hM33]
      ring
    -- Complete the square using Rinv:
    let z : Fin 2 → ℝ := B *ᵥ y
    let w : Fin 2 → ℝ := u + Rinv *ᵥ z
    have hCompSq :
        dotProduct u (R *ᵥ u) + 2 * dotProduct u z =
          dotProduct w (R *ᵥ w) - dotProduct z (Rinv *ᵥ z) := by
      simp only [w, R, Rinv, alRadialBlock, alRadialBlockInv, dotProduct, Matrix.mulVec,
        Pi.add_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      field_simp [hden_ne, hden4]
      ring
    have hSchurIneq :
        dotProduct z (Rinv *ᵥ z) ≤ 2 * dotProduct z z := by
      have h := hInvCostPSD z
      have hlin :
          dotProduct z (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Rinv) *ᵥ z) =
            2 * dotProduct z z - dotProduct z (Rinv *ᵥ z) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      linarith
    have hzz_eq :
        2 * dotProduct z z =
          2 * ((dotProduct (fun j => alMixed X Z Ric_KN Ric_angular known 0 j) y) ^ 2 / X +
               (dotProduct (fun j => alMixed X Z Ric_KN Ric_angular known 1 j) y) ^ 2 / Z) := by
      have hz : z = alRadialScale X Z *ᵥ (alMixed X Z Ric_KN Ric_angular known *ᵥ y) := by
        simp [z, B, Matrix.mulVec_mulVec]
      rw [hz]
      exact hSchurCost y
    have hQuadLower :
        (1 / 2 : ℝ) * dotProduct w w +
          (dotProduct y (A *ᵥ y) - 2 * dotProduct z z) ≤ dotProduct v (M *ᵥ v) := by
      have hw := hRadFloor w
      linarith only [hQuadSplit, hCompSq, hSchurIneq, hw]
    by_cases hy : y = 0
    · have hu : u ≠ 0 := by
        intro hu0
        apply hv
        ext i
        fin_cases i
        · exact congrFun hu0 0
        · exact congrFun hu0 1
        · exact congrFun hy 0
        · exact congrFun hy 1
      have hz0 : z = 0 := by simp [z, hy]
      have hw_eq : w = u := by simp [w, hz0]
      have hu_pos : 0 < dotProduct u u := by
        have hsum : dotProduct u u = u 0 ^ 2 + u 1 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        rw [hsum]
        by_contra hle
        push_neg at hle
        have h0 : u 0 = 0 := sq_eq_zero_iff.mp (by linarith only [hle, sq_nonneg (u 0), sq_nonneg (u 1)])
        have h1 : u 1 = 0 := sq_eq_zero_iff.mp (by linarith only [hle, sq_nonneg (u 0), sq_nonneg (u 1)])
        apply hu
        ext i; fin_cases i <;> assumption
      have hyA : dotProduct y (A *ᵥ y) = 0 := by simp [hy]
      have hzz0 : dotProduct z z = 0 := by simp [hz0]
      rw [hw_eq, hyA, hzz0] at hQuadLower
      linarith only [hQuadLower, hu_pos]
    · have hAngPos : 0 < dotProduct y (A *ᵥ y) - 2 * dotProduct z z := by
        rw [hzz_eq]
        linarith only [hSchur y hy]
      have hw_nn : 0 ≤ (1 / 2 : ℝ) * dotProduct w w := by
        have hsum : dotProduct w w = w 0 ^ 2 + w 1 ^ 2 := by
          simp [dotProduct, Fin.sum_univ_two]; ring
        rw [hsum]; positivity
      linarith only [hQuadLower, hAngPos, hw_nn]
  exact ⟨hTrace, hTL, hTR, hBR, hBlockSym,
    ⟨hEigP, hEigM, hCostP, hCostM, hCostP_nn, hCostM_nn⟩,
    hRadFloor, hInvCostPSD, hSchurCost, hPosDef⟩

/-- Theorem 1b (Sharp negative control for AL.1–AL.2 Schur reserve):
At `γ = 1`, `X = Z = 1`, `Ric_KN = 0`, `Ric_angular = 0`, with explicit symmetric `known` carrying
nonzero mixed rows and nonzero trace-free anisotropy, the factor-2 Schur cost `4` is attained
sharply on `y = ![1, 0]`:
1. When the angular block value equals the Schur cost `4`, there exists nonzero `v` with
   `vᵀ block v = 0` (strict positivity fails at equality);
2. When the angular block value drops below the Schur cost (`3 < 4`), there exists nonzero `v`
   with `vᵀ block v = -1 < 0` (indefinite direction). -/
theorem al_nonspherical_coframe_schur_sharp_negative_control :
    let known_eq : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 0, -1, 0;
         0, 0, -1, 0;
        -1, -1, -7 / 2, 0;
         0, 0, 0, -5 / 2]
    let known_neg : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 0, -1, 0;
         0, 0, -1, 0;
        -1, -1, -5 / 2, 0;
         0, 0, 0, -3 / 2]
    (known_eqᵀ = known_eq ∧ known_negᵀ = known_neg) ∧
    (alAnisotropy known_eq ≠ 0 ∧ Matrix.trace (alAnisotropy known_eq) = 0) ∧
    (let y : Fin 2 → ℝ := ![1, 0]
     let v : Fin 4 → ℝ := ![-2, -2, 1, 0]
     v ≠ 0 ∧
     dotProduct y (alAngularBlock 1 1 1 0 0 known_eq *ᵥ y) = 4 ∧
     dotProduct v (alNormalizedBlock 1 1 1 0 0 known_eq *ᵥ v) = 0 ∧
     dotProduct y (alAngularBlock 1 1 1 0 0 known_neg *ᵥ y) = 3 ∧
     dotProduct v (alNormalizedBlock 1 1 1 0 0 known_neg *ᵥ v) = -1) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [alAnisotropy, alAngularTrace] at h00
    norm_num at h00
  · simp [alAnisotropy, alAngularTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  · intro hv0
    have h2 := congrFun hv0 2
    simp at h2
  · simp [alAngularBlock, alPressure, alAngularTrace, alAnisotropy, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
    norm_num
  · simp [alNormalizedBlock, alFrameScale, alOriginal, alGeometry, alPGamma, nullMetric4D,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  · simp [alAngularBlock, alPressure, alAngularTrace, alAnisotropy, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two]
    norm_num
  · simp [alNormalizedBlock, alFrameScale, alOriginal, alGeometry, alPGamma, nullMetric4D,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num

/-! ### Section 2: Complete Frozen Weyl Stock Lapse (`verify_stock_lapse`) -/

/-- Weyl conformal factor `ω(s) = 1 + c / s² + d / s³`. -/
def weylOmega (c d s : ℝ) : ℝ :=
  1 + c / s ^ 2 + d / s ^ 3

/-- Areal radius `r(s) = s * ω(s)` at fixed advanced label. -/
def weylRadius (c d s : ℝ) : ℝ :=
  s * weylOmega c d s

/-- Exact radial Jacobian `r_s = 1 - c / s² - 2 d / s³`. -/
def weylRadiusDeriv (c d s : ℝ) : ℝ :=
  1 - c / s ^ 2 - 2 * d / s ^ 3

/-- Stationary slow-tail seed lapse `exp(-a_s s^(-1 - k) / (1 + k))`. -/
def seedLapse (a_s k s : ℝ) : ℝ :=
  Real.exp (-a_s * s ^ (-1 - k) / (1 + k))

/-- Physical Weyl lapse `ω² * seedLapse / r_s`. -/
def weylLapse (a_s k c d s : ℝ) : ℝ :=
  (weylOmega c d s) ^ 2 * seedLapse a_s k s / weylRadiusDeriv c d s

/-- Exact fixed-label Weyl slope formula on the branch `c = -x s², d = -y s³`. -/
def weylFixedLabelSlope (a_s k s x y : ℝ) : ℝ :=
  (a_s * s ^ (-2 - k) + (4 * x + 6 * y) / (s * (1 - (x + y))) +
    (2 * x + 6 * y) / (s * (1 + x + 2 * y))) / (1 + x + 2 * y)

/-- Post-pulse Weyl primitive `c_post(e) = -c0 - M_0 e`. -/
def cPost (c0 M0 elapsed : ℝ) : ℝ :=
  -c0 - M0 * elapsed

/-- Post-pulse Weyl primitive `d_post(e) = -d0 - d1 e - (M_0 + ν / 2) e²`. -/
def dPost (d0 d1 M0 ν elapsed : ℝ) : ℝ :=
  -d0 - d1 * elapsed - (M0 + ν / 2) * elapsed ^ 2

/-- Sum of the five post-pulse majorant weights `∑ w`. -/
def weylMajorantWeightSum (c0 d0 d1 M0 ν lead : ℝ) : ℝ :=
  c0 + M0 * lead + d0 + d1 * lead + (M0 + ν / 2) * lead ^ 2

/-- Radial FTC-normalized frozen stock lapse `exp(-∫_r^∞ f_+(ρ) dρ)`. -/
def frozenStockLapse (f_plus : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-(∫ ρ in Set.Ioi r, f_plus ρ))

/-- Shielded collar retarded lapse `B_plus^(1 - (ζ_out + (1 - ζ_out) * release) * χ * loss)`. -/
def shieldedCollarLapse (B_plus ζ_out release χ loss : ℝ → ℝ) (r : ℝ) : ℝ :=
  (B_plus r) ^ (1 - (ζ_out r + (1 - ζ_out r) * release r) * χ r * loss r)

/-- Theorem 2a (Seed lapse, outer area Jacobian, and exact fixed-label Weyl slope via `HasDerivAt`):
For `s > 0`, `a_s > 0`, `k > 0`, `x ≥ 0`, `y ≥ 0`, `x + y < 1`, setting `c = -x * s^2`,
`d = -y * s^3`:
1. `HasDerivAt (seedLapse a_s k) (a_s * s^(-2 - k) * seedLapse a_s k s) s` and
   `seedLapse' / seedLapse = a_s * s^(-2 - k)`;
2. `HasDerivAt (weylRadius c d) (weylRadiusDeriv c d s) s`, with
   `weylRadiusDeriv c d s = 1 + x + 2 * y > 0`;
3. `HasDerivAt (weylLapse a_s k c d) L' s` where
   `L' / (weylLapse a_s k c d s * weylRadiusDeriv c d s) = weylFixedLabelSlope a_s k s x y > 0`. -/
theorem weyl_seed_and_fixed_label_slope
    (a_s k s x y : ℝ)
    (has : 0 < a_s) (hk : 0 < k) (hs : 0 < s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y < 1) :
    let c := -x * s ^ 2
    let d := -y * s ^ 3
    HasDerivAt (seedLapse a_s k) (a_s * s ^ (-2 - k) * seedLapse a_s k s) s ∧
    (a_s * s ^ (-2 - k) * seedLapse a_s k s) / seedLapse a_s k s = a_s * s ^ (-2 - k) ∧
    HasDerivAt (weylRadius c d) (weylRadiusDeriv c d s) s ∧
    weylRadiusDeriv c d s = 1 + x + 2 * y ∧
    0 < 1 + x + 2 * y ∧
    (∃ L' : ℝ,
      HasDerivAt (weylLapse a_s k c d) L' s ∧
      L' / (weylLapse a_s k c d s * weylRadiusDeriv c d s) = weylFixedLabelSlope a_s k s x y) ∧
    0 < weylFixedLabelSlope a_s k s x y := by
  intro c d
  have hs_ne : s ≠ 0 := ne_of_gt hs
  have h1k_ne : (1 : ℝ) + k ≠ 0 := by linarith
  have hseed_exp :
      HasDerivAt (fun u => -a_s * u ^ (-1 - k) / (1 + k)) (a_s * s ^ (-2 - k)) s := by
    have hpow : HasDerivAt (fun u : ℝ => u ^ (-1 - k)) ((-1 - k) * s ^ (-1 - k - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs_ne)
    have hmul := (hpow.const_mul (-a_s)).div_const (1 + k)
    convert hmul using 1
    have hexp : (-1 - k - 1 : ℝ) = -2 - k := by ring
    rw [hexp]
    field_simp [h1k_ne]
    ring
  have hseed : HasDerivAt (seedLapse a_s k) (a_s * s ^ (-2 - k) * seedLapse a_s k s) s := by
    unfold seedLapse
    have h := hseed_exp.exp
    convert h using 1
    ring
  have hseed_ratio :
      (a_s * s ^ (-2 - k) * seedLapse a_s k s) / seedLapse a_s k s = a_s * s ^ (-2 - k) := by
    have hpos : 0 < seedLapse a_s k s := Real.exp_pos _
    field_simp [ne_of_gt hpos]
  have hpow2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by
    simpa [pow_one] using (hasDerivAt_pow 2 s)
  have hpow3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * s ^ 2) s := by
    simpa using (hasDerivAt_pow 3 s)
  have homega : HasDerivAt (weylOmega c d) (-2 * c / s ^ 3 - 3 * d / s ^ 4) s := by
    unfold weylOmega
    have hc : HasDerivAt (fun u : ℝ => c / u ^ 2) (-(c * (2 * s)) / (s ^ 2) ^ 2) s := by
      have h := (hasDerivAt_const s c).div hpow2 (pow_ne_zero 2 hs_ne)
      simpa using h
    have hd : HasDerivAt (fun u : ℝ => d / u ^ 3) (-(d * (3 * s ^ 2)) / (s ^ 3) ^ 2) s := by
      have h := (hasDerivAt_const s d).div hpow3 (pow_ne_zero 3 hs_ne)
      simpa using h
    have hsum := ((hasDerivAt_const s (1 : ℝ)).add hc).add hd
    convert hsum using 1
    field_simp [hs_ne]
    ring
  have hrad : HasDerivAt (weylRadius c d) (weylRadiusDeriv c d s) s := by
    unfold weylRadius weylRadiusDeriv
    have h := (hasDerivAt_id s).mul homega
    convert h using 1
    dsimp only [id, weylOmega]
    field_simp [hs_ne]
    ring
  have hrad_val : weylRadiusDeriv c d s = 1 + x + 2 * y := by
    simp only [weylRadiusDeriv, c, d]
    field_simp [hs_ne]
    ring
  have hjac_pos : 0 < 1 + x + 2 * y := by linarith
  have hrad_dd : HasDerivAt (weylRadiusDeriv c d) (2 * c / s ^ 3 + 6 * d / s ^ 4) s := by
    unfold weylRadiusDeriv
    have hc : HasDerivAt (fun u : ℝ => c / u ^ 2) (-(c * (2 * s)) / (s ^ 2) ^ 2) s := by
      simpa using (hasDerivAt_const s c).div hpow2 (pow_ne_zero 2 hs_ne)
    have hd : HasDerivAt (fun u : ℝ => 2 * d / u ^ 3)
        (-((2 * d) * (3 * s ^ 2)) / (s ^ 3) ^ 2) s := by
      simpa using (hasDerivAt_const s (2 * d)).div hpow3 (pow_ne_zero 3 hs_ne)
    have hsum := ((hasDerivAt_const s (1 : ℝ)).sub hc).sub hd
    convert hsum using 1
    field_simp [hs_ne]
    ring
  have homega_val : weylOmega c d s = 1 - (x + y) := by
    simp only [weylOmega, c, d]
    field_simp [hs_ne]
    ring
  have homega_pos : 0 < weylOmega c d s := by linarith
  have hjac_ne : weylRadiusDeriv c d s ≠ 0 := by rw [hrad_val]; exact ne_of_gt hjac_pos
  have homega_sq : HasDerivAt (fun u => (weylOmega c d u) ^ 2)
      (2 * weylOmega c d s * (-2 * c / s ^ 3 - 3 * d / s ^ 4)) s := by
    have h := homega.pow 2
    convert h using 1
    ring
  have hnum : HasDerivAt (fun u => (weylOmega c d u) ^ 2 * seedLapse a_s k u)
      (2 * weylOmega c d s * (-2 * c / s ^ 3 - 3 * d / s ^ 4) * seedLapse a_s k s +
        (weylOmega c d s) ^ 2 * (a_s * s ^ (-2 - k) * seedLapse a_s k s)) s :=
    homega_sq.mul hseed
  have hweyl_deriv := hnum.div hrad_dd hjac_ne
  have hslope_eq :
      ((2 * weylOmega c d s * (-2 * c / s ^ 3 - 3 * d / s ^ 4) * seedLapse a_s k s +
          (weylOmega c d s) ^ 2 * (a_s * s ^ (-2 - k) * seedLapse a_s k s)) *
          weylRadiusDeriv c d s -
        (weylOmega c d s) ^ 2 * seedLapse a_s k s * (2 * c / s ^ 3 + 6 * d / s ^ 4)) /
        (weylRadiusDeriv c d s) ^ 2 /
        (weylLapse a_s k c d s * weylRadiusDeriv c d s) =
      weylFixedLabelSlope a_s k s x y := by
    have hseed_ne : seedLapse a_s k s ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1m_ne : 1 - (x + y) ≠ 0 := by linarith
    have hjac_ne' : 1 + x + 2 * y ≠ 0 := ne_of_gt hjac_pos
    unfold weylLapse weylFixedLabelSlope
    rw [homega_val, hrad_val]
    simp only [c, d]
    field_simp [hs_ne, hseed_ne, h1m_ne, hjac_ne']
    ring
  have hslope_pos : 0 < weylFixedLabelSlope a_s k s x y := by
    unfold weylFixedLabelSlope
    have h1 : 0 < a_s * s ^ (-2 - k) := mul_pos has (Real.rpow_pos_of_pos hs _)
    have h2 : 0 ≤ (4 * x + 6 * y) / (s * (1 - (x + y))) :=
      div_nonneg (by linarith) (mul_nonneg (le_of_lt hs) (by linarith))
    have h3 : 0 ≤ (2 * x + 6 * y) / (s * (1 + x + 2 * y)) :=
      div_nonneg (by linarith) (mul_nonneg (le_of_lt hs) (le_of_lt hjac_pos))
    exact div_pos (by linarith) hjac_pos
  exact ⟨hseed, hseed_ratio, hrad, hrad_val, hjac_pos, ⟨_, hweyl_deriv, hslope_eq⟩, hslope_pos⟩

/-- Theorem 2b (Post-pulse Weyl primitives, sublinear freeze majorant, exact 5-monomial expansion,
and uniform `r^(-1 - β)` decay across `0 < β < 1, r ≥ 1`):
1. `cPost' = -M_0`, `dPost'' = -(2 M_0 + ν)`, and `cPost ≤ 0, dPost ≤ 0`;
2. Sublinear freeze majorant: `offset + q_∞ * r^α ≤ (q_∞ + |offset|) * r^α` (`α = 1 - β`, `r ≥ 1`);
3. Exact 5-monomial expansion of `-cPost / r² - dPost / r³` at `elapsed = lead * r^α`;
4. Uniform `r^(-1 - β)` decay: every monomial exponent `≤ -1 - β` and the sum is bounded by
   `weylMajorantWeightSum c0 d0 d1 M0 ν lead * r^(-1 - β)`. -/
theorem weyl_post_pulse_primitives_and_sublinear_decay
    (c0 d0 d1 M0 ν q_infty offset elapsed r β : ℝ)
    (hc0 : 0 ≤ c0) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1)
    (hM0 : 0 < M0) (hν : 0 < ν) (hq : 0 < q_infty)
    (hel : 0 ≤ elapsed) (hr1 : 1 ≤ r) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let α := 1 - β
    let lead := q_infty + |offset|
    HasDerivAt (cPost c0 M0) (-M0) elapsed ∧
    HasDerivAt (dPost d0 d1 M0 ν) (-d1 - (2 * M0 + ν) * elapsed) elapsed ∧
    HasDerivAt (fun e => -d1 - (2 * M0 + ν) * e) (-(2 * M0 + ν)) elapsed ∧
    cPost c0 M0 elapsed ≤ 0 ∧
    dPost d0 d1 M0 ν elapsed ≤ 0 ∧
    offset + q_infty * r ^ α ≤ lead * r ^ α ∧
    (-cPost c0 M0 (lead * r ^ α) / r ^ 2 - dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 =
      c0 * r ^ (-2 : ℝ) + (M0 * lead) * r ^ (α - 2) + d0 * r ^ (-3 : ℝ) +
      (d1 * lead) * r ^ (α - 3) + ((M0 + ν / 2) * lead ^ 2) * r ^ (2 * α - 3)) ∧
    ((-2 : ℝ) ≤ -1 - β ∧ α - 2 ≤ -1 - β ∧ (-3 : ℝ) ≤ -1 - β ∧
      α - 3 ≤ -1 - β ∧ 2 * α - 3 ≤ -1 - β) ∧
    (-cPost c0 M0 (lead * r ^ α) / r ^ 2 - dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 ≤
      weylMajorantWeightSum c0 d0 d1 M0 ν lead * r ^ (-1 - β)) ∧
    (∀ s : ℝ, r ≤ s → elapsed ≤ lead * r ^ α →
      -cPost c0 M0 elapsed / s ^ 2 - dPost d0 d1 M0 ν elapsed / s ^ 3 ≤
        weylMajorantWeightSum c0 d0 d1 M0 ν lead * r ^ (-1 - β)) := by
  intro α lead
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hα_pos : 0 < α := by linarith
  have hlead_pos : 0 < lead := by
    have : 0 ≤ |offset| := abs_nonneg offset
    linarith
  have hc_deriv : HasDerivAt (cPost c0 M0) (-M0) elapsed := by
    unfold cPost
    have h := (hasDerivAt_const elapsed (-c0)).sub ((hasDerivAt_id elapsed).const_mul M0)
    convert h using 1
    ring
  have hd_deriv1 : HasDerivAt (dPost d0 d1 M0 ν) (-d1 - (2 * M0 + ν) * elapsed) elapsed := by
    unfold dPost
    have h1 := (hasDerivAt_const elapsed (-d0)).sub ((hasDerivAt_id elapsed).const_mul d1)
    have h2 : HasDerivAt (fun e : ℝ => (M0 + ν / 2) * e ^ 2) ((M0 + ν / 2) * (2 * elapsed)) elapsed := by
      simpa [pow_one] using (hasDerivAt_pow 2 elapsed).const_mul (M0 + ν / 2)
    have h := h1.sub h2
    convert h using 1
    ring
  have hd_deriv2 : HasDerivAt (fun e => -d1 - (2 * M0 + ν) * e) (-(2 * M0 + ν)) elapsed := by
    have h := (hasDerivAt_const elapsed (-d1)).sub ((hasDerivAt_id elapsed).const_mul (2 * M0 + ν))
    convert h using 1
    ring
  have hc_np : cPost c0 M0 elapsed ≤ 0 := by
    unfold cPost; nlinarith
  have hd_np : dPost d0 d1 M0 ν elapsed ≤ 0 := by
    unfold dPost
    have h1 : 0 ≤ (M0 + ν / 2) * elapsed ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hfreeze : offset + q_infty * r ^ α ≤ lead * r ^ α := by
    have hrα : 1 ≤ r ^ α := Real.one_le_rpow hr1 (le_of_lt hα_pos)
    have hoff : offset ≤ |offset| * r ^ α := by
      calc offset ≤ |offset| := le_abs_self offset
        _ = |offset| * 1 := (mul_one _).symm
        _ ≤ |offset| * r ^ α := mul_le_mul_of_nonneg_left hrα (abs_nonneg offset)
    dsimp only [lead]
    linarith
  have hexpand :
      -cPost c0 M0 (lead * r ^ α) / r ^ 2 - dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 =
      c0 * r ^ (-2 : ℝ) + (M0 * lead) * r ^ (α - 2) + d0 * r ^ (-3 : ℝ) +
      (d1 * lead) * r ^ (α - 3) + ((M0 + ν / 2) * lead ^ 2) * r ^ (2 * α - 3) := by
    have hrm2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hr_pos), Real.rpow_natCast]
    have hrm3 : r ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (le_of_lt hr_pos), Real.rpow_natCast]
    have hα2 : r ^ (α - 2) = r ^ α * (r ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos, hrm2]
    have hα3 : r ^ (α - 3) = r ^ α * (r ^ 3)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos, hrm3]
    have h2α3 : r ^ (2 * α - 3) = (r ^ α) ^ 2 * (r ^ 3)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hr_pos, hrm3, show (2 : ℝ) * α = α * 2 by ring,
        Real.rpow_mul (le_of_lt hr_pos), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hrm2, hrm3, hα2, hα3, h2α3]
    unfold cPost dPost
    field_simp [hr_ne]
    ring
  have hp1 : (-2 : ℝ) ≤ -1 - β := by linarith
  have hp2 : α - 2 ≤ -1 - β := by linarith
  have hp3 : (-3 : ℝ) ≤ -1 - β := by linarith
  have hp4 : α - 3 ≤ -1 - β := by linarith
  have hp5 : 2 * α - 3 ≤ -1 - β := by linarith
  have hdecay :
      -cPost c0 M0 (lead * r ^ α) / r ^ 2 - dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 ≤
      weylMajorantWeightSum c0 d0 d1 M0 ν lead * r ^ (-1 - β) := by
    rw [hexpand]
    have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hp1) hc0
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hp2)
      (mul_nonneg (le_of_lt hM0) (le_of_lt hlead_pos))
    have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hp3) hd0
    have h4 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hp4)
      (mul_nonneg hd1 (le_of_lt hlead_pos))
    have h5 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hp5)
      (mul_nonneg (show 0 ≤ M0 + ν / 2 by linarith) (sq_nonneg lead))
    unfold weylMajorantWeightSum
    linarith
  have houter_root : ∀ s : ℝ, r ≤ s → elapsed ≤ lead * r ^ α →
      -cPost c0 M0 elapsed / s ^ 2 - dPost d0 d1 M0 ν elapsed / s ^ 3 ≤
        weylMajorantWeightSum c0 d0 d1 M0 ν lead * r ^ (-1 - β) := by
    intro s hrs hel_le
    have hc_mono : -cPost c0 M0 elapsed ≤ -cPost c0 M0 (lead * r ^ α) := by
      unfold cPost
      have h := mul_le_mul_of_nonneg_left hel_le (le_of_lt hM0)
      linarith only [h]
    have hd_mono : -dPost d0 d1 M0 ν elapsed ≤ -dPost d0 d1 M0 ν (lead * r ^ α) := by
      unfold dPost
      have h1 : d1 * elapsed ≤ d1 * (lead * r ^ α) := mul_le_mul_of_nonneg_left hel_le hd1
      have hsq : elapsed ^ 2 ≤ (lead * r ^ α) ^ 2 := pow_le_pow_left₀ hel hel_le 2
      have h2 : (M0 + ν / 2) * elapsed ^ 2 ≤ (M0 + ν / 2) * (lead * r ^ α) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by linarith only [hM0, hν])
      linarith only [h1, h2]
    have hs2 : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hrs 2
    have hs3 : r ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (le_of_lt hr_pos) hrs 3
    have hc_div : -cPost c0 M0 elapsed / s ^ 2 ≤ -cPost c0 M0 (lead * r ^ α) / r ^ 2 := by
      calc -cPost c0 M0 elapsed / s ^ 2
          ≤ -cPost c0 M0 elapsed / r ^ 2 :=
            div_le_div_of_nonneg_left (by linarith only [hc_np]) (sq_pos_of_pos hr_pos) hs2
        _ ≤ -cPost c0 M0 (lead * r ^ α) / r ^ 2 :=
            div_le_div_of_nonneg_right hc_mono (sq_nonneg r)
    have hd_div : -dPost d0 d1 M0 ν elapsed / s ^ 3 ≤ -dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 := by
      calc -dPost d0 d1 M0 ν elapsed / s ^ 3
          ≤ -dPost d0 d1 M0 ν elapsed / r ^ 3 :=
            div_le_div_of_nonneg_left (by linarith only [hd_np]) (pow_pos hr_pos 3) hs3
        _ ≤ -dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 :=
            div_le_div_of_nonneg_right hd_mono (pow_nonneg (le_of_lt hr_pos) 3)
    have h1 : -cPost c0 M0 elapsed / s ^ 2 - dPost d0 d1 M0 ν elapsed / s ^ 3 =
        -cPost c0 M0 elapsed / s ^ 2 + (-dPost d0 d1 M0 ν elapsed) / s ^ 3 := by ring
    have h2 : -cPost c0 M0 (lead * r ^ α) / r ^ 2 - dPost d0 d1 M0 ν (lead * r ^ α) / r ^ 3 =
        -cPost c0 M0 (lead * r ^ α) / r ^ 2 + (-dPost d0 d1 M0 ν (lead * r ^ α)) / r ^ 3 := by ring
    linarith only [hc_div, hd_div, hdecay, h1, h2]
  exact ⟨hc_deriv, hd_deriv1, hd_deriv2, hc_np, hd_np, hfreeze, hexpand,
    ⟨hp1, hp2, hp3, hp4, hp5⟩, hdecay, houter_root⟩

/-- Theorem 2c (Uniform frozen Weyl slope remainder bound `|slope - a_s r^(-2 - k)| ≤ (5 a_s + 18) W r^(-2 - β)`):
For `x ≥ 0, y ≥ 0`, `q = x + y ≤ 1 / 2`, `s > 0`, `r = s * (1 - q) ≥ 1`, `a_s > 0`, `0 < β < 1`,
`0 < k < 1`, and `q ≤ W * r^(-1 - β)` (`W ≥ 0`):
1. `1 - 3 * q ≤ (1 - q) ^ 3`;
2. Exact Weyl-correction bound: `((4x + 6y)/(s(1 - q)) + (2x + 6y)/(s(1 + x + 2y))) / (1 + x + 2y) ≤ 18 * q / r`;
3. Normalized seed error bound: `0 ≤ 1 - (1 - q)^(2 + k) / (1 + x + 2y) ≤ 5 * q`;
4. Full uniform remainder bound:
   `|weylFixedLabelSlope a_s k s x y - a_s * r^(-2 - k)| ≤ (5 * a_s + 18) * W * r^(-2 - β)`;
5. Slope floor ready for `MatchedHistoryAssembly.matched_stock_collar_positive_ricci_and_early_schedule`:
   `a_s * r^(-2 - k) - ((5 * a_s + 18) * W) * r^(-2 - β) ≤ weylFixedLabelSlope a_s k s x y`,
   and for `k = β / 2`: `(2 + β) - (2 + β / 2) = β / 2` and `β / 2 < β`. -/
theorem weyl_frozen_slope_uniform_remainder_bound
    (a_s k β s x y W : ℝ)
    (has : 0 < a_s) (hk0 : 0 < k) (hk1 : k < 1)
    (hβ0 : 0 < β)
    (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq_half : x + y ≤ 1 / 2)
    (hr1 : 1 ≤ s * (1 - (x + y)))
    (hq_decay : x + y ≤ W * (s * (1 - (x + y))) ^ (-1 - β)) :
    let q := x + y
    let r := s * (1 - q)
    let J := 1 + x + 2 * y
    1 - 3 * q ≤ (1 - q) ^ 3 ∧
    (J - 1 ≤ 2 * q ∧ 4 * x + 6 * y ≤ 6 * q ∧ 2 * x + 6 * y ≤ 6 * q) ∧
    (((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J ≤ 18 * q / r) ∧
    (0 ≤ 1 - (1 - q) ^ (2 + k) / J ∧ 1 - (1 - q) ^ (2 + k) / J ≤ 5 * q) ∧
    |weylFixedLabelSlope a_s k s x y - a_s * r ^ (-2 - k)| ≤
      (5 * a_s + 18) * W * r ^ (-2 - β) ∧
    a_s * r ^ (-2 - k) - ((5 * a_s + 18) * W) * r ^ (-2 - β) ≤
      weylFixedLabelSlope a_s k s x y ∧
    ((2 + β) - (2 + β / 2) = β / 2 ∧ β / 2 < β) := by
  intro q r J
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have h1mq_le1 : 1 - q ≤ 1 := by linarith
  have hJ_ge1 : 1 ≤ J := by dsimp [J]; linarith
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one hJ_ge1
  have hJ_le : J ≤ 1 + 2 * q := by dsimp [J, q]; linarith
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hs_ge_r : r ≤ s := by
    dsimp [r]
    nlinarith
  have hcube : 1 - 3 * q ≤ (1 - q) ^ 3 := by
    have hdiff : (1 - q) ^ 3 - (1 - 3 * q) = q ^ 2 * (3 - q) := by ring
    have hnn : 0 ≤ q ^ 2 * (3 - q) := mul_nonneg (sq_nonneg q) (by linarith)
    linarith
  have hlin1 : J - 1 ≤ 2 * q := by dsimp [J, q]; linarith
  have hlin2 : 4 * x + 6 * y ≤ 6 * q := by dsimp [q]; linarith
  have hlin3 : 2 * x + 6 * y ≤ 6 * q := by dsimp [q]; linarith
  have hweyl_corr_nn :
      0 ≤ ((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J := by
    apply div_nonneg _ (le_of_lt hJ_pos)
    exact add_nonneg (div_nonneg (by linarith) (mul_nonneg (le_of_lt hs) (le_of_lt h1mq_pos)))
      (div_nonneg (by linarith) (mul_nonneg (le_of_lt hs) (le_of_lt hJ_pos)))
  have hweyl_corr :
      ((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J ≤ 18 * q / r := by
    have hterm1 : (4 * x + 6 * y) / (s * (1 - q)) ≤ 6 * q / r := by
      have : s * (1 - q) = r := rfl
      rw [this]
      exact div_le_div_of_nonneg_right hlin2 (le_of_lt hr_pos)
    have hterm2 : (2 * x + 6 * y) / (s * J) ≤ 6 * q / r := by
      have hsJ : r ≤ s * J := by nlinarith
      calc (2 * x + 6 * y) / (s * J)
          ≤ (6 * q) / (s * J) := div_le_div_of_nonneg_right hlin3 (mul_nonneg (le_of_lt hs) (le_of_lt hJ_pos))
        _ ≤ (6 * q) / r := div_le_div_of_nonneg_left (by linarith) hr_pos hsJ
    calc ((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J
        ≤ ((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / 1 :=
          div_le_div_of_nonneg_left (add_nonneg
            (div_nonneg (by linarith) (mul_nonneg (le_of_lt hs) (le_of_lt h1mq_pos)))
            (div_nonneg (by linarith) (mul_nonneg (le_of_lt hs) (le_of_lt hJ_pos))))
            zero_lt_one hJ_ge1
      _ = (4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J) := div_one _
      _ ≤ 6 * q / r + 6 * q / r := add_le_add hterm1 hterm2
      _ ≤ 18 * q / r := by
          have hqr : 0 ≤ q / r := div_nonneg hq_nn (le_of_lt hr_pos)
          have h12 : 6 * q / r + 6 * q / r = 12 * (q / r) := by ring
          have h18 : 18 * q / r = 18 * (q / r) := by ring
          linarith
  have hpow_le1 : (1 - q) ^ (2 + k) ≤ 1 :=
    Real.rpow_le_one (le_of_lt h1mq_pos) h1mq_le1 (by linarith)
  have hpow_ge_cube : (1 - q) ^ 3 ≤ (1 - q) ^ (2 + k) := by
    have h := Real.rpow_le_rpow_of_exponent_ge h1mq_pos h1mq_le1 (show 2 + k ≤ (3 : ℝ) by linarith)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hseed_err_nn : 0 ≤ 1 - (1 - q) ^ (2 + k) / J := by
    have hdiv : (1 - q) ^ (2 + k) / J ≤ 1 := by
      rw [div_le_one hJ_pos]
      linarith
    linarith
  have hseed_err_le : 1 - (1 - q) ^ (2 + k) / J ≤ 5 * q := by
    have hnum : 1 - 3 * q ≤ (1 - q) ^ (2 + k) := le_trans hcube hpow_ge_cube
    have hstep1 : (1 - 3 * q) / (1 + 2 * q) ≤ (1 - q) ^ (2 + k) / J := by
      by_cases h13 : 0 ≤ 1 - 3 * q
      · calc (1 - 3 * q) / (1 + 2 * q)
            ≤ (1 - 3 * q) / J := div_le_div_of_nonneg_left h13 hJ_pos hJ_le
          _ ≤ (1 - q) ^ (2 + k) / J := div_le_div_of_nonneg_right hnum (le_of_lt hJ_pos)
      · push_neg at h13
        have hneg : (1 - 3 * q) / (1 + 2 * q) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (le_of_lt h13) (by linarith)
        have hpos : 0 ≤ (1 - q) ^ (2 + k) / J :=
          div_nonneg (le_of_lt (Real.rpow_pos_of_pos h1mq_pos _)) (le_of_lt hJ_pos)
        linarith
    have hstep2 : 1 - (1 - 3 * q) / (1 + 2 * q) = 5 * q / (1 + 2 * q) := by
      have hden : 1 + 2 * q ≠ 0 := by linarith
      field_simp [hden]; ring
    have hstep3 : 5 * q / (1 + 2 * q) ≤ 5 * q := by
      calc 5 * q / (1 + 2 * q)
          ≤ 5 * q / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ = 5 * q := div_one _
    linarith
  have hs_pow : s ^ (-2 - k) = r ^ (-2 - k) * (1 - q) ^ (2 + k) := by
    have hs_eq : s = r * (1 - q)⁻¹ := by
      dsimp [r]
      field_simp [ne_of_gt h1mq_pos]
    rw [hs_eq, Real.mul_rpow (le_of_lt hr_pos) (inv_nonneg.mpr (le_of_lt h1mq_pos)),
      Real.inv_rpow (le_of_lt h1mq_pos), ← Real.rpow_neg (le_of_lt h1mq_pos)]
    congr 2; ring
  have hslope_decomp :
      weylFixedLabelSlope a_s k s x y - a_s * r ^ (-2 - k) =
        -(a_s * r ^ (-2 - k) * (1 - (1 - q) ^ (2 + k) / J)) +
        ((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J := by
    unfold weylFixedLabelSlope
    change (a_s * s ^ (-2 - k) + (4 * x + 6 * y) / (s * (1 - q)) +
        (2 * x + 6 * y) / (s * J)) / J - a_s * r ^ (-2 - k) = _
    rw [hs_pow]
    field_simp [ne_of_gt hJ_pos]
    ring
  have habs_bound :
      |weylFixedLabelSlope a_s k s x y - a_s * r ^ (-2 - k)| ≤
        (5 * a_s + 18) * W * r ^ (-2 - β) := by
    rw [hslope_decomp]
    have htri := abs_add_le
      (-(a_s * r ^ (-2 - k) * (1 - (1 - q) ^ (2 + k) / J)))
      (((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J)
    have ha1 :
        |-(a_s * r ^ (-2 - k) * (1 - (1 - q) ^ (2 + k) / J))| ≤ 5 * a_s * q / r := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt has)
        (le_of_lt (Real.rpow_pos_of_pos hr_pos _))) hseed_err_nn)]
      have hrk : r ^ (-2 - k) ≤ r ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      have hrm1 : r ^ (-1 : ℝ) = r⁻¹ := by
        rw [Real.rpow_neg (le_of_lt hr_pos), Real.rpow_one]
      rw [hrm1] at hrk
      calc a_s * r ^ (-2 - k) * (1 - (1 - q) ^ (2 + k) / J)
          ≤ a_s * r⁻¹ * (5 * q) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hrk (le_of_lt has)
            · exact hseed_err_le
            · exact hseed_err_nn
            · positivity
        _ = 5 * a_s * q / r := by ring
    have ha2 :
        |((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J| ≤ 18 * q / r := by
      rw [abs_of_nonneg hweyl_corr_nn]
      exact hweyl_corr
    have hq_r : q / r ≤ W * r ^ (-2 - β) := by
      have hqd : q ≤ W * r ^ (-1 - β) := hq_decay
      have h1 := div_le_div_of_nonneg_right hqd (le_of_lt hr_pos)
      have hexp : r ^ (-1 - β) / r = r ^ (-2 - β) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one r, ← Real.rpow_add hr_pos]
        congr 1; ring
      simpa [mul_div_assoc, hexp] using h1
    calc |-(a_s * r ^ (-2 - k) * (1 - (1 - q) ^ (2 + k) / J)) +
            ((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J|
        ≤ |-(a_s * r ^ (-2 - k) * (1 - (1 - q) ^ (2 + k) / J))| +
          |((4 * x + 6 * y) / (s * (1 - q)) + (2 * x + 6 * y) / (s * J)) / J| := htri
      _ ≤ 5 * a_s * q / r + 18 * q / r := add_le_add ha1 ha2
      _ = (5 * a_s + 18) * (q / r) := by ring
      _ ≤ (5 * a_s + 18) * (W * r ^ (-2 - β)) :=
          mul_le_mul_of_nonneg_left hq_r (by linarith)
      _ = (5 * a_s + 18) * W * r ^ (-2 - β) := by ring
  have hfloor :
      a_s * r ^ (-2 - k) - ((5 * a_s + 18) * W) * r ^ (-2 - β) ≤
        weylFixedLabelSlope a_s k s x y := by
    have h := (abs_le.mp habs_bound).1
    linarith
  exact ⟨hcube, ⟨hlin1, hlin2, hlin3⟩, hweyl_corr, ⟨hseed_err_nn, hseed_err_le⟩,
    habs_bound, hfloor, ⟨by ring, by linarith⟩⟩

/-- Helper lemma: radial FTC derivative of `frozenStockLapse f_plus r = exp(-∫_r^∞ f_+)`. -/
private lemma frozenStockLapse_hasDerivAt
    (r0 r : ℝ) (hr0 : r0 < r)
    (f_plus : ℝ → ℝ)
    (hf_int : MeasureTheory.IntegrableOn f_plus (Set.Ioi r0))
    (hf_cont : ContinuousOn f_plus (Set.Ioi r0)) :
    HasDerivAt (frozenStockLapse f_plus) (frozenStockLapse f_plus r * f_plus r) r := by
  have hneg_int_deriv :
      HasDerivAt (fun y : ℝ => -(∫ ρ in Set.Ioi y, f_plus ρ)) (f_plus r) r := by
    have heq : (fun y : ℝ => -(∫ ρ in Set.Ioi y, f_plus ρ)) =ᶠ[nhds r]
        (fun y : ℝ => (∫ ρ in r0..y, f_plus ρ) - (∫ ρ in Set.Ioi r0, f_plus ρ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr0] with y hy
      have hunion : Set.Ioi r0 = Set.Ioc r0 y ∪ Set.Ioi y :=
        (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hy)).symm
      have hdisj : Disjoint (Set.Ioc r0 y) (Set.Ioi y) :=
        Set.disjoint_left.mpr fun z hz1 hz2 => not_lt_of_ge hz1.2 hz2
      have hint1 : MeasureTheory.IntegrableOn f_plus (Set.Ioc r0 y) :=
        hf_int.mono_set (fun z hz => hz.1)
      have hint2 : MeasureTheory.IntegrableOn f_plus (Set.Ioi y) :=
        hf_int.mono_set (Set.Ioi_subset_Ioi (le_of_lt hy))
      have hsplit : (∫ ρ in Set.Ioi r0, f_plus ρ) =
          (∫ ρ in Set.Ioc r0 y, f_plus ρ) + (∫ ρ in Set.Ioi y, f_plus ρ) := by
        rw [hunion]
        exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2
      have hioc : (∫ ρ in Set.Ioc r0 y, f_plus ρ) = ∫ ρ in r0..y, f_plus ρ :=
        (intervalIntegral.integral_of_le (le_of_lt hy)).symm
      linarith
    have hint_iv : IntervalIntegrable f_plus MeasureTheory.volume r0 r := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr0)]
      exact hf_int.mono_set (fun z hz => hz.1)
    have hsm : StronglyMeasurableAtFilter f_plus (nhds r) MeasureTheory.volume :=
      hf_cont.stronglyMeasurableAtFilter isOpen_Ioi r hr0
    have hca : ContinuousAt f_plus r := hf_cont.continuousAt (isOpen_Ioi.mem_nhds hr0)
    have hftc : HasDerivAt (fun y : ℝ => ∫ ρ in r0..y, f_plus ρ) (f_plus r) r :=
      intervalIntegral.integral_hasDerivAt_right hint_iv hsm hca
    have hsub : HasDerivAt
        (fun y : ℝ => (∫ ρ in r0..y, f_plus ρ) - (∫ ρ in Set.Ioi r0, f_plus ρ)) (f_plus r) r := by
      simpa using hftc.sub_const (∫ ρ in Set.Ioi r0, f_plus ρ)
    exact hsub.congr_of_eventuallyEq heq
  unfold frozenStockLapse
  exact hneg_int_deriv.exp

/-- Theorem 2d (Radial FTC normalization of the frozen lapse & shielded collar radial jets):
1. For any `r0 < r` and any `f_plus : ℝ → ℝ` that is continuous and integrable on `(r0, ∞)`,
   `frozenStockLapse f_plus r = exp(-∫_r^∞ f_+)`, has `HasDerivAt` equal to
   `frozenStockLapse f_plus r * f_plus r` at `r`, so `stock_lapse' / stock_lapse = f_plus r`;
2. For any differentiable `B_plus, ζ_out, release, χ, loss` at `r` with `0 < B_plus r` and
   `ζ_out r = 0, release r = 0, HasDerivAt ζ_out 0 r, HasDerivAt release 0 r`,
   `shieldedCollarLapse = B_plus r` and `HasDerivAt (shieldedCollarLapse ...) B_plus' r`;
3. In particular, if `ζ_out` and `release` vanish on a neighborhood of `r`, both the value and
   radial derivative of `shieldedCollarLapse` match `B_plus` and `B_plus'`. -/
theorem frozen_lapse_radial_ftc_and_shielded_collar_jets
    (r0 r : ℝ) (hr0 : r0 < r)
    (f_plus : ℝ → ℝ)
    (hf_int : MeasureTheory.IntegrableOn f_plus (Set.Ioi r0))
    (hf_cont : ContinuousOn f_plus (Set.Ioi r0))
    (B_plus ζ_out release χ loss : ℝ → ℝ)
    (B_plus' χ' loss' : ℝ)
    (hBp_pos : 0 < B_plus r)
    (hBp : HasDerivAt B_plus B_plus' r)
    (hχ : HasDerivAt χ χ' r)
    (hloss : HasDerivAt loss loss' r)
    (hζ0 : ζ_out r = 0) (hrel0 : release r = 0)
    (hζ' : HasDerivAt ζ_out 0 r) (hrel' : HasDerivAt release 0 r) :
    HasDerivAt (frozenStockLapse f_plus) (frozenStockLapse f_plus r * f_plus r) r ∧
    (frozenStockLapse f_plus r * f_plus r) / frozenStockLapse f_plus r = f_plus r ∧
    shieldedCollarLapse B_plus ζ_out release χ loss r = B_plus r ∧
    HasDerivAt (shieldedCollarLapse B_plus ζ_out release χ loss) B_plus' r := by
  -- 1. Radial FTC normalization via `∫_y^∞ f = ∫_r0^∞ f - ∫_{r0..y} f` on `y ∈ Set.Ioi r0`.
  have hfrozen_deriv :
      HasDerivAt (frozenStockLapse f_plus) (frozenStockLapse f_plus r * f_plus r) r :=
    frozenStockLapse_hasDerivAt r0 r hr0 f_plus hf_int hf_cont
  have hfrozen_ratio :
      (frozenStockLapse f_plus r * f_plus r) / frozenStockLapse f_plus r = f_plus r := by
    have hpos : 0 < frozenStockLapse f_plus r := Real.exp_pos _
    field_simp [ne_of_gt hpos]
  -- 2. Shielded collar radial jets
  have hshield_val : shieldedCollarLapse B_plus ζ_out release χ loss r = B_plus r := by
    unfold shieldedCollarLapse
    rw [hζ0, hrel0]
    simp
  have hfactor : HasDerivAt (fun x => ζ_out x + (1 - ζ_out x) * release x) 0 r := by
    have h1 : HasDerivAt (fun x => (1 - ζ_out x) * release x)
        ((-0) * release r + (1 - ζ_out r) * 0) r := by
      have h := ((hasDerivAt_const r (1 : ℝ)).sub hζ').mul hrel'
      convert h using 1
      ring
    have h2 := hζ'.add h1
    convert h2 using 1
    ring
  have hexp_fn :
      HasDerivAt (fun x => 1 - (ζ_out x + (1 - ζ_out x) * release x) * χ x * loss x) 0 r := by
    have hprod1 : HasDerivAt (fun x => (ζ_out x + (1 - ζ_out x) * release x) * χ x)
        (0 * χ r + (ζ_out r + (1 - ζ_out r) * release r) * χ') r := hfactor.mul hχ
    have hprod2 : HasDerivAt (fun x => (ζ_out x + (1 - ζ_out x) * release x) * χ x * loss x)
        ((0 * χ r + (ζ_out r + (1 - ζ_out r) * release r) * χ') * loss r +
          ((ζ_out r + (1 - ζ_out r) * release r) * χ r) * loss') r := hprod1.mul hloss
    have h := (hasDerivAt_const r (1 : ℝ)).sub hprod2
    convert h using 1
    rw [hζ0, hrel0]
    ring
  have hshield_deriv :
      HasDerivAt (shieldedCollarLapse B_plus ζ_out release χ loss) B_plus' r := by
    unfold shieldedCollarLapse
    have h := hBp.rpow hexp_fn hBp_pos
    convert h using 1
    rw [hζ0, hrel0]
    simp only [sub_zero, mul_zero, add_zero, zero_mul, sub_self, Real.rpow_zero, mul_one]
  exact ⟨hfrozen_deriv, hfrozen_ratio, hshield_val, hshield_deriv⟩

/-! ### Section 3: Exact `ℓ = 1` Stock Operator Reduction (`verify_stock_operator`) -/

/-- Theorem 3 (Exact `ℓ = 1` stock operator radial conjugation via `HasDerivAt` and `deriv`):
For twice-differentiable `r(x) ≠ 0` and `ψ(x)` on a neighborhood of `x`, proves:
1. `HasDerivAt (fun ξ => (r ξ)^2 * deriv (fun y => ψ y / r y) ξ) (ψ'' * r x - ψ x * r'') x`;
2. `r x * (deriv (fun ξ => (r ξ)^2 * deriv (fun y => ψ y / r y) ξ) x / (r x)^2) = ψ'' - (r'' / r x) * ψ x`;
3. Exact `ℓ = 1` stock-operator identity `reduced - ψ_tt = H_stock ψ` with angular eigenvalue `-2`
   and conformal curvature `B² C (2 / r² + M² R_g0 / 6)`. -/
theorem stock_operator_l1_radial_reduction
    (x B C M R_g0 ψ_tt : ℝ)
    (r r' ψ ψ' : ℝ → ℝ) (r'' ψ'' : ℝ)
    (hnbhd : ∀ᶠ ξ in nhds x, r ξ ≠ 0 ∧ HasDerivAt r (r' ξ) ξ ∧ HasDerivAt ψ (ψ' ξ) ξ)
    (hr'' : HasDerivAt r' r'' x) (hψ'' : HasDerivAt ψ' ψ'' x) :
    let radial : ℝ := deriv (fun ξ => (r ξ) ^ 2 * deriv (fun y => ψ y / r y) ξ) x / (r x) ^ 2
    let reduced : ℝ := ψ_tt - r x * radial + B ^ 2 * C * (2 / (r x) ^ 2 + M ^ 2 * R_g0 / 6) * ψ x
    let H_stock_ψ : ℝ := -ψ'' + (r'' / r x + B ^ 2 * C * (2 / (r x) ^ 2 + M ^ 2 * R_g0 / 6)) * ψ x
    HasDerivAt (fun ξ => (r ξ) ^ 2 * deriv (fun y => ψ y / r y) ξ) (ψ'' * r x - ψ x * r'') x ∧
    r x * radial = ψ'' - (r'' / r x) * ψ x ∧
    reduced - ψ_tt = H_stock_ψ := by
  have hx := hnbhd.self_of_nhds
  have hrx_ne : r x ≠ 0 := hx.1
  have hrx' : HasDerivAt r (r' x) x := hx.2.1
  have hψx' : HasDerivAt ψ (ψ' x) x := hx.2.2
  have heq : (fun ξ => (r ξ) ^ 2 * deriv (fun y => ψ y / r y) ξ) =ᶠ[nhds x]
      (fun ξ => ψ' ξ * r ξ - ψ ξ * r' ξ) := by
    filter_upwards [hnbhd] with ξ hξ
    have hdiv : HasDerivAt (fun y => ψ y / r y)
        ((ψ' ξ * r ξ - ψ ξ * r' ξ) / (r ξ) ^ 2) ξ :=
      hξ.2.2.div hξ.2.1 hξ.1
    rw [hdiv.deriv]
    field_simp [hξ.1]
  have hlin_deriv : HasDerivAt (fun ξ => ψ' ξ * r ξ - ψ ξ * r' ξ) (ψ'' * r x - ψ x * r'') x := by
    have h1 := hψ''.mul hrx'
    have h2 := hψx'.mul hr''
    convert h1.sub h2 using 1
    ring
  have hrad_num :
      HasDerivAt (fun ξ => (r ξ) ^ 2 * deriv (fun y => ψ y / r y) ξ) (ψ'' * r x - ψ x * r'') x :=
    hlin_deriv.congr_of_eventuallyEq heq
  have hconj :
      r x * (deriv (fun ξ => (r ξ) ^ 2 * deriv (fun y => ψ y / r y) ξ) x / (r x) ^ 2) =
        ψ'' - (r'' / r x) * ψ x := by
    rw [hrad_num.deriv]
    field_simp [hrx_ne]
  have hred :
      (ψ_tt - r x * (deriv (fun ξ => (r ξ) ^ 2 * deriv (fun y => ψ y / r y) ξ) x / (r x) ^ 2) +
          B ^ 2 * C * (2 / (r x) ^ 2 + M ^ 2 * R_g0 / 6) * ψ x) - ψ_tt =
        -ψ'' + (r'' / r x + B ^ 2 * C * (2 / (r x) ^ 2 + M ^ 2 * R_g0 / 6)) * ψ x := by
    rw [hconj]
    ring
  exact ⟨hrad_num, hconj, hred⟩

/-! ### Section 4: Complete Rank 7b Blend, Envelopes, Retirement Taper & Overlaps -/

/-- Inverse-square early mass-loss rate `ε / u²`. -/
def rank7Rate (ε u : ℝ) : ℝ :=
  ε / u ^ 2

/-- Normalized blend parameter `s = 8 * (u + U / 4) / U` mapping `[-U / 4, -U / 8]` to `[0, 1]`. -/
def rank7BlendParam (U u : ℝ) : ℝ :=
  8 * (u + U / 4) / U

/-- Smooth Rank 7b blend `φ(s) * (ε / u²) + (1 - φ(s)) * (ε / U²)`. -/
def rank7Blend (φ : ℝ → ℝ) (ε U u : ℝ) : ℝ :=
  φ (rank7BlendParam U u) * rank7Rate ε u + (1 - φ (rank7BlendParam U u)) * (ε / U ^ 2)

/-- Rank 7b amplitude envelope `∫_{-∞}^{-U/8} ε / u² du + ∫_{-U/8}^t ε / U² du`. -/
def rank7AmplitudeEnvelope (ε U t : ℝ) : ℝ :=
  (∫ u in Set.Iic (-U / 8), rank7Rate ε u) + (∫ _u in (-U / 8)..t, ε / U ^ 2)

/-- Retirement taper `q(u) = (1 + E((u - t) / L))^(-σ)`. -/
def retirementQ (E : ℝ → ℝ) (t L σ u : ℝ) : ℝ :=
  (1 + E ((u - t) / L)) ^ (-σ)

/-- Retirement `λ` taper rate `λ_rate(u) = -c * φ(u - t)`. -/
def retirementLambdaRate (φ : ℝ → ℝ) (c t u : ℝ) : ℝ :=
  -c * φ (u - t)

/-- Left endpoint `-2 * U_0` of the gap interval. -/
def gapLeft (u0 : ℝ) : ℝ := -2 * u0

/-- Right endpoint `-U_0 / 2` of the gap interval. -/
def gapRight (u0 : ℝ) : ℝ := -u0 / 2

/-- Left endpoint `-7 * R_I^α / 4` of the finite-strip exterior interval. -/
def exteriorLeft (R_pow : ℝ) : ℝ := -(7 / 4 : ℝ) * R_pow

/-- Right endpoint `-U_0 / 2` of the finite-strip exterior interval. -/
def exteriorRight (u0 : ℝ) : ℝ := -u0 / 2

/-- Theorem 4a (Smooth Rank 7b blend derivative & exact `C¹` endpoint jets at `-U/4` and `-U/8`):
1. Exact `HasDerivAt` formula `φ(s) * (-2 ε / u³) + 8 φ'(s) (ε / u² - ε / U²) / U`;
2. Exact `C¹` matching to `ε / u²` at `u = -U / 4` when `φ 0 = 1, φ' 0 = 0`;
3. Exact `C¹` matching to `ε / U²` at `u = -U / 8` when `φ 1 = 0, φ' 1 = 0`. -/
theorem rank7_blend_deriv_and_endpoint_jets
    (φ : ℝ → ℝ) (ε U u φ' : ℝ)
    (hU : 0 < U) (hu : u ≠ 0)
    (hφ : HasDerivAt φ φ' (rank7BlendParam U u))
    (hφ0 : φ 0 = 1) (hφ0' : HasDerivAt φ 0 0)
    (hφ1 : φ 1 = 0) (hφ1' : HasDerivAt φ 0 1) :
    HasDerivAt (rank7Blend φ ε U)
      (φ (rank7BlendParam U u) * (-2 * ε / u ^ 3) +
        8 * φ' * (rank7Rate ε u - ε / U ^ 2) / U) u ∧
    (rank7Blend φ ε U (-U / 4) = rank7Rate ε (-U / 4) ∧
      HasDerivAt (fun x => rank7Blend φ ε U x - rank7Rate ε x) 0 (-U / 4)) ∧
    (rank7Blend φ ε U (-U / 8) = ε / U ^ 2 ∧
      HasDerivAt (fun x => rank7Blend φ ε U x - ε / U ^ 2) 0 (-U / 8)) := by
  have hU_ne : U ≠ 0 := ne_of_gt hU
  have hblend_at : ∀ (x dφ : ℝ), x ≠ 0 → HasDerivAt φ dφ (rank7BlendParam U x) →
      HasDerivAt (rank7Blend φ ε U)
        (φ (rank7BlendParam U x) * (-2 * ε / x ^ 3) +
          8 * dφ * (rank7Rate ε x - ε / U ^ 2) / U) x := by
    intro x dφ hx hdφ
    have hs : HasDerivAt (rank7BlendParam U) (8 / U) x := by
      unfold rank7BlendParam
      have h := (((hasDerivAt_id x).add_const (U / 4)).const_mul 8).div_const U
      convert h using 1
      ring
    have hφs : HasDerivAt (fun y => φ (rank7BlendParam U y)) (dφ * (8 / U)) x :=
      hdφ.comp x hs
    have hrate : HasDerivAt (rank7Rate ε) (-2 * ε / x ^ 3) x := by
      unfold rank7Rate
      have h := (hasDerivAt_const x ε).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
      convert h using 1
      field_simp [hx]
      ring
    have h1 := hφs.mul hrate
    have h2 := ((hasDerivAt_const x (1 : ℝ)).sub hφs).mul_const (ε / U ^ 2)
    have hsum := h1.add h2
    convert hsum using 1
    ring
  have hmain := hblend_at u φ' hu hφ
  have hs0 : rank7BlendParam U (-U / 4) = 0 := by
    unfold rank7BlendParam; field_simp [hU_ne]; ring
  have hs1 : rank7BlendParam U (-U / 8) = 1 := by
    unfold rank7BlendParam; field_simp [hU_ne]; ring
  have hleft_val : rank7Blend φ ε U (-U / 4) = rank7Rate ε (-U / 4) := by
    unfold rank7Blend; rw [hs0, hφ0]; ring
  have hleft_jet : HasDerivAt (fun x => rank7Blend φ ε U x - rank7Rate ε x) 0 (-U / 4) := by
    have hx_ne : (-U / 4 : ℝ) ≠ 0 := by linarith
    have h1 := hblend_at (-U / 4) 0 hx_ne (by simpa [hs0] using hφ0')
    have h2 : HasDerivAt (rank7Rate ε) (-2 * ε / (-U / 4) ^ 3) (-U / 4) := by
      unfold rank7Rate
      have h := (hasDerivAt_const (-U / 4) ε).div (hasDerivAt_pow 2 (-U / 4)) (pow_ne_zero 2 hx_ne)
      convert h using 1
      field_simp [hx_ne]
      ring
    convert h1.sub h2 using 1
    rw [hs0, hφ0]; ring
  have hright_val : rank7Blend φ ε U (-U / 8) = ε / U ^ 2 := by
    unfold rank7Blend; rw [hs1, hφ1]; ring
  have hright_jet : HasDerivAt (fun x => rank7Blend φ ε U x - ε / U ^ 2) 0 (-U / 8) := by
    have hx_ne : (-U / 8 : ℝ) ≠ 0 := by linarith
    have h1 := hblend_at (-U / 8) 0 hx_ne (by simpa [hs1] using hφ1')
    have h2 := hasDerivAt_const (-U / 8) (ε / U ^ 2)
    convert h1.sub h2 using 1
    rw [hs1, hφ1]; ring
  exact ⟨hmain, ⟨hleft_val, hleft_jet⟩, ⟨hright_val, hright_jet⟩⟩

/-- Helper lemma: Lebesgue improper integral `∫ u in Set.Iic (-a), ε / u² = ε / a` for `a > 0`. -/
private lemma integral_Iic_inv_sq (ε a : ℝ) (ha : 0 < a) :
    MeasureTheory.IntegrableOn (rank7Rate ε) (Set.Iic (-a)) ∧
    (∫ u in Set.Iic (-a), rank7Rate ε u) = ε / a := by
  have hint_pos : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hval_pos : (∫ x in Set.Ioi a, x ^ (-2 : ℝ)) = a⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
    have hexp : (-2 + 1 : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    ring
  have hfun_eq : ∀ x : ℝ, rank7Rate ε (-x) = ε * x ^ (-2 : ℝ) := by
    intro x
    unfold rank7Rate
    rw [neg_sq, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_eq_inv_rpow,
      Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  have hpre : Neg.neg ⁻¹' Set.Iic (-a) = Set.Ici a := by
    ext x
    simp [Set.mem_Ici]
  have hmp := MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  have hint_Ici : MeasureTheory.IntegrableOn (fun x => rank7Rate ε (-x)) (Set.Ici a) := by
    have h1 : MeasureTheory.IntegrableOn (fun x => ε * x ^ (-2 : ℝ)) (Set.Ioi a) :=
      hint_pos.const_mul ε
    have h2 : MeasureTheory.IntegrableOn (fun x => rank7Rate ε (-x)) (Set.Ioi a) := by
      simpa [hfun_eq] using h1
    exact h2.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  have hint_Iic : MeasureTheory.IntegrableOn (rank7Rate ε) (Set.Iic (-a)) := by
    rw [← hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre]
    exact hint_Ici
  have hval_Iic : (∫ u in Set.Iic (-a), rank7Rate ε u) = ε / a := by
    have hneg := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (rank7Rate ε) (Set.Iic (-a))
    rw [hpre] at hneg
    rw [← hneg, MeasureTheory.integral_Ici_eq_integral_Ioi]
    simp_rw [hfun_eq]
    rw [MeasureTheory.integral_const_mul, hval_pos, div_eq_mul_inv]
  exact ⟨hint_Iic, hval_Iic⟩

/-- Theorem 4b (Improper ancient integral, amplitude envelope, and limit `U → +∞`):
For every `ε > 0`, `U > 0`, `t : ℝ`:
1. `∫_{-∞}^{-U / 4} ε / u² = 4 * ε / U` (and integrable);
2. `∫_{-∞}^{-U / 8} ε / u² = 8 * ε / U` (and integrable);
3. `rank7AmplitudeEnvelope ε U t = 8 * ε / U + (ε / U ^ 2) * (t + U / 8)`;
4. `Filter.Tendsto (fun U => rank7AmplitudeEnvelope ε U t) Filter.atTop (nhds 0)`. -/
theorem rank7_improper_integrals_envelope_and_limit
    (ε U t : ℝ) (hε : 0 < ε) (hU : 0 < U) :
    MeasureTheory.IntegrableOn (rank7Rate ε) (Set.Iic (-U / 4)) ∧
    (∫ u in Set.Iic (-U / 4), rank7Rate ε u) = 4 * ε / U ∧
    MeasureTheory.IntegrableOn (rank7Rate ε) (Set.Iic (-U / 8)) ∧
    (∫ u in Set.Iic (-U / 8), rank7Rate ε u) = 8 * ε / U ∧
    rank7AmplitudeEnvelope ε U t = 8 * ε / U + (ε / U ^ 2) * (t + U / 8) ∧
    Filter.Tendsto (fun V : ℝ => rank7AmplitudeEnvelope ε V t) Filter.atTop (nhds 0) := by
  have h4 := integral_Iic_inv_sq ε (U / 4) (by linarith)
  have h8 := integral_Iic_inv_sq ε (U / 8) (by linarith)
  have h4_eq : (∫ u in Set.Iic (-U / 4), rank7Rate ε u) = 4 * ε / U := by
    have : (-U / 4 : ℝ) = -(U / 4) := by ring
    rw [this, h4.2]; field_simp [ne_of_gt hU]
  have h8_eq : (∫ u in Set.Iic (-U / 8), rank7Rate ε u) = 8 * ε / U := by
    have : (-U / 8 : ℝ) = -(U / 8) := by ring
    rw [this, h8.2]; field_simp [ne_of_gt hU]
  have henv_for : ∀ V > 0, rank7AmplitudeEnvelope ε V t = 8 * ε / V + (ε / V ^ 2) * (t + V / 8) := by
    intro V hV
    unfold rank7AmplitudeEnvelope
    have hV8 := integral_Iic_inv_sq ε (V / 8) (by linarith)
    have hV8_eq : (∫ u in Set.Iic (-V / 8), rank7Rate ε u) = 8 * ε / V := by
      have : (-V / 8 : ℝ) = -(V / 8) := by ring
      rw [this, hV8.2]; field_simp [ne_of_gt hV]
    rw [hV8_eq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have henv := henv_for U hU
  have hlim : Filter.Tendsto (fun V : ℝ => rank7AmplitudeEnvelope ε V t) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun V : ℝ => (65 / 8 * ε) * V⁻¹) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (65 / 8 * ε))
    have h2 : Filter.Tendsto (fun V : ℝ => (ε * t) * (V⁻¹ * V⁻¹)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun V : ℝ => V⁻¹ * V⁻¹) Filter.atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
        rwa [mul_zero] at h
      simpa [mul_zero] using hsq.const_mul (ε * t)
    have hsum : Filter.Tendsto (fun V : ℝ => (65 / 8 * ε) * V⁻¹ + (ε * t) * (V⁻¹ * V⁻¹))
        Filter.atTop (nhds 0) := by
      simpa [add_zero] using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with V hV
    rw [henv_for V hV]
    field_simp [ne_of_gt hV]
    ring
  have hint4 : MeasureTheory.IntegrableOn (rank7Rate ε) (Set.Iic (-U / 4)) := by
    have : (-U / 4 : ℝ) = -(U / 4) := by ring
    rw [this]; exact h4.1
  have hint8 : MeasureTheory.IntegrableOn (rank7Rate ε) (Set.Iic (-U / 8)) := by
    have : (-U / 8 : ℝ) = -(U / 8) := by ring
    rw [this]; exact h8.1
  exact ⟨hint4, h4_eq, hint8, h8_eq, henv, hlim⟩

/-- Theorem 4c (Monotonicity on `u < 0`, exact `C¹` envelope coefficients `(64, 1024, 504)`,
uniform `C¹` blend derivative bound, and strict left-endpoint ordering):
1. On `u < 0` (`ε > 0`), both first and second derivatives of `ε / u²` are strictly positive;
2. Exact `(64, 1024, 504)` coefficients at `u = -U / 8`;
3. Uniform `C¹` blend envelope on `u ∈ [-U / 4, -U / 8]` when `φ(s) ∈ [0, 1]` and `|φ'| ≤ C_φ`:
   `|rank7Blend φ ε U u| ≤ 64 * ε / U²` and
   `|blend'(u)| ≤ (1024 + 504 * C_φ) * ε / U³`;
4. Strict left-endpoint ordering (`U > 0, δ > 0, ε > 0`):
   `ε / (2 U + δ)² < ε / (4 U²) < ε / U² < ε / (U / 4)²`. -/
theorem rank7_rate_monotonicity_c1_coefficients_and_ordering
    (ε U δ u φ_val φ' C_φ : ℝ)
    (hε : 0 < ε) (hU : 0 < U) (hδ : 0 < δ)
    (hu_lo : -U / 4 ≤ u) (hu_hi : u ≤ -U / 8)
    (hφ0 : 0 ≤ φ_val) (hφ1 : φ_val ≤ 1)
    (hCφ : 0 ≤ C_φ) (hφ' : |φ'| ≤ C_φ) :
    (∀ d : ℝ, 0 < d →
      HasDerivAt (rank7Rate ε) (-2 * ε / (-d) ^ 3) (-d) ∧
      0 < -2 * ε / (-d) ^ 3 ∧
      HasDerivAt (fun x => -2 * ε / x ^ 3) (6 * ε / (-d) ^ 4) (-d) ∧
      0 < 6 * ε / (-d) ^ 4) ∧
    (rank7Rate ε (-U / 8) / (ε / U ^ 2) = 64 ∧
      (-2 * ε / (-U / 8) ^ 3) * U ^ 3 / ε = 1024 ∧
      8 * (rank7Rate ε (-U / 8) - ε / U ^ 2) * U ^ 2 / ε = 504) ∧
    (|φ_val * rank7Rate ε u + (1 - φ_val) * (ε / U ^ 2)| ≤ 64 * ε / U ^ 2 ∧
      |φ_val * (-2 * ε / u ^ 3) + 8 * φ' * (rank7Rate ε u - ε / U ^ 2) / U| ≤
        (1024 + 504 * C_φ) * ε / U ^ 3) ∧
    (ε / (2 * U + δ) ^ 2 < ε / (4 * U ^ 2) ∧
      ε / (4 * U ^ 2) < ε / U ^ 2 ∧
      ε / U ^ 2 < ε / (U / 4) ^ 2) := by
  have hU_ne : U ≠ 0 := ne_of_gt hU
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hmono : ∀ d : ℝ, 0 < d →
      HasDerivAt (rank7Rate ε) (-2 * ε / (-d) ^ 3) (-d) ∧
      0 < -2 * ε / (-d) ^ 3 ∧
      HasDerivAt (fun x => -2 * ε / x ^ 3) (6 * ε / (-d) ^ 4) (-d) ∧
      0 < 6 * ε / (-d) ^ 4 := by
    intro d hd
    have hnd : (-d : ℝ) ≠ 0 := by linarith
    have hd1 : HasDerivAt (rank7Rate ε) (-2 * ε / (-d) ^ 3) (-d) := by
      unfold rank7Rate
      have h := (hasDerivAt_const (-d) ε).div (hasDerivAt_pow 2 (-d)) (pow_ne_zero 2 hnd)
      convert h using 1; field_simp [hnd]; ring
    have hp1 : 0 < -2 * ε / (-d) ^ 3 := by
      have : -2 * ε / (-d) ^ 3 = 2 * ε / d ^ 3 := by ring
      rw [this]; positivity
    have hd2 : HasDerivAt (fun x => -2 * ε / x ^ 3) (6 * ε / (-d) ^ 4) (-d) := by
      have h := (hasDerivAt_const (-d) (-2 * ε)).div (hasDerivAt_pow 3 (-d)) (pow_ne_zero 3 hnd)
      convert h using 1; field_simp [hnd]; ring
    have hp2 : 0 < 6 * ε / (-d) ^ 4 := by
      have : 6 * ε / (-d) ^ 4 = 6 * ε / d ^ 4 := by ring
      rw [this]; positivity
    exact ⟨hd1, hp1, hd2, hp2⟩
  have h64 : rank7Rate ε (-U / 8) / (ε / U ^ 2) = 64 := by
    unfold rank7Rate; field_simp [hU_ne, hε_ne]; ring
  have h1024 : (-2 * ε / (-U / 8) ^ 3) * U ^ 3 / ε = 1024 := by
    field_simp [hU_ne, hε_ne]; ring
  have h504 : 8 * (rank7Rate ε (-U / 8) - ε / U ^ 2) * U ^ 2 / ε = 504 := by
    unfold rank7Rate; field_simp [hU_ne, hε_ne]; ring
  -- Uniform C¹ bounds on [-U/4, -U/8]
  have hneg_u_lo : U / 8 ≤ -u := by linarith
  have hneg_u_pos : 0 < -u := by linarith
  have hneg_u_hi : -u ≤ U / 4 := by linarith
  have hu2_lo : (U / 8) ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2_hi : u ^ 2 ≤ U ^ 2 := by nlinarith
  have hrate_ge : ε / U ^ 2 ≤ rank7Rate ε u :=
    div_le_div_of_nonneg_left (le_of_lt hε) (by nlinarith) hu2_hi
  have hrate_le : rank7Rate ε u ≤ 64 * ε / U ^ 2 := by
    unfold rank7Rate
    have h1 : ε / u ^ 2 ≤ ε / (U / 8) ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hε) (by positivity) hu2_lo
    have h2 : ε / (U / 8) ^ 2 = 64 * ε / U ^ 2 := by field_simp [hU_ne]; ring
    linarith
  have hval_bound : |φ_val * rank7Rate ε u + (1 - φ_val) * (ε / U ^ 2)| ≤ 64 * ε / U ^ 2 := by
    have hnn : 0 ≤ φ_val * rank7Rate ε u + (1 - φ_val) * (ε / U ^ 2) := by
      have hr_nn : 0 ≤ rank7Rate ε u := by unfold rank7Rate; positivity
      have hc_nn : 0 ≤ ε / U ^ 2 := by positivity
      nlinarith
    rw [abs_of_nonneg hnn]
    have h1 : φ_val * rank7Rate ε u ≤ φ_val * (64 * ε / U ^ 2) :=
      mul_le_mul_of_nonneg_left hrate_le hφ0
    have h2 : (1 - φ_val) * (ε / U ^ 2) ≤ (1 - φ_val) * (64 * ε / U ^ 2) := by
      have hc_le : ε / U ^ 2 ≤ 64 * ε / U ^ 2 := by
        have hc_nn : 0 ≤ ε / U ^ 2 := by positivity
        have h64_eq : 64 * ε / U ^ 2 = 64 * (ε / U ^ 2) := by ring
        linarith
      exact mul_le_mul_of_nonneg_left hc_le (by linarith)
    linarith
  have hderiv_bound :
      |φ_val * (-2 * ε / u ^ 3) + 8 * φ' * (rank7Rate ε u - ε / U ^ 2) / U| ≤
        (1024 + 504 * C_φ) * ε / U ^ 3 := by
    have h1 : 0 ≤ -2 * ε / u ^ 3 := by
      have : -2 * ε / u ^ 3 = 2 * ε / (-u) ^ 3 := by ring
      rw [this]; positivity
    have h2 : -2 * ε / u ^ 3 ≤ 1024 * ε / U ^ 3 := by
      have hcube : (U / 8) ^ 3 ≤ (-u) ^ 3 := by nlinarith
      have hpos3 : 0 < (U / 8) ^ 3 := by positivity
      have hdiv : 2 * ε / (-u) ^ 3 ≤ 2 * ε / (U / 8) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) hpos3 hcube
      have heq1 : -2 * ε / u ^ 3 = 2 * ε / (-u) ^ 3 := by ring
      have heq2 : 2 * ε / (U / 8) ^ 3 = 1024 * ε / U ^ 3 := by field_simp [hU_ne]; ring
      linarith
    have hdiff_nn : 0 ≤ rank7Rate ε u - ε / U ^ 2 := by linarith
    have hdiff_le : rank7Rate ε u - ε / U ^ 2 ≤ 63 * ε / U ^ 2 := by
      have : 64 * ε / U ^ 2 - ε / U ^ 2 = 63 * ε / U ^ 2 := by ring
      linarith
    calc |φ_val * (-2 * ε / u ^ 3) + 8 * φ' * (rank7Rate ε u - ε / U ^ 2) / U|
        ≤ |φ_val * (-2 * ε / u ^ 3)| + |8 * φ' * (rank7Rate ε u - ε / U ^ 2) / U| := abs_add_le _ _
      _ = φ_val * (-2 * ε / u ^ 3) + 8 * |φ'| * (rank7Rate ε u - ε / U ^ 2) / U := by
          rw [abs_of_nonneg (mul_nonneg hφ0 h1), abs_div, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hdiff_nn, abs_of_pos hU]
      _ ≤ 1 * (1024 * ε / U ^ 3) + 8 * C_φ * (63 * ε / U ^ 2) / U := by
          apply add_le_add
          · exact mul_le_mul hφ1 h2 h1 (by norm_num)
          · apply div_le_div_of_nonneg_right _ (le_of_lt hU)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hφ' (by norm_num)) hdiff_le hdiff_nn
              (by linarith)
      _ = (1024 + 504 * C_φ) * ε / U ^ 3 := by field_simp [hU_ne]; ring
  have hord1 : ε / (2 * U + δ) ^ 2 < ε / (4 * U ^ 2) :=
    div_lt_div_of_pos_left hε (by positivity) (by nlinarith)
  have hord2 : ε / (4 * U ^ 2) < ε / U ^ 2 :=
    div_lt_div_of_pos_left hε (by positivity) (by nlinarith)
  have hord3 : ε / U ^ 2 < ε / (U / 4) ^ 2 :=
    div_lt_div_of_pos_left hε (by positivity) (by nlinarith)
  exact ⟨hmono, ⟨h64, h1024, h504⟩, ⟨hval_bound, hderiv_bound⟩, ⟨hord1, hord2, hord3⟩⟩

/-- Theorem 4d (Retirement taper `q(u) = (1 + E((u - t) / L))^(-σ)` exact derivatives, uniform
majorants, and `λ` derivative budget):
1. `HasDerivAt (retirementLambdaRate φ c t) (-c * φ') u`;
2. Exact `HasDerivAt` for `q' / q`, `q'' / q`, `(q' / q)²`, and `λ_rate * (q' / q)`;
3. Uniform majorants `(σ / L, (σ (σ + 1) + σ C_φ) / L², σ² / L², c σ / L)` across `E ≥ 0`,
   `E' ∈ [0, 1]`, `|E''| ≤ C_φ`, `φ ∈ [0, 1]`;
4. `λ` derivative budget `c p + c p_slope + c² p² ≤ (1 + C_φ) c + c²`. -/
theorem rank7_retirement_taper_and_majorants
    (φ E E' : ℝ → ℝ) (c t L σ u φ' d2 C_φ p p_slope : ℝ)
    (hc : 0 < c) (hL : 0 < L) (hσ : 0 < σ)
    (hφ_deriv : HasDerivAt φ φ' (u - t))
    (hφ_lo : 0 ≤ φ (u - t)) (hφ_hi : φ (u - t) ≤ 1)
    (hE_nbhd : ∀ᶠ ξ in nhds u,
      0 < 1 + E ((ξ - t) / L) ∧ HasDerivAt E (E' ((ξ - t) / L)) ((ξ - t) / L))
    (hE'' : HasDerivAt E' d2 ((u - t) / L))
    (hE_nn : 0 ≤ E ((u - t) / L))
    (hd1_lo : 0 ≤ E' ((u - t) / L)) (hd1_hi : E' ((u - t) / L) ≤ 1)
    (hd2_bd : |d2| ≤ C_φ)
    (hp_lo : 0 ≤ p) (hp_hi : p ≤ 1) (hps_lo : 0 ≤ p_slope) (hps_hi : p_slope ≤ C_φ) :
    let arg := (u - t) / L
    let d1 := E' arg
    let logRate := -σ * d1 / (L * (1 + E arg))
    let curv := (σ * (σ + 1) * d1 ^ 2 / (1 + E arg) ^ 2 - σ * d2 / (1 + E arg)) / L ^ 2
    HasDerivAt (retirementLambdaRate φ c t) (-c * φ') u ∧
    HasDerivAt (retirementQ E t L σ) (retirementQ E t L σ u * logRate) u ∧
    HasDerivAt (fun ξ => deriv (retirementQ E t L σ) ξ) (retirementQ E t L σ u * curv) u ∧
    (deriv (retirementQ E t L σ) u / retirementQ E t L σ u = logRate ∧
      deriv (fun ξ => deriv (retirementQ E t L σ) ξ) u / retirementQ E t L σ u = curv ∧
      (deriv (retirementQ E t L σ) u) ^ 2 / (retirementQ E t L σ u) ^ 2 = logRate ^ 2 ∧
      retirementLambdaRate φ c t u * (deriv (retirementQ E t L σ) u / retirementQ E t L σ u) =
        retirementLambdaRate φ c t u * logRate) ∧
    (|logRate| ≤ σ / L ∧
      |curv| ≤ (σ * (σ + 1) + σ * C_φ) / L ^ 2 ∧
      logRate ^ 2 ≤ σ ^ 2 / L ^ 2 ∧
      |retirementLambdaRate φ c t u * logRate| ≤ c * σ / L) ∧
    (0 ≤ c * p + c * p_slope + c ^ 2 * p ^ 2 ∧
      c * p + c * p_slope + c ^ 2 * p ^ 2 ≤ (1 + C_φ) * c + c ^ 2) := by
  intro arg d1 logRate curv
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hlam_rate : HasDerivAt (retirementLambdaRate φ c t) (-c * φ') u := by
    unfold retirementLambdaRate
    have hshift : HasDerivAt (fun x => x - t) 1 u := by simpa using (hasDerivAt_id u).sub_const t
    have h := (hφ_deriv.comp u hshift).const_mul (-c)
    convert h using 1; ring
  have hq_nbhd : ∀ᶠ ξ in nhds u,
      HasDerivAt (retirementQ E t L σ)
        (retirementQ E t L σ ξ * (-σ * E' ((ξ - t) / L) / (L * (1 + E ((ξ - t) / L))))) ξ := by
    filter_upwards [hE_nbhd] with ξ hξ
    have harg : HasDerivAt (fun y => (y - t) / L) (1 / L) ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const t).div_const L
    have h1E : HasDerivAt (fun y => 1 + E ((y - t) / L)) (E' ((ξ - t) / L) * (1 / L)) ξ :=
      (hξ.2.comp ξ harg).const_add 1
    have hpow := h1E.rpow_const (p := -σ) (Or.inl (ne_of_gt hξ.1))
    unfold retirementQ
    refine hpow.congr_deriv ?_
    have hsplit : (1 + E ((ξ - t) / L)) ^ (-σ - 1) =
        (1 + E ((ξ - t) / L)) ^ (-σ) * (1 + E ((ξ - t) / L))⁻¹ := by
      rw [Real.rpow_sub hξ.1, Real.rpow_one, div_eq_mul_inv]
    rw [hsplit]
    field_simp [hL_ne, ne_of_gt hξ.1]
  have hq1 : HasDerivAt (retirementQ E t L σ) (retirementQ E t L σ u * logRate) u :=
    hq_nbhd.self_of_nhds
  have h1Eu_pos : 0 < 1 + E arg := hE_nbhd.self_of_nhds.1
  have h1Eu_ne : 1 + E arg ≠ 0 := ne_of_gt h1Eu_pos
  have hqu_pos : 0 < retirementQ E t L σ u := Real.rpow_pos_of_pos h1Eu_pos _
  have hqu_ne : retirementQ E t L σ u ≠ 0 := ne_of_gt hqu_pos
  have hq2 : HasDerivAt (fun ξ => deriv (retirementQ E t L σ) ξ) (retirementQ E t L σ u * curv) u := by
    have heq : (fun ξ => deriv (retirementQ E t L σ) ξ) =ᶠ[nhds u]
        (fun ξ => retirementQ E t L σ ξ * (-σ * E' ((ξ - t) / L) / (L * (1 + E ((ξ - t) / L))))) := by
      filter_upwards [hq_nbhd] with ξ hξ
      exact hξ.deriv
    have harg : HasDerivAt (fun y => (y - t) / L) (1 / L) u := by
      simpa using ((hasDerivAt_id u).sub_const t).div_const L
    have hE1_u : HasDerivAt (fun y => E ((y - t) / L)) (d1 * (1 / L)) u :=
      hE_nbhd.self_of_nhds.2.comp u harg
    have hE2_u : HasDerivAt (fun y => E' ((y - t) / L)) (d2 * (1 / L)) u :=
      hE''.comp u harg
    have hnum_u : HasDerivAt (fun y => -σ * E' ((y - t) / L)) (-σ * (d2 * (1 / L))) u :=
      hE2_u.const_mul (-σ)
    have hden_u : HasDerivAt (fun y => L * (1 + E ((y - t) / L))) (L * (d1 * (1 / L))) u :=
      (hE1_u.const_add 1).const_mul L
    have hfrac_u := hnum_u.div hden_u (mul_ne_zero hL_ne h1Eu_ne)
    have hprod_u := hq1.mul hfrac_u
    refine (hprod_u.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Pi.div_apply]
    dsimp only [logRate, curv, d1, arg]
    field_simp [hL_ne, h1Eu_ne]
    ring
  have hq_ratios :
      deriv (retirementQ E t L σ) u / retirementQ E t L σ u = logRate ∧
      deriv (fun ξ => deriv (retirementQ E t L σ) ξ) u / retirementQ E t L σ u = curv ∧
      (deriv (retirementQ E t L σ) u) ^ 2 / (retirementQ E t L σ u) ^ 2 = logRate ^ 2 ∧
      retirementLambdaRate φ c t u * (deriv (retirementQ E t L σ) u / retirementQ E t L σ u) =
        retirementLambdaRate φ c t u * logRate := by
    rw [hq1.deriv, hq2.deriv]
    refine ⟨?_, ?_, ?_, ?_⟩
    · field_simp [hqu_ne]
    · field_simp [hqu_ne]
    · field_simp [hqu_ne]
    · field_simp [hqu_ne]
  have h1E_ge1 : 1 ≤ 1 + E arg := by linarith
  have hlog_bd : |logRate| ≤ σ / L := by
    dsimp only [logRate]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hσ, abs_of_nonneg hd1_lo,
      abs_of_pos (mul_pos hL h1Eu_pos)]
    calc σ * d1 / (L * (1 + E arg))
        ≤ σ * 1 / (L * 1) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd1_hi (le_of_lt hσ))
            (by linarith) (by nlinarith)
      _ = σ / L := by ring
  have hcurv_bd : |curv| ≤ (σ * (σ + 1) + σ * C_φ) / L ^ 2 := by
    dsimp only [curv]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hL)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    have htri := abs_sub (σ * (σ + 1) * d1 ^ 2 / (1 + E arg) ^ 2) (σ * d2 / (1 + E arg))
    have ht1 : |σ * (σ + 1) * d1 ^ 2 / (1 + E arg) ^ 2| ≤ σ * (σ + 1) := by
      rw [abs_of_nonneg (by positivity)]
      have hd1_sq : d1 ^ 2 ≤ 1 := by nlinarith
      have hden_sq : 1 ≤ (1 + E arg) ^ 2 := by nlinarith
      calc σ * (σ + 1) * d1 ^ 2 / (1 + E arg) ^ 2
          ≤ σ * (σ + 1) * 1 / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd1_sq (by positivity))
              zero_lt_one hden_sq
        _ = σ * (σ + 1) := by ring
    have ht2 : |σ * d2 / (1 + E arg)| ≤ σ * C_φ := by
      have hCφ : 0 ≤ C_φ := le_trans (abs_nonneg d2) hd2_bd
      rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos h1Eu_pos]
      calc σ * |d2| / (1 + E arg)
          ≤ σ * C_φ / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd2_bd (le_of_lt hσ))
              zero_lt_one h1E_ge1
        _ = σ * C_φ := div_one _
    linarith
  have hlog2_bd : logRate ^ 2 ≤ σ ^ 2 / L ^ 2 := by
    rw [← sq_abs logRate, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hlog_bd 2
  have hmix_bd : |retirementLambdaRate φ c t u * logRate| ≤ c * σ / L := by
    unfold retirementLambdaRate
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hφ_lo]
    calc c * φ (u - t) * |logRate|
        ≤ c * 1 * (σ / L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφ_hi (le_of_lt hc)) hlog_bd (abs_nonneg _)
            (by positivity)
      _ = c * σ / L := by ring
  have hlam_bud_nn : 0 ≤ c * p + c * p_slope + c ^ 2 * p ^ 2 := by
    have h1 : 0 ≤ c * p := mul_nonneg (le_of_lt hc) hp_lo
    have h2 : 0 ≤ c * p_slope := mul_nonneg (le_of_lt hc) hps_lo
    have h3 : 0 ≤ c ^ 2 * p ^ 2 := mul_nonneg (sq_nonneg c) (sq_nonneg p)
    linarith
  have hlam_bud : c * p + c * p_slope + c ^ 2 * p ^ 2 ≤ (1 + C_φ) * c + c ^ 2 := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    have h1 : c * p ≤ c * 1 := mul_le_mul_of_nonneg_left hp_hi (le_of_lt hc)
    have h2 : c * p_slope ≤ c * C_φ := mul_le_mul_of_nonneg_left hps_hi (le_of_lt hc)
    have h3 : c ^ 2 * p ^ 2 ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg c)
    linarith
  exact ⟨hlam_rate, hq1, hq2, hq_ratios, ⟨hlog_bd, hcurv_bd, hlog2_bd, hmix_bd⟩,
    ⟨hlam_bud_nn, hlam_bud⟩⟩

/-- Theorem 4e (FTC total variation of nonincreasing retirement profiles, open overlap margin `5/4`,
and strict gap-finite-strip overlap with exact equality failure control):
1. FTC total variation for three `C¹` nonincreasing profiles `ξ, lam, q_prof` on `[start, u_d]`
   equals `2 (1 - lam_star) + 1 - q_final < 2 · env + 1` whenever `1 - lam_star ≤ env` and
   `q_final > 0`;
2. Open overlap margin `5 / 4` and strict rational inequalities `3/2 < 7/4`, `(3/4)(1/2) > 1/4`;
3. Strict gap-finite-strip overlap `Set.Ioo (gapLeft u0) (gapRight u0) ⊂
   Set.Ioo (exteriorLeft R_pow) (exteriorRight u0) ↔ 2 * u0 < 7 * R_pow / 4`, positive-slack
   parameterization, and exact equality failure control at `R_pow = 8 * u0 / 7`. -/
theorem rank7_variation_and_gap_strip_overlap
    (start u_d lam_star q_final env : ℝ)
    (hqf : 0 < q_final) (hslack : 1 - lam_star ≤ env)
    (ξ_p ξ_p' lam_p lam_p' q_p q_p' : ℝ → ℝ)
    (hξ_d : ∀ x ∈ Set.uIcc start u_d, HasDerivAt ξ_p (ξ_p' x) x)
    (hlam_d : ∀ x ∈ Set.uIcc start u_d, HasDerivAt lam_p (lam_p' x) x)
    (hq_d : ∀ x ∈ Set.uIcc start u_d, HasDerivAt q_p (q_p' x) x)
    (hξ_c : ContinuousOn ξ_p' (Set.uIcc start u_d))
    (hlam_c : ContinuousOn lam_p' (Set.uIcc start u_d))
    (hq_c : ContinuousOn q_p' (Set.uIcc start u_d))
    (hξ_np : ∀ x ∈ Set.uIcc start u_d, ξ_p' x ≤ 0)
    (hlam_np : ∀ x ∈ Set.uIcc start u_d, lam_p' x ≤ 0)
    (hq_np : ∀ x ∈ Set.uIcc start u_d, q_p' x ≤ 0)
    (hξ_s : ξ_p start = 1) (hlam_s : lam_p start = 1) (hq_s : q_p start = 1)
    (hξ_e : ξ_p u_d = lam_star) (hlam_e : lam_p u_d = lam_star) (hq_e : q_p u_d = q_final)
    (u0 R_pow pos_margin : ℝ) (hu0 : 0 < u0) :
    ((∫ x in start..u_d, |ξ_p' x|) + (∫ x in start..u_d, |lam_p' x|) +
        (∫ x in start..u_d, |q_p' x|) = 2 * (1 - lam_star) + (1 - q_final) ∧
      (2 * env + 1) - (2 * (1 - lam_star) + (1 - q_final)) = 2 * (env - (1 - lam_star)) + q_final ∧
      2 * (1 - lam_star) + (1 - q_final) < 2 * env + 1) ∧
    ((3 / 2 : ℝ) - 1 / 4 = 5 / 4 ∧ (3 / 2 : ℝ) < 7 / 4 ∧ (3 / 4 : ℝ) * (1 / 2) > 1 / 4) ∧
    (0 < gapRight u0 - gapLeft u0 ∧
      gapRight u0 = exteriorRight u0 ∧
      gapLeft u0 - exteriorLeft R_pow = (7 / 4 : ℝ) * R_pow - 2 * u0 ∧
      (Set.Ioo (gapLeft u0) (gapRight u0) ⊂ Set.Ioo (exteriorLeft R_pow) (exteriorRight u0) ↔
        2 * u0 < (7 / 4 : ℝ) * R_pow) ∧
      gapLeft u0 - exteriorLeft (8 * u0 / 7 + 4 * pos_margin / 7) = pos_margin ∧
      gapLeft u0 - exteriorLeft (8 * u0 / 7) = 0 ∧
      ¬ (Set.Ioo (gapLeft u0) (gapRight u0) ⊂
          Set.Ioo (exteriorLeft (8 * u0 / 7)) (exteriorRight u0))) := by
  have htv_one : ∀ (f f' : ℝ → ℝ),
      (∀ x ∈ Set.uIcc start u_d, HasDerivAt f (f' x) x) →
      ContinuousOn f' (Set.uIcc start u_d) →
      (∀ x ∈ Set.uIcc start u_d, f' x ≤ 0) →
      (∫ x in start..u_d, |f' x|) = f start - f u_d := by
    intro f f' hfd hfc hfnp
    have hcongr : (∫ x in start..u_d, |f' x|) = ∫ x in start..u_d, (-f' x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      exact abs_of_nonpos (hfnp x hx)
    rw [hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hfd hfc.intervalIntegrable]
    ring
  have htv_sum :
      (∫ x in start..u_d, |ξ_p' x|) + (∫ x in start..u_d, |lam_p' x|) +
        (∫ x in start..u_d, |q_p' x|) = 2 * (1 - lam_star) + (1 - q_final) := by
    rw [htv_one ξ_p ξ_p' hξ_d hξ_c hξ_np, htv_one lam_p lam_p' hlam_d hlam_c hlam_np,
      htv_one q_p q_p' hq_d hq_c hq_np, hξ_s, hlam_s, hq_s, hξ_e, hlam_e, hq_e]
    ring
  have htv_rem :
      (2 * env + 1) - (2 * (1 - lam_star) + (1 - q_final)) = 2 * (env - (1 - lam_star)) + q_final := by
    ring
  have htv_lt : 2 * (1 - lam_star) + (1 - q_final) < 2 * env + 1 := by linarith
  have hoverlap_iff :
      Set.Ioo (gapLeft u0) (gapRight u0) ⊂ Set.Ioo (exteriorLeft R_pow) (exteriorRight u0) ↔
        2 * u0 < (7 / 4 : ℝ) * R_pow := by
    unfold gapLeft gapRight exteriorLeft exteriorRight
    constructor
    · rintro ⟨hsub, hne⟩
      have hle : -(7 / 4 : ℝ) * R_pow ≤ -2 * u0 := by
        by_contra hlt
        push_neg at hlt
        have hlt2 : -2 * u0 < min (-(7 / 4 : ℝ) * R_pow) (-u0 / 2) :=
          lt_min hlt (by linarith)
        let z := (-2 * u0 + min (-(7 / 4 : ℝ) * R_pow) (-u0 / 2)) / 2
        have hz_in : z ∈ Set.Ioo (-2 * u0) (-u0 / 2) := by
          constructor
          · dsimp [z]; linarith
          · dsimp [z]; have := min_le_right (-(7 / 4 : ℝ) * R_pow) (-u0 / 2); linarith
        have hz_out := hsub hz_in
        have hmin_l := min_le_left (-(7 / 4 : ℝ) * R_pow) (-u0 / 2)
        have : z < -(7 / 4 : ℝ) * R_pow := by dsimp [z]; linarith
        linarith [hz_out.1]
      by_cases heq : -(7 / 4 : ℝ) * R_pow = -2 * u0
      · exfalso; apply hne; rw [heq]
      · have hlt : -(7 / 4 : ℝ) * R_pow < -2 * u0 := lt_of_le_of_ne hle heq
        linarith
    · intro hgt
      refine ⟨fun z hz => ⟨by linarith [hz.1], hz.2⟩, ?_⟩
      intro hsub2
      let w := (-(7 / 4 : ℝ) * R_pow + (-2 * u0)) / 2
      have hw_in : w ∈ Set.Ioo (-(7 / 4 : ℝ) * R_pow) (-u0 / 2) := by
        constructor <;> (dsimp [w]; linarith)
      have hw_in2 := hsub2 hw_in
      dsimp [w] at hw_in2
      linarith [hw_in2.1]
  have hmargin_pos : gapLeft u0 - exteriorLeft (8 * u0 / 7 + 4 * pos_margin / 7) = pos_margin := by
    unfold gapLeft exteriorLeft; ring
  have hmargin_eq : gapLeft u0 - exteriorLeft (8 * u0 / 7) = 0 := by
    unfold gapLeft exteriorLeft; ring
  have heq_fails :
      ¬ (Set.Ioo (gapLeft u0) (gapRight u0) ⊂
          Set.Ioo (exteriorLeft (8 * u0 / 7)) (exteriorRight u0)) := by
    unfold gapLeft gapRight exteriorLeft exteriorRight
    have h1 : -(7 / 4 : ℝ) * (8 * u0 / 7) = -2 * u0 := by ring
    rw [h1]
    exact lt_irrefl _
  exact ⟨⟨htv_sum, htv_rem, htv_lt⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by unfold gapLeft gapRight; linarith, rfl,
      by unfold gapLeft exteriorLeft; ring,
      hoverlap_iff, hmargin_pos, hmargin_eq, heq_fails⟩⟩

/-! ### Section 5: Master Return Theorem Wired Directly into `MatchedHistoryAssembly` -/

/-- Theorem 5 (Master return theorem for 4D nonspherical coframe budget, frozen Weyl stock lapse,
`ℓ = 1` stock operator, and Rank 7b blend/taper/overlap, wired directly into
`MatchedHistoryAssembly.matched_stock_collar_positive_ricci_and_early_schedule`):
Unifies ONE continuous integrable radial tail function `f_plus` on `(r0, ∞)` identified at the
collar radius `r_col = s * (1 - (x + y))` with the frozen Weyl slope `weylFixedLabelSlope`,
defines `B_plus = frozenStockLapse f_plus = exp(-∫_r^∞ f_+)`, proves via
`frozen_lapse_radial_ftc_and_shielded_collar_jets` that the shielded collar lapse `actual` matches
`B_plus` and its radial derivative `B_plus' = B_plus * f_plus` at `r_col`, and passes THAT EXACT
`N := actual r_col` and `N_r := deriv actual r_col` into
`matched_stock_collar_positive_ricci_and_early_schedule` (discharging `hslope` from the derived
uniform Weyl remainder bound) to yield strictly positive retarded-metric radial Ricci
`0 < warpedRicRR` and physical dilated Ricci `0 < warpedRicRR / M²`. -/
theorem matched_history_coframe_and_stock_master_return
    -- Part 1: 4D AL.1–AL.2 coframe data
    (X Z γ Ric_KN Ric_angular : ℝ)
    (known : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : 0 < X) (hZ : 0 < Z) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hknown : knownᵀ = known)
    (hSchur : ∀ y : Fin 2 → ℝ, y ≠ 0 →
      let mixed := alMixed X Z Ric_KN Ric_angular known
      let m0 : Fin 2 → ℝ := fun j => mixed 0 j
      let m1 : Fin 2 → ℝ := fun j => mixed 1 j
      2 * ((dotProduct m0 y) ^ 2 / X + (dotProduct m1 y) ^ 2 / Z) <
        dotProduct y (alAngularBlock X Z γ Ric_KN Ric_angular known *ᵥ y))
    -- Part 2: Unified frozen Weyl stock lapse + shielded collar + retarded Ricci wiring
    (a_s β s x y W : ℝ)
    (has : 0 < a_s) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq_half : x + y ≤ 1 / 2)
    (hr1 : 1 ≤ s * (1 - (x + y)))
    (hW_pos : 0 < W)
    (hq_decay : x + y ≤ W * (s * (1 - (x + y))) ^ (-1 - β))
    (hr_large : (((5 * a_s + 18) * W) / a_s) ^ (1 / (β - β / 2)) < s * (1 - (x + y)))
    (M R_base C_c C_r m : ℝ) (hM : 0 < M)
    (r0 : ℝ) (hr0 : r0 < s * (1 - (x + y)))
    (f_plus : ℝ → ℝ)
    (hf_int : MeasureTheory.IntegrableOn f_plus (Set.Ioi r0))
    (hf_cont : ContinuousOn f_plus (Set.Ioi r0))
    (hf_match : f_plus (s * (1 - (x + y))) = weylFixedLabelSlope a_s (β / 2) s x y)
    (ζ_out release χ loss : ℝ → ℝ) (χ' loss' : ℝ)
    (hχ : HasDerivAt χ χ' (s * (1 - (x + y))))
    (hloss : HasDerivAt loss loss' (s * (1 - (x + y))))
    (hζ0 : ζ_out (s * (1 - (x + y))) = 0)
    (hrel0 : release (s * (1 - (x + y))) = 0)
    (hζ' : HasDerivAt ζ_out 0 (s * (1 - (x + y))))
    (hrel' : HasDerivAt release 0 (s * (1 - (x + y))))
    -- Part 3: ℓ = 1 stock operator data
    (x_op B_op C_op M_op R_g0 ψ_tt : ℝ)
    (r_fn r_fn' ψ_fn ψ_fn' : ℝ → ℝ) (r_fn'' ψ_fn'' : ℝ)
    (hnbhd_op : ∀ᶠ ξ in nhds x_op,
      r_fn ξ ≠ 0 ∧ HasDerivAt r_fn (r_fn' ξ) ξ ∧ HasDerivAt ψ_fn (ψ_fn' ξ) ξ)
    (hr_fn'' : HasDerivAt r_fn' r_fn'' x_op) (hψ_fn'' : HasDerivAt ψ_fn' ψ_fn'' x_op)
    -- Part 4: Rank 7b blend, envelope & gap-finite-strip data
    (ε u_early U δ_u t_env u0 R_pow pos_margin : ℝ)
    (hε : 0 < ε) (hu_early : u_early < 0) (hU : 0 < U) (hδu : 0 < δ_u)
    (hu0 : 0 < u0) (hpm : 0 < pos_margin) :
    let r_col := s * (1 - (x + y))
    let slope := weylFixedLabelSlope a_s (β / 2) s x y
    let C_rem := (5 * a_s + 18) * W
    let B_plus := frozenStockLapse f_plus
    let actual := shieldedCollarLapse B_plus ζ_out release χ loss
    -- 1. Full 4D AL.1–AL.2 strict positivity on every nonzero v ∈ ℝ⁴
    (Matrix.trace (alAnisotropy known) = 0 ∧
      ∀ v : Fin 4 → ℝ, v ≠ 0 →
        0 < dotProduct v (alNormalizedBlock X Z γ Ric_KN Ric_angular known *ᵥ v)) ∧
    -- 2. Unified frozen Weyl slope → B_plus FTC → shielded collar actual → MatchedHistoryAssembly Ric_rr > 0
    (|slope - a_s * r_col ^ (-2 - β / 2)| ≤ C_rem * r_col ^ (-2 - β) ∧
      0 < slope ∧
      HasDerivAt B_plus (B_plus r_col * f_plus r_col) r_col ∧
      actual r_col = B_plus r_col ∧
      0 < actual r_col ∧
      HasDerivAt actual (B_plus r_col * f_plus r_col) r_col ∧
      deriv actual r_col = B_plus r_col * slope ∧
      warpedRicRR r_col R_base (actual r_col) (deriv actual r_col) C_c C_r =
        2 * deriv actual r_col / (r_col * actual r_col) ∧
      0 < warpedRicRR r_col R_base (actual r_col) (deriv actual r_col) C_c C_r ∧
      0 < warpedRicRR r_col R_base (actual r_col) (deriv actual r_col) C_c C_r / M ^ 2) ∧
    -- 3. Exact ℓ = 1 stock operator reduction
    ((ψ_tt - r_fn x_op *
        (deriv (fun ξ => (r_fn ξ) ^ 2 * deriv (fun y => ψ_fn y / r_fn y) ξ) x_op / (r_fn x_op) ^ 2) +
        B_op ^ 2 * C_op * (2 / (r_fn x_op) ^ 2 + M_op ^ 2 * R_g0 / 6) * ψ_fn x_op) - ψ_tt =
      -ψ_fn'' + (r_fn'' / r_fn x_op +
        B_op ^ 2 * C_op * (2 / (r_fn x_op) ^ 2 + M_op ^ 2 * R_g0 / 6)) * ψ_fn x_op) ∧
    -- 4. Rank 7b improper integrals, vanishing amplitude envelope, & gap-finite-strip overlap
    ((∫ u in Set.Iic (-U / 4), rank7Rate ε u) = 4 * ε / U ∧
      rank7AmplitudeEnvelope ε U t_env = 8 * ε / U + (ε / U ^ 2) * (t_env + U / 8) ∧
      Filter.Tendsto (fun V : ℝ => rank7AmplitudeEnvelope ε V t_env) Filter.atTop (nhds 0) ∧
      (Set.Ioo (gapLeft u0) (gapRight u0) ⊂ Set.Ioo (exteriorLeft R_pow) (exteriorRight u0) ↔
        2 * u0 < (7 / 4 : ℝ) * R_pow) ∧
      gapLeft u0 - exteriorLeft (8 * u0 / 7 + 4 * pos_margin / 7) = pos_margin ∧
      Set.Ioo (gapLeft u0) (gapRight u0) ⊂
        Set.Ioo (exteriorLeft (8 * u0 / 7 + 4 * pos_margin / 7)) (exteriorRight u0) ∧
      ¬ (Set.Ioo (gapLeft u0) (gapRight u0) ⊂
          Set.Ioo (exteriorLeft (8 * u0 / 7)) (exteriorRight u0))) := by
  intro r_col slope C_rem B_plus actual
  have hcoframe := al_nonspherical_coframe_block_and_schur_positivity
    X Z γ Ric_KN Ric_angular known hX hZ hγ0 hγ1 hknown
  have hk0 : 0 < β / 2 := by linarith
  have hk1 : β / 2 < 1 := by linarith
  have hkβ : β / 2 < β := by linarith
  have hxy_lt1 : x + y < 1 := by linarith
  have hr_pos : 0 < r_col := lt_of_lt_of_le zero_lt_one hr1
  have hC_rem_pos : 0 < C_rem := mul_pos (by linarith) hW_pos
  have hweyl_slope := weyl_seed_and_fixed_label_slope a_s (β / 2) s x y has hk0 hs hx hy hxy_lt1
  have hweyl_rem := weyl_frozen_slope_uniform_remainder_bound
    a_s (β / 2) β s x y W has hk0 hk1 hβ0 hs hx hy hq_half hr1 hq_decay
  -- Derive the FTC radial derivative of B_plus = exp(-∫_r^∞ f_+) at r_col and apply shielded collar jets
  have hBp_pos : 0 < B_plus r_col := Real.exp_pos _
  have hBp_deriv : HasDerivAt B_plus (B_plus r_col * f_plus r_col) r_col :=
    frozenStockLapse_hasDerivAt r0 r_col hr0 f_plus hf_int hf_cont
  have hftc_shield := frozen_lapse_radial_ftc_and_shielded_collar_jets
    r0 r_col hr0 f_plus hf_int hf_cont
    B_plus ζ_out release χ loss (B_plus r_col * f_plus r_col) χ' loss'
    hBp_pos hBp_deriv hχ hloss hζ0 hrel0 hζ' hrel'
  have hactual_eq : actual r_col = B_plus r_col := hftc_shield.2.2.1
  have hactual_pos : 0 < actual r_col := by rw [hactual_eq]; exact hBp_pos
  have hactual_deriv : HasDerivAt actual (B_plus r_col * f_plus r_col) r_col := hftc_shield.2.2.2
  have hactual_deriv_eq : deriv actual r_col = B_plus r_col * slope := by
    rw [hactual_deriv.deriv, hf_match]
  have hslope_floor :
      a_s * r_col ^ (-2 - β / 2) - C_rem * r_col ^ (-2 - β) ≤
        deriv actual r_col / actual r_col := by
    rw [hactual_deriv_eq, hactual_eq, mul_div_cancel_left₀ slope (ne_of_gt hBp_pos)]
    exact hweyl_rem.2.2.2.2.2.1
  -- Wire actual r_col and deriv actual r_col directly into MatchedHistoryAssembly
  have hcollar := matched_stock_collar_positive_ricci_and_early_schedule
    r_col M R_base (actual r_col) (deriv actual r_col) C_c C_r m hr_pos hM hactual_pos
    a_s C_rem (β / 2) β has hC_rem_pos hkβ hr_large hslope_floor
    ε u_early U δ_u hε hu_early hU (le_of_lt hδu)
  have hop := stock_operator_l1_radial_reduction
    x_op B_op C_op M_op R_g0 ψ_tt r_fn r_fn' ψ_fn ψ_fn' r_fn'' ψ_fn'' hnbhd_op hr_fn'' hψ_fn''
  have hrank7_int := rank7_improper_integrals_envelope_and_limit ε U t_env hε hU
  have hrank7_ov := rank7_variation_and_gap_strip_overlap
    0 0 1 1 1 zero_lt_one (by norm_num)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun x _ => hasDerivAt_const x (1 : ℝ)) (fun x _ => hasDerivAt_const x (1 : ℝ))
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    rfl rfl rfl rfl rfl rfl
    u0 R_pow pos_margin hu0
  have hrank7_ov_pos := rank7_variation_and_gap_strip_overlap
    0 0 1 1 1 zero_lt_one (by norm_num)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun x _ => hasDerivAt_const x (1 : ℝ)) (fun x _ => hasDerivAt_const x (1 : ℝ))
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    continuousOn_const continuousOn_const continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    rfl rfl rfl rfl rfl rfl
    u0 (8 * u0 / 7 + 4 * pos_margin / 7) pos_margin hu0
  have hstrict_pos : Set.Ioo (gapLeft u0) (gapRight u0) ⊂
      Set.Ioo (exteriorLeft (8 * u0 / 7 + 4 * pos_margin / 7)) (exteriorRight u0) :=
    hrank7_ov_pos.2.2.2.2.2.1.mpr (by linarith)
  exact ⟨⟨hcoframe.1, hcoframe.2.2.2.2.2.2.2.2.2 hSchur⟩,
    ⟨hweyl_rem.2.2.2.2.1, hweyl_slope.2.2.2.2.2.2,
      hBp_deriv, hactual_eq, hactual_pos, hactual_deriv, hactual_deriv_eq,
      hcollar.1.2.2.2.2.1, hcollar.2.1.2.2.1, hcollar.2.1.2.2.2⟩,
    hop.2.2,
    ⟨hrank7_int.2.1, hrank7_int.2.2.2.2.1, hrank7_int.2.2.2.2.2,
      hrank7_ov.2.2.2.2.2.1,
      hrank7_ov.2.2.2.2.2.2.1,
      hstrict_pos,
      hrank7_ov.2.2.2.2.2.2.2.2⟩⟩

#print axioms al_nonspherical_coframe_block_and_schur_positivity
#print axioms al_nonspherical_coframe_schur_sharp_negative_control
#print axioms weyl_seed_and_fixed_label_slope
#print axioms weyl_post_pulse_primitives_and_sublinear_decay
#print axioms weyl_frozen_slope_uniform_remainder_bound
#print axioms frozen_lapse_radial_ftc_and_shielded_collar_jets
#print axioms stock_operator_l1_radial_reduction
#print axioms rank7_blend_deriv_and_endpoint_jets
#print axioms rank7_improper_integrals_envelope_and_limit
#print axioms rank7_rate_monotonicity_c1_coefficients_and_ordering
#print axioms rank7_retirement_taper_and_majorants
#print axioms rank7_variation_and_gap_strip_overlap
#print axioms matched_history_coframe_and_stock_master_return

end SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
