import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SixBirdsBH.Singularity.EarlyRetardedSource
import SixBirdsBH.Singularity.EarlyRetardedCap
import SixBirdsBH.Singularity.EarlyRetardedMasks
import SixBirdsBH.Singularity.EarlyRetardedBase
import SixBirdsBH.Singularity.BondiRetirement
import SixBirdsBH.Singularity.LateRadialEscape
import SixBirdsBH.Singularity.LateGeodesicEnergy
import SixBirdsBH.Singularity.PreRetirementGeodesicEnergy
import SixBirdsBH.Singularity.JordanFormationBand
import SixBirdsBH.Singularity.FormingRayBracket
import SixBirdsBH.Singularity.FormingRayExistence

/-!
# Matched Four-Dimensional History: Early-Retarded Source/Cap/Masks/Base,
Late Radial Escape & Geodesic Energy Rates, and Forming Trapped Band / Ray Bracket / Ray Chart

Kernel-checked Lean 4 formalization of the exact matrix, calculus (`HasDerivAt`),
integration (`MeasureTheory.integral`), asymptotic (`Filter.Tendsto`), and rational-margin
identities supporting the matched four-dimensional black-hole history construction
(`prop:source`, `thm:history`), wired directly into the companion `Singularity` modules
(`EarlyRetardedSource`, `EarlyRetardedCap`, `EarlyRetardedMasks`, `EarlyRetardedBase`,
`BondiRetirement`, `LateRadialEscape`, `LateGeodesicEnergy`, `PreRetirementGeodesicEnergy`,
`JordanFormationBand`, `FormingRayBracket`, and `FormingRayExistence`).

## Contents
1. **Early-Retarded Source, Cap, Masks & Base:**
   - 4D null-frame trace reversal preserving `(T_00, T_11, T_01 + (T_22 + T_33)/2)` and
     exact `↔` tangent quarter-turn invariance forcing all four mixed entries and `T_23`
     to vanish and `T_33 = T_22`.
   - Exact rational crossed-NN/KK/mixed geometric decay powers, old/recent pure relative
     powers, base positive-degree losses, and direct wiring to `early_retarded_cap_telescope`
     at geometric ratio `2 ^ (-1/4)`.
   - Full 4D retarded & advanced causal cone quadratic forms, `HasDerivAt` forward seam
     crossing on `y = (v - v_*)/r^α = 2` in both null directions (wired to
     `early_retarded_seam_direction`), and literal retarded taper optical ratio (wired to
     `early_retarded_optical_product`).
   - Ordinary cone pullback `changeᵀ * metric * change` on both advanced and retarded charts,
     zero constant margin at `(ab, ac, ax) = (0, 0, 0)`, exact polynomial residuals with
     explicit L1 coefficient bounds (`3, 6, 11`), settled seam drift in both null directions,
     `HasDerivAt` of `r^(-α) (1 + log r)`, and `3/4 < α ⇒ 0 < α + α² - 1`.
   - Held-lapse inheritance `-ω² B_bar s_B' + B_+ = 0`, first-order (`HasDerivAt`) and
     second-order mass/coordinate compensation cancellations, point-split width exponents
     `1/2 - ν D > 3/8` & `b_0 - γ D ≥ b_0/2`, and `P^(-2)` physical area weighting.
2. **Late Radial Escape, Pre-Retirement & Late Geodesic Energy Rates:**
   - Fixed-radius waiting curve timelikeness (`g_00 / F² < 0`) across all five charts
     (advanced, diagonal, train, retired, retarded); outgoing tube chart match at `ζ = 1`;
     radial causal quadratic identity; settled-seam waiting direction and metric agreement.
   - Constant-`u` radial null Christoffel vector `[0, B'/B]` and exact `d_affine = B dr`
     geodesic equation via `HasDerivAt`; compactified `ℐ^+` unphysical boundary
     (`det = -1`, inverse `(1,1) = 0`); switch-coordinate and compact-wait identities;
     core bump integral `(γ b)³/3`, inner tube mass matching, weak inner mass bound `→ 0`
     as `b → ∞`, and improper exterior slope integral `∫_b^∞ r^(-2-k) = b^(-1-k)/(1+k)`.
   - Full 4D advanced & retarded geodesic Euler energy rate via `HasDerivAt` retaining both
     angular velocities `(θ_dot, φ_dot)` (wired to `exterior_geodesic_log_energy_rate`),
     outgoing seam derivative, normalized-lapse log derivative, seam time-multiplier matching,
     `∫_r^∞ s^(-3) = 1/(2 r²)`, ancient retarded splice rate, improper excess integral,
     exterior clock exponent gaps `> 0`, and compact-slab integral.
   - Full 4D late affine Euler energy rate via `HasDerivAt` retaining both angular velocities
     (wired to `late_geodesic_log_energy_rate`), cone factorization
     `(1 - ζ z)² - (z - ζ)² = (z - 1)(z + 1)(ζ - 1)(ζ + 1)`, regular-axis Cartesian factor,
     moving saturation `A(r)` weight & retimed inner-core loss derivatives, exterior
     compactness rate, and `8/(3b)` price.
3. **Forming Trapped Band, Ray Bracket & Ray Chart:**
   - Future-directed radial null pair, exact physical conformal area expansions
     `θ_+ = B C/r - F_0'/F_0`, `θ_- = -2/r` wired to `jordan_outgoing_plateau_rate` and
     `jordan_ingoing_plateau_rate`, and real nonminimal mean identity.
   - Exact rational forming-collar margins (`q_bound < 24/25`, anchor band separation,
     `collar_lower > 1/20`, `final_collar_lower > 1/20`), `HasDerivAt` of averaged collar and
     diffuse-stock corrected cap derivatives, BA.2 mass conservation & rate, `P_rep` three-piece
     shoulder with exact joins at `x = 1, 4` and strictly decreasing densities, and BA.3
     physical anchor `r = 2`, unit timelike tangent, and initial physical areal speed `-1`.
   - Linear delay annulus `C = δ - 2 m_other/r ≤ δ`, slow/fast advance budgets, literal
     fixed-lapse diffuse-reference mass perturbation & linear-in-`δ` velocity tuning, baseline
     `early_C_floor = 1/4`, and iterated Gronwall limit `a → 0⁺` then `K_1 → ∞`.
   - BA.2 regular even cubic mass coefficient & axis extension (`∂_δ field(0) = 0`),
     compactness margins & `[S - 4, S + 8] × [0, 6]` chart, and diffuse precursor speed deficit
     & pulse reserve `stock_cost = available/2` (wired to `forming_weak_precursor_radius` and
     `forming_diffuse_baseline_overshoot`).
4. **Master Return Theorem:** Bundles all components cleanly on standard axioms
   `[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace SixBirdsBH.Singularity

/-! ### Private Matrix/Vector Expansion Helpers -/

private lemma ext_mat2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  revert i j
  rw [Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩

private lemma ext_vec2 {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  revert i
  exact Fin.forall_fin_two.mpr ⟨h0, h1⟩

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨i, hi⟩
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma ext_mat4 {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i j : Fin 4, A i j = B i j) : A = B := by
  ext i j
  exact h i j

/-! ### Section 1: Early-Retarded Source (`verify_early_retarded_source`) -/

/-- Four-dimensional null-frame metric `diag(off-diag -1, 1, 1)`. -/
def nullFrameMetric4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Four-dimensional null-frame trace reversal `T - (Tr(g * T) / 2) • g`. -/
def nullTraceReverse4 (T : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  T - (Matrix.trace (nullFrameMetric4 * T) / 2) • nullFrameMetric4

/-- Tangent-sphere quarter-turn `diag(I_2, [[0, -1], [1, 0]])`. -/
def tangentQuarterTurn4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, -1;
     0, 0, 1, 0]

/-- In the 4D null frame, trace reversal leaves both radial null stress entries `T_00`, `T_11`
and the combined mixed/angular pressure `T_01 + (T_22 + T_33) / 2` invariant. -/
theorem early_retarded_null_trace_reversal_preserves_prices
    (T : Matrix (Fin 4) (Fin 4) ℝ) (hSym : Tᵀ = T) :
    nullTraceReverse4 T 0 0 = T 0 0 ∧
      nullTraceReverse4 T 1 1 = T 1 1 ∧
      nullTraceReverse4 T 0 1 + (nullTraceReverse4 T 2 2 + nullTraceReverse4 T 3 3) / 2 =
        T 0 1 + (T 2 2 + T 3 3) / 2 := by
  have h10 : T 1 0 = T 0 1 := by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) hSym
    simpa [Matrix.transpose_apply] using this
  simp only [nullTraceReverse4, nullFrameMetric4, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  refine ⟨by ring, by ring, ?_⟩
  rw [h10]
  ring

private lemma quarterTurn_conj_apply (T : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) i j =
      ∑ k : Fin 4, ∑ l : Fin 4,
        tangentQuarterTurn4 i k * T k l * tangentQuarterTurn4 j l := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- For a symmetric `4×4` stress tensor, invariance under a tangent-sphere quarter-turn
`Q T Qᵀ = T` holds if and only if all four mixed radial-angular entries and `T_23` vanish
and the two angular diagonal entries are equal (`T_33 = T_22`). -/
theorem early_retarded_quarter_turn_invariance_iff
    (T : Matrix (Fin 4) (Fin 4) ℝ) (hSym : Tᵀ = T) :
    tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ = T ↔
      T 0 2 = 0 ∧ T 0 3 = 0 ∧ T 1 2 = 0 ∧ T 1 3 = 0 ∧ T 2 3 = 0 ∧ T 3 3 = T 2 2 := by
  have hSymEntry : ∀ i j : Fin 4, T j i = T i j := fun i j => by
    have := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hSym
    simpa [Matrix.transpose_apply] using this
  constructor
  · intro hEq
    have h02 : (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) 0 2 = T 0 2 := by rw [hEq]
    have h03 : (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) 0 3 = T 0 3 := by rw [hEq]
    have h12 : (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) 1 2 = T 1 2 := by rw [hEq]
    have h13 : (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) 1 3 = T 1 3 := by rw [hEq]
    have h22 : (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) 2 2 = T 2 2 := by rw [hEq]
    have h23 : (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ) 2 3 = T 2 3 := by rw [hEq]
    rw [quarterTurn_conj_apply] at h02 h03 h12 h13 h22 h23
    simp only [tangentQuarterTurn4, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val] at h02 h03 h12 h13 h22 h23
    have h32 : T 3 2 = T 2 3 := hSymEntry 2 3
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h02, h03, h12, h13, h23, h33⟩
    have h20 : T 2 0 = 0 := (hSymEntry 0 2).trans h02
    have h30 : T 3 0 = 0 := (hSymEntry 0 3).trans h03
    have h21 : T 2 1 = 0 := (hSymEntry 1 2).trans h12
    have h31 : T 3 1 = 0 := (hSymEntry 1 3).trans h13
    have h32 : T 3 2 = 0 := (hSymEntry 2 3).trans h23
    apply ext_mat4
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      (refine forall_fin4 ?_ ?_ ?_ ?_ <;>
        (rw [quarterTurn_conj_apply]
         simp only [tangentQuarterTurn4, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
         linarith [h02, h03, h12, h13, h20, h30, h21, h31, h23, h32, h33]))

/-- Exact rational crossed-NN, crossed-KK, crossed-mixed, old/recent pure, and base
positive-degree decay exponents for the early-retarded detector source, together with the
valid geometric ratio `q = 2 ^ (-1/4) ∈ [0, 1)` feeding `early_retarded_cap_telescope`. -/
theorem early_retarded_crossed_and_base_decay_exponents :
    let loss : ℝ := 1 / 32
    let alphaMin : ℝ := 7 / 8
    let kMax : ℝ := 1 / 16
    let splitPower : ℝ := 3 / 2
    let decreasing : ℝ := -(1 / 2 : ℝ) + loss
    let risingMin : ℝ := alphaMin - 1 / 2
    let risingMax : ℝ := 1 / 2 + loss
    let nn0 : ℝ := -(5 / 2 : ℝ) + loss + decreasing
    let nn1 : ℝ := -(7 / 2 : ℝ) + loss + splitPower * risingMax
    let nn2 : ℝ := -(3 / 2 : ℝ) + loss + splitPower * decreasing
    let kkPower : ℝ := -alphaMin * (1 - kMax) + loss
    let mixed0 : ℝ := 1 - alphaMin * (3 - kMax) / 2 + loss
    let mixed1 : ℝ := -alphaMin * (1 - kMax) / 2 + loss
    let pureOldRel : ℝ := -(17 / 8 : ℝ) + 2
    let pureRecentRel : ℝ := -(7 / 2 : ℝ) + loss + 2
    let basePosKK : ℝ := kMax - 1 + loss
    let basePosMixed : ℝ := (kMax - 3) / 2 + loss + 1
    let q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    decreasing ≤ -(1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) ≤ risingMin ∧
      max (max nn0 nn1) nn2 < -2 ∧
      kkPower < 0 ∧
      max mixed0 mixed1 < 0 ∧
      kkPower ≤ -(1 / 4 : ℝ) ∧
      max (mixed0 - 1) (mixed1 - 1 / 2) ≤ -(1 / 4 : ℝ) ∧
      pureOldRel < 0 ∧
      pureRecentRel < 0 ∧
      basePosKK < 0 ∧
      basePosMixed < 0 ∧
      0 ≤ q ∧ q < 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact Real.rpow_nonneg (by norm_num) _
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

/-- Direct wiring of the `2 ^ (-1/4)` early-retarded geometric ratio into
`early_retarded_cap_telescope`. -/
theorem early_retarded_source_telescope_at_quarter_ratio
    {cap : ℕ → ℝ} {pre post : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hBase : |cap 0| ≤ a)
    (hBefore : ∀ j < pre,
      |cap (j + 1) - cap j| ≤
        a * (((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j + ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (pre - 1 - j)))
    (hAfter : ∀ j < post,
      |cap (pre + j + 1) - cap (pre + j)| ≤ a * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ j) :
    |cap (pre + post)| ≤ a + 3 * a * (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  have hExp := early_retarded_crossed_and_base_decay_exponents
  exact early_retarded_cap_telescope ha hExp.2.2.2.2.2.2.2.2.2.2.2.1
    hExp.2.2.2.2.2.2.2.2.2.2.2.2 hBase hBefore hAfter

/-! ### Section 2: Early-Retarded Cap, Masks & Base
(`verify_early_retarded_cap`, `verify_early_retarded_masks`, `verify_early_retarded_base`) -/

/-- `2×2` retarded radial metric `[[-B^2 C, -B], [-B, 0]]`. -/
def retardedMetric2 (B C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-B ^ 2 * C, -B;
     -B, 0]

/-- `2×2` advanced radial metric `[[-B^2 C, B], [B, 0]]`. -/
def advancedMetric2 (B C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-B ^ 2 * C, B;
     B, 0]

/-- Full 4D exterior metric with `sign = -1` (retarded) or `sign = 1` (advanced),
retaining both spherical angular directions `(θ, φ)`. -/
def exteriorMetric4 (sign B C R sinTheta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-B ^ 2 * C, sign * B, 0, 0;
     sign * B, 0, 0, 0;
     0, 0, R ^ 2, 0;
     0, 0, 0, R ^ 2 * sinTheta ^ 2]

private lemma exteriorMetric4_quad (sign B C R sinTheta wDot rDot θDot φDot : ℝ) :
    (![wDot, rDot, θDot, φDot] ⬝ᵥ
        (exteriorMetric4 sign B C R sinTheta).mulVec ![wDot, rDot, θDot, φDot]) =
      -B ^ 2 * C * wDot ^ 2 + 2 * sign * B * wDot * rDot +
        R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, exteriorMetric4, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- Exact 4D retarded and advanced causal cone quadratic forms, plus the resulting radial
velocity bounds feeding `early_retarded_cone_price` and `early_retarded_seam_direction`. -/
theorem early_retarded_cap_causal_cones_4d
    (B C R sinTheta du dv dr θDot φDot : ℝ) :
    let angSq : ℝ := θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2
    let vRet : Fin 4 → ℝ := ![du, dr, θDot, φDot]
    let vAdv : Fin 4 → ℝ := ![dv, dr, θDot, φDot]
    (vRet ⬝ᵥ (exteriorMetric4 (-1) B C R sinTheta).mulVec vRet =
        -2 * B * du * (dr + B * C * du / 2) + R ^ 2 * angSq) ∧
      (vAdv ⬝ᵥ (exteriorMetric4 1 B C R sinTheta).mulVec vAdv =
        2 * B * dv * (dr - B * C * dv / 2) + R ^ 2 * angSq) ∧
      (![du, dr] ⬝ᵥ (retardedMetric2 B C).mulVec ![du, dr] + R ^ 2 * angSq =
        -2 * B * du * (dr + B * C * du / 2) + R ^ 2 * angSq) ∧
      (![dv, dr] ⬝ᵥ (advancedMetric2 B C).mulVec ![dv, dr] + R ^ 2 * angSq =
        2 * B * dv * (dr - B * C * dv / 2) + R ^ 2 * angSq) ∧
      (0 < B → 0 < du → vRet ⬝ᵥ (exteriorMetric4 (-1) B C R sinTheta).mulVec vRet ≤ 0 →
        -(B * C * du) / 2 ≤ dr) ∧
      (0 < B → 0 < dv → vAdv ⬝ᵥ (exteriorMetric4 1 B C R sinTheta).mulVec vAdv ≤ 0 →
        dr ≤ B * C * dv / 2) := by
  dsimp only
  have hRet4 :
      (![du, dr, θDot, φDot] ⬝ᵥ
          (exteriorMetric4 (-1) B C R sinTheta).mulVec ![du, dr, θDot, φDot]) =
        -2 * B * du * (dr + B * C * du / 2) + R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by
    rw [exteriorMetric4_quad]
    ring
  have hAdv4 :
      (![dv, dr, θDot, φDot] ⬝ᵥ
          (exteriorMetric4 1 B C R sinTheta).mulVec ![dv, dr, θDot, φDot]) =
        2 * B * dv * (dr - B * C * dv / 2) + R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by
    rw [exteriorMetric4_quad]
    ring
  have hRet2 :
      (![du, dr] ⬝ᵥ (retardedMetric2 B C).mulVec ![du, dr]) +
          R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) =
        -2 * B * du * (dr + B * C * du / 2) + R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, retardedMetric2, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hAdv2 :
      (![dv, dr] ⬝ᵥ (advancedMetric2 B C).mulVec ![dv, dr]) +
          R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) =
        2 * B * dv * (dr - B * C * dv / 2) + R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, advancedMetric2, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  refine ⟨hRet4, hAdv4, hRet2, hAdv2, ?_, ?_⟩
  · intro hB hdu hCausal
    rw [hRet4] at hCausal
    have hAng : 0 ≤ R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by positivity
    have hProd : 0 ≤ 2 * B * du * (dr + B * C * du / 2) := by linarith
    have hFactor : 0 ≤ dr + B * C * du / 2 :=
      nonneg_of_mul_nonneg_right hProd (by positivity)
    linarith
  · intro hB hdv hCausal
    rw [hAdv4] at hCausal
    have hAng : 0 ≤ R ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by positivity
    have hProd : 2 * B * dv * (dr - B * C * dv / 2) ≤ 0 := by linarith
    have hFactor : dr - B * C * dv / 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hProd (by positivity)
    linarith

/-- Directional derivative (`HasDerivAt`) of the splice label `y = (v - v_*) / r^α` at the
exact `y = 2` seam `v = v_* + 2 R^α`, covering both null directions (`dr = B C dv / 2` and
`dv = 0`) and wiring directly into `early_retarded_seam_direction`. -/
theorem early_retarded_cap_seam_crossing
    {R α B C vStar dv dr : ℝ} (hR : 0 < R) (hα : 0 < α) :
    let splice : ℝ → ℝ := fun s => ((vStar + 2 * R ^ α + s * dv) - vStar) / (R + s * dr) ^ α
    HasDerivAt splice ((dv - 2 * α * R ^ (α - 1) * dr) / R ^ α) 0 ∧
      (dr = B * C * dv / 2 →
        (dv - 2 * α * R ^ (α - 1) * dr) / R ^ α =
          dv * (1 - α * B * C * R ^ (α - 1)) / R ^ α) ∧
      (dv = 0 →
        (dv - 2 * α * R ^ (α - 1) * dr) / R ^ α = -(2 * α * dr / R)) ∧
      (1 ≤ R → α < 1 → B * C ≤ 1 → 0 ≤ dv → dr ≤ B * C * dv / 2 →
        (dv = 0 → dr < 0) → 0 < deriv splice 0) := by
  dsimp only
  have hRαPos : 0 < R ^ α := Real.rpow_pos_of_pos hR α
  have hNum : HasDerivAt (fun s : ℝ => (vStar + 2 * R ^ α + s * dv) - vStar) dv 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s * dv) dv 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const dv
    exact (h1.const_add (vStar + 2 * R ^ α)).sub_const vStar
  have hBase : HasDerivAt (fun s : ℝ => R + s * dr) dr 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dr).const_add R
  have hDen : HasDerivAt (fun s : ℝ => (R + s * dr) ^ α) (α * R ^ (α - 1) * dr) 0 := by
    have h0 : R + 0 * dr = R := by ring
    have hPow := Real.hasDerivAt_rpow_const (p := α) (Or.inl hR.ne')
    rw [← h0] at hPow
    simpa [h0, mul_assoc] using hPow.comp (0 : ℝ) hBase
  have hQuot : HasDerivAt
      (fun s : ℝ => ((vStar + 2 * R ^ α + s * dv) - vStar) / (R + s * dr) ^ α)
      ((dv - 2 * α * R ^ (α - 1) * dr) / R ^ α) 0 := by
    have h0 : R + 0 * dr = R := by ring
    have hDiv := hNum.div hDen (by rw [h0]; exact hRαPos.ne')
    convert hDiv using 1
    have hNum0 : vStar + 2 * R ^ α + 0 * dv - vStar = 2 * R ^ α := by ring
    rw [h0, hNum0]
    field_simp [hRαPos.ne']
  refine ⟨hQuot, ?_, ?_, ?_⟩
  · intro hdr
    rw [hdr]
    ring
  · intro hdv
    rw [hdv, zero_sub]
    have hPow : R ^ (α - 1) / R ^ α = R⁻¹ := by
      rw [← Real.rpow_sub hR, show (α - 1) - α = -1 by ring, Real.rpow_neg_one]
    calc
      -(2 * α * R ^ (α - 1) * dr) / R ^ α = -(2 * α * dr * (R ^ (α - 1) / R ^ α)) := by ring
      _ = -(2 * α * dr * R⁻¹) := by rw [hPow]
      _ = -(2 * α * dr / R) := by rw [div_eq_mul_inv]
  · intro hR1 hα1 hBC hdv hCone hIngoing
    rw [hQuot.deriv]
    exact div_pos (early_retarded_seam_direction hR1 hα hα1 hBC hdv hCone hIngoing) hRαPos

/-- Literal retarded taper optical ratio identity (matching the exact optical factor bounded by
`early_retarded_optical_product`). -/
theorem early_retarded_cap_taper_optical_ratio
    {R mPlus depth delta zetaChi : ℝ} (hC : 1 - 2 * mPlus / R ≠ 0) :
    let a : ℝ := 1 - delta * zetaChi
    let Cstock : ℝ := 1 - 2 * mPlus / R
    Real.exp (-a * depth) * (1 - 2 * a * mPlus / R) / (Real.exp (-depth) * Cstock) =
      Real.exp (delta * zetaChi * depth) *
        (1 + delta * zetaChi * (2 * mPlus / (R * Cstock))) := by
  dsimp only
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 1
  · congr 1
    ring
  · apply (div_eq_iff hC).2
    have hCancel : 2 * mPlus / (R * (1 - 2 * mPlus / R)) * (1 - 2 * mPlus / R) = 2 * mPlus / R := by
      rw [← div_div, div_mul_cancel₀ _ hC]
    rw [add_mul, one_mul, mul_assoc (delta * zetaChi), hCancel]
    ring

/-- Same-cap end-to-end return bridging the 4D retarded causal cone
(`early_retarded_cap_causal_cones_4d`) and the literal retarded taper optical ratio
(`early_retarded_cap_taper_optical_ratio`) directly into `early_retarded_optical_product`
and `early_retarded_cone_price` on the SAME cap radius `R` and clock `u` — deriving
`hOptical` rather than assuming it. -/
theorem early_retarded_cap_cone_and_optical_return
    {u R m maxMass depth lapseCap c zetaChi sinTheta du dr dV θDot φDot
      epsilon cAge : ℝ}
    (hR1 : 1 ≤ R) (hm : 0 ≤ m) (hmCap : m ≤ maxMass)
    (hd : 0 ≤ depth) (hdCap : depth ≤ lapseCap / R)
    (hc : 0 < c) (hC : c ≤ 1 - 2 * m / R)
    (hu : u < 0) (hEps : 0 ≤ epsilon) (hDeltaLe : epsilon / (-u) ≤ 1)
    (hZeta : zetaChi ∈ Icc 0 1)
    (hcAge : 0 < cAge) (hRAge : cAge * (-u) ≤ R) (hdu : 0 < du)
    (hCausal4 :
      let delta := epsilon / (-u)
      let a := 1 - delta * zetaChi
      let B := Real.exp (-a * depth)
      let C := 1 - 2 * a * m / R
      ![du, dr, θDot, φDot] ⬝ᵥ
        (exteriorMetric4 (-1) B C R sinTheta).mulVec ![du, dr, θDot, φDot] ≤ 0)
    (hClock : dV = du + 2 / (Real.exp (-depth) * (1 - 2 * m / R)) * dr) :
    let delta := epsilon / (-u)
    let a := 1 - delta * zetaChi
    let B := Real.exp (-a * depth)
    let C := 1 - 2 * a * m / R
    let stockProduct := Real.exp (-depth) * (1 - 2 * m / R)
    let K := Real.exp lapseCap * (lapseCap + 2 * maxMass / c)
    (B * C / stockProduct =
      Real.exp (delta * zetaChi * depth) *
        (1 + delta * zetaChi * (2 * m / (R * (1 - 2 * m / R))))) ∧
      (B * C / stockProduct - 1 ≤ K * (epsilon / (-u)) / R) ∧
      (-((K * epsilon / cAge) * du / u ^ 2) ≤ dV) := by
  dsimp only at hCausal4 ⊢
  have hNegU : 0 < -u := neg_pos.mpr hu
  have hDelta : epsilon / (-u) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hEps hNegU.le, hDeltaLe⟩
  have hCpos : 0 < 1 - 2 * m / R := hc.trans_le hC
  have hStockPos : 0 < Real.exp (-depth) * (1 - 2 * m / R) := mul_pos (Real.exp_pos _) hCpos
  have hRpos : 0 < R := by linarith
  have hLapseNonneg : 0 ≤ lapseCap := by
    simpa using (le_div_iff₀ hRpos).mp (hd.trans hdCap)
  have hMaxMassNonneg : 0 ≤ maxMass := hm.trans hmCap
  have hKnonneg : 0 ≤ Real.exp lapseCap * (lapseCap + 2 * maxMass / c) := by positivity
  have hBpos : 0 < Real.exp (-(1 - epsilon / (-u) * zetaChi) * depth) := Real.exp_pos _
  have hRatio := early_retarded_cap_taper_optical_ratio (R := R) (mPlus := m) (depth := depth)
    (delta := epsilon / (-u)) (zetaChi := zetaChi) hCpos.ne'
  dsimp only at hRatio
  have hOpt := early_retarded_optical_product hR1 hm hmCap hd hdCap hc hC hDelta hZeta
  have hCone : -(Real.exp (-(1 - epsilon / (-u) * zetaChi) * depth) *
      (1 - 2 * (1 - epsilon / (-u) * zetaChi) * m / R) * du) / 2 ≤ dr :=
    (early_retarded_cap_causal_cones_4d
      (Real.exp (-(1 - epsilon / (-u) * zetaChi) * depth))
      (1 - 2 * (1 - epsilon / (-u) * zetaChi) * m / R)
      R sinTheta du 0 dr θDot φDot).2.2.2.2.1 hBpos hdu hCausal4
  have hPrice := early_retarded_cone_price hu hcAge hRAge hKnonneg hEps hStockPos hdu.le
    hCone hClock hOpt
  exact ⟨hRatio, hOpt, hPrice⟩

/-- Change-of-coordinates matrix to the weak ordinary chart on the advanced side. -/
def toAdvancedOrdinary2 (Γ x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / Γ, x / Γ;
     0, 1]

/-- Change-of-coordinates matrix to the weak ordinary chart on the retarded side. -/
def toRetardedOrdinary2 (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -x;
     0, 1]

/-- Common weak ordinary-cone `2×2` matrix shared by both early-cap charts. -/
def weakOrdinaryMetric2 (sign lapse product x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let err := product * x - 1
  !![-lapse * product, sign * lapse * err;
     sign * lapse * err, lapse * x * (1 - err)]

/-- Both actual cap charts pull back to the identical weak ordinary-cone matrix form
`weakOrdinaryMetric2` (with `sign = -1` on the advanced chart and `sign = 1` on the retarded
chart). -/
theorem early_retarded_masks_ordinary_cone_pullback
    {B C x Γ : ℝ} (hΓ : Γ ≠ 0) :
    (toAdvancedOrdinary2 Γ x)ᵀ * advancedMetric2 B C * (toAdvancedOrdinary2 Γ x) =
        weakOrdinaryMetric2 (-1) (B / Γ) ((B / Γ) * C) x ∧
      (toRetardedOrdinary2 x)ᵀ * retardedMetric2 B C * (toRetardedOrdinary2 x) =
        weakOrdinaryMetric2 1 B (B * C) x := by
  constructor
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, toAdvancedOrdinary2, advancedMetric2,
        weakOrdinaryMetric2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      field_simp [hΓ] <;> ring
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, toRetardedOrdinary2, retardedMetric2,
        weakOrdinaryMetric2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      ring

/-- Perturbed weak ordinary-cone matrix minus Minkowski `diag(-1, 1)` around
`(effective_lapse, effective_product, x_plus_prime) = (1 + ab, 1 + ac, 1 + ax)`. -/
def perturbedOrdinaryCone2 (sign ab ac ax : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  weakOrdinaryMetric2 sign (1 + ab) (1 + ac) (1 + ax) - !![-1, 0; 0, 1]

/-- The three weak error symbols `(ab, ac, ax)` consume zero constant cone margin, satisfy exact
polynomial expansions in every matrix entry, and obey the explicit L1 residual coefficient bounds
`(3, 6, 6, 11)` (uniformly bounded by `11 * ε` when `|ab|, |ac|, |ax| ≤ ε ≤ 1`). -/
theorem early_retarded_masks_perturbed_cone_margin
    {sign ab ac ax ε : ℝ} (hSign : |sign| = 1) :
    perturbedOrdinaryCone2 sign 0 0 0 = 0 ∧
      perturbedOrdinaryCone2 sign ab ac ax 0 0 = -(ab + ac + ab * ac) ∧
      perturbedOrdinaryCone2 sign ab ac ax 0 1 =
        sign * (ac + ax + ac * ax + ab * ac + ab * ax + ab * ac * ax) ∧
      perturbedOrdinaryCone2 sign ab ac ax 1 0 = perturbedOrdinaryCone2 sign ab ac ax 0 1 ∧
      perturbedOrdinaryCone2 sign ab ac ax 1 1 =
        ab - ac - ab * ac - 2 * ac * ax - 2 * ab * ac * ax -
          ax ^ 2 - ab * ax ^ 2 - ac * ax ^ 2 - ab * ac * ax ^ 2 ∧
      (0 ≤ ε → ε ≤ 1 → |ab| ≤ ε → |ac| ≤ ε → |ax| ≤ ε →
        |perturbedOrdinaryCone2 sign ab ac ax 0 0| ≤ 3 * ε ∧
        |perturbedOrdinaryCone2 sign ab ac ax 0 1| ≤ 6 * ε ∧
        |perturbedOrdinaryCone2 sign ab ac ax 1 0| ≤ 6 * ε ∧
        |perturbedOrdinaryCone2 sign ab ac ax 1 1| ≤ 11 * ε ∧
        ∀ i j, |perturbedOrdinaryCone2 sign ab ac ax i j| ≤ 11 * ε) := by
  have hZero : perturbedOrdinaryCone2 sign 0 0 0 = 0 := by
    apply ext_mat2 <;>
      simp only [perturbedOrdinaryCone2, weakOrdinaryMetric2, Matrix.sub_apply, Matrix.zero_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> ring
  have h00 : perturbedOrdinaryCone2 sign ab ac ax 0 0 = -(ab + ac + ab * ac) := by
    simp only [perturbedOrdinaryCone2, weakOrdinaryMetric2, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    ring
  have h01 : perturbedOrdinaryCone2 sign ab ac ax 0 1 =
      sign * (ac + ax + ac * ax + ab * ac + ab * ax + ab * ac * ax) := by
    simp only [perturbedOrdinaryCone2, weakOrdinaryMetric2, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h10 : perturbedOrdinaryCone2 sign ab ac ax 1 0 = perturbedOrdinaryCone2 sign ab ac ax 0 1 := by
    simp only [perturbedOrdinaryCone2, weakOrdinaryMetric2, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h11 : perturbedOrdinaryCone2 sign ab ac ax 1 1 =
      ab - ac - ab * ac - 2 * ac * ax - 2 * ab * ac * ax -
        ax ^ 2 - ab * ax ^ 2 - ac * ax ^ 2 - ab * ac * ax ^ 2 := by
    simp only [perturbedOrdinaryCone2, weakOrdinaryMetric2, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  refine ⟨hZero, h00, h01, h10, h11, ?_⟩
  intro hε0 hε1 hab hac hax
  have hεSq : ε ^ 2 ≤ ε := by nlinarith
  have hbc : |ab * ac| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul hab hac (abs_nonneg _) hε0).trans (by simpa [sq] using hεSq)
  have hbx : |ab * ax| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul hab hax (abs_nonneg _) hε0).trans (by simpa [sq] using hεSq)
  have hcx : |ac * ax| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul hac hax (abs_nonneg _) hε0).trans (by simpa [sq] using hεSq)
  have hxx : |ax ^ 2| ≤ ε := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hax 2).trans hεSq
  have hbcx : |ab * ac * ax| ≤ ε := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hab hac (abs_nonneg _) hε0
    have h2 := mul_le_mul h1 hax (abs_nonneg _) (mul_nonneg hε0 hε0)
    exact h2.trans (by nlinarith)
  have hbxx : |ab * ax ^ 2| ≤ ε := by
    rw [abs_mul, abs_pow]
    have h1 := mul_le_mul hab (pow_le_pow_left₀ (abs_nonneg _) hax 2) (by positivity) hε0
    exact h1.trans (by nlinarith)
  have hcxx : |ac * ax ^ 2| ≤ ε := by
    rw [abs_mul, abs_pow]
    have h1 := mul_le_mul hac (pow_le_pow_left₀ (abs_nonneg _) hax 2) (by positivity) hε0
    exact h1.trans (by nlinarith)
  have hbcxx : |ab * ac * ax ^ 2| ≤ ε := by
    rw [abs_mul, abs_mul, abs_pow]
    have h1 := mul_le_mul hab hac (abs_nonneg _) hε0
    have h2 := mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hax 2) (by positivity)
      (mul_nonneg hε0 hε0)
    exact h2.trans (by nlinarith)
  have hb00 : |perturbedOrdinaryCone2 sign ab ac ax 0 0| ≤ 3 * ε := by
    rw [h00, abs_neg]
    have h1 := abs_add_le (ab + ac) (ab * ac)
    have h2 := abs_add_le ab ac
    linarith
  have hb01 : |perturbedOrdinaryCone2 sign ab ac ax 0 1| ≤ 6 * ε := by
    rw [h01, abs_mul, hSign, one_mul]
    have h1 := abs_add_le (ac + ax + ac * ax + ab * ac + ab * ax) (ab * ac * ax)
    have h2 := abs_add_le (ac + ax + ac * ax + ab * ac) (ab * ax)
    have h3 := abs_add_le (ac + ax + ac * ax) (ab * ac)
    have h4 := abs_add_le (ac + ax) (ac * ax)
    have h5 := abs_add_le ac ax
    linarith
  have hb10 : |perturbedOrdinaryCone2 sign ab ac ax 1 0| ≤ 6 * ε := by
    rw [h10]
    exact hb01
  have hb11 : |perturbedOrdinaryCone2 sign ab ac ax 1 1| ≤ 11 * ε := by
    rw [h11]
    have h1 := abs_sub (ab - ac - ab * ac - 2 * ac * ax - 2 * ab * ac * ax -
        ax ^ 2 - ab * ax ^ 2 - ac * ax ^ 2) (ab * ac * ax ^ 2)
    have h2 := abs_sub (ab - ac - ab * ac - 2 * ac * ax - 2 * ab * ac * ax -
        ax ^ 2 - ab * ax ^ 2) (ac * ax ^ 2)
    have h3 := abs_sub (ab - ac - ab * ac - 2 * ac * ax - 2 * ab * ac * ax - ax ^ 2)
        (ab * ax ^ 2)
    have h4 := abs_sub (ab - ac - ab * ac - 2 * ac * ax - 2 * ab * ac * ax) (ax ^ 2)
    have h5 := abs_sub (ab - ac - ab * ac - 2 * ac * ax) (2 * ab * ac * ax)
    have h6 := abs_sub (ab - ac - ab * ac) (2 * ac * ax)
    have h7 := abs_sub (ab - ac) (ab * ac)
    have h8 := abs_sub ab ac
    have h2cx : |2 * ac * ax| ≤ 2 * ε := by
      rw [show 2 * ac * ax = 2 * (ac * ax) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2bcx : |2 * ab * ac * ax| ≤ 2 * ε := by
      rw [show 2 * ab * ac * ax = 2 * (ab * ac * ax) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  refine ⟨hb00, hb01, hb10, hb11, ?_⟩
  rw [Fin.forall_fin_two]
  exact ⟨Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩,
    Fin.forall_fin_two.mpr ⟨by linarith, hb11⟩⟩

/-- Settled seam drift in both null directions, `HasDerivAt` of the weak-symbol envelope
`r ^ (-α) * (1 + log r)`, and strict unsettled integrated loss exponent margin for `α > 3/4`. -/
theorem early_retarded_masks_seam_drift_and_symbol
    {B C x Γ α face r du dr : ℝ} (hΓ : Γ ≠ 0) (hr : 0 < r) :
    let faceRate : ℝ := (du + 2 * x * dr) / Γ - α * face * r ^ (α - 1) * dr
    (dr = -(B * C * du) / 2 →
      faceRate = (1 - x * B * C) * du / Γ + α * face * r ^ (α - 1) * B * C * du / 2) ∧
      (du = 0 →
        faceRate = (2 * x / Γ - α * face * r ^ (α - 1)) * dr) ∧
      HasDerivAt (fun s : ℝ => s ^ (-α) * (1 + Real.log s))
        (r ^ (-α - 1) * (1 - α * (1 + Real.log r))) r ∧
      (3 / 4 < α → 0 < α + α ^ 2 - 1 ∧ 1 - α ^ 2 < α) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hdr
    rw [hdr]
    field_simp [hΓ]
    ring
  · intro hdu
    rw [hdu]
    field_simp [hΓ]
    ring
  · have hPow : HasDerivAt (fun s : ℝ => s ^ (-α)) ((-α) * r ^ (-α - 1)) r := by
      simpa using Real.hasDerivAt_rpow_const (p := -α) (Or.inl hr.ne')
    have hLog : HasDerivAt (fun s : ℝ => 1 + Real.log s) r⁻¹ r := by
      simpa using (Real.hasDerivAt_log hr.ne').const_add 1
    have hProd := hPow.mul hLog
    convert hProd using 1
    have hMulInv : r ^ (-α) * r⁻¹ = r ^ (-α - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]
      congr 1
    calc
      r ^ (-α - 1) * (1 - α * (1 + Real.log r)) =
          (-α) * r ^ (-α - 1) * (1 + Real.log r) + r ^ (-α - 1) := by ring
      _ = (-α) * r ^ (-α - 1) * (1 + Real.log r) + r ^ (-α) * r⁻¹ := by rw [hMulInv]
  · intro hα
    have hPos : 0 < α + α ^ 2 - 1 := by nlinarith [sq_nonneg (α - 3 / 4)]
    exact ⟨hPos, by linarith⟩

/-- Held-lapse inheritance `-ω² B_bar s_B' + B_+ = 0`, exact first-order (`HasDerivAt`) and
second-order mass/coordinate compensation cancellation, point-split width exponents
`1/2 - ν D > 3/8` & `b_0 - γ D ≥ b_0/2`, and `P ^ (-2)` physical area weighting. -/
theorem early_retarded_base_lapse_compensation_and_width
    {r sB BPlus BBar X B L m blend P1 P1x D b0 P hbar stressDiv : ℝ}
    (hr : 0 < r) (hsB : 0 < sB) (hBBar : 0 < BBar)
    (hX : 0 < X) (hD : 0 ≤ D) (hb0 : 0 ≤ b0) (hP : 0 < P) :
    let sB' : ℝ := (BPlus / r ^ 2) / (BBar / sB ^ 2)
    let ω : ℝ := r / sB
    let timeChange : ℝ := 2 * P1 / X - P1x
    let radialChange : ℝ := P1x - P1 / X
    let ν : ℝ := 1 / (8 * (D + 1))
    let γ : ℝ := b0 / (2 * (D + 1))
    (-ω ^ 2 * BBar * sB' + BPlus = 0) ∧
      HasDerivAt (fun m' : ℝ => (retardedMetric2 B (1 - 2 * m' / X)) 0 0)
        (2 * B ^ 2 / X) m ∧
      HasDerivAt (fun b' : ℝ => ![1, b' * L] ⬝ᵥ
        (retardedMetric2 B (1 - 2 * m / X)).mulVec ![1, b' * L]) (-2 * B * L) blend ∧
      ((2 * B ^ 2 / X) * X * L / B + (-2 * B * L) = 0) ∧
      (-2 * B ^ 2 * timeChange - 2 * B ^ 2 * radialChange + 2 * B ^ 2 * P1 / X = 0) ∧
      (timeChange + P1x - 2 * P1 / X = 0) ∧
      (3 / 8 < 1 / 2 - ν * D) ∧
      (b0 / 2 ≤ b0 - γ * D) ∧
      ((P * X) ^ 2 * (hbar * P ^ (-(4 : ℝ)) * stressDiv) =
        hbar * P ^ (-(2 : ℝ)) * X ^ 2 * stressDiv) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hr.ne', hsB.ne', hBBar.ne']
    ring
  · have hEq : (fun m' : ℝ => (retardedMetric2 B (1 - 2 * m' / X)) 0 0) =
        fun m' : ℝ => -B ^ 2 * (1 - 2 * m' / X) := by
      ext m'
      simp [retardedMetric2]
    rw [hEq]
    have hLin : HasDerivAt (fun m' : ℝ => 1 - 2 * m' / X) (-(2 / X)) m := by
      have h1 : HasDerivAt (fun m' : ℝ => 2 * m' / X) (2 / X) m := by
        simpa [mul_div_assoc] using ((hasDerivAt_id m).const_mul (2 : ℝ)).div_const X
      simpa using h1.const_sub 1
    convert hLin.const_mul (-B ^ 2) using 1
    ring
  · have hEq : (fun b' : ℝ => ![1, b' * L] ⬝ᵥ
          (retardedMetric2 B (1 - 2 * m / X)).mulVec ![1, b' * L]) =
        fun b' : ℝ => -(B ^ 2 * (1 - 2 * m / X)) - (2 * B * L) * b' := by
      ext b'
      simp only [dotProduct, Matrix.mulVec, retardedMetric2, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hEq]
    have h1 : HasDerivAt (fun b' : ℝ => (2 * B * L) * b') (2 * B * L) blend := by
      simpa using (hasDerivAt_id blend).const_mul (2 * B * L)
    convert h1.const_sub (-(B ^ 2 * (1 - 2 * m / X))) using 1
    ring
  · field_simp [hX.ne']
    ring
  · field_simp [hX.ne']
    ring
  · ring
  · have hD1 : 0 < D + 1 := by linarith
    have hFrac : 1 / (8 * (D + 1)) * D < 1 / 8 := by
      rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  · have hD1 : 0 < D + 1 := by linarith
    have hFrac : b0 / (2 * (D + 1)) * D ≤ b0 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · have hPow : P ^ (2 : ℝ) * P ^ (-(4 : ℝ)) = P ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hP]
      norm_num
    calc
      (P * X) ^ 2 * (hbar * P ^ (-(4 : ℝ)) * stressDiv) =
          hbar * (P ^ (2 : ℝ) * P ^ (-(4 : ℝ))) * X ^ 2 * stressDiv := by
        rw [Real.rpow_ofNat]
        ring
      _ = hbar * P ^ (-(2 : ℝ)) * X ^ 2 * stressDiv := by rw [hPow]

/-! ### Section 3: Late Radial Escape (`verify_late_radial_escape`) -/

/-- `2×2` diagonal metric `diag(-B^2 C, 1/C)`. -/
def diagonalMetric2 (B C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-B ^ 2 * C, 0;
     0, 1 / C]

/-- `2×2` train metric `diag(-N_train^2, B_train^2)`. -/
def trainMetric2 (Ntrain Btrain : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Ntrain ^ 2, 0;
     0, Btrain ^ 2]

/-- `2×2` retired regular chart metric with shift `d = ζ (1/(B C) - 1)`. -/
def retiredMetric2 (B C ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := ζ * (1 / (B * C) - 1)
  !![-B ^ 2 * C, -B ^ 2 * C * d;
     -B ^ 2 * C * d, 1 / C - B ^ 2 * C * d ^ 2]

/-- Jacobian `to_time = [[1, ζ], [0, 1]]` from `(u, r)` to `(t, r)` with `u = t - H(r)`, `H' = ζ`. -/
def toTime2 (ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, ζ;
     0, 1]

/-- Jacobian `from_advanced = [[V', -2/(B C)], [0, 1]]` across the settled seam `u = V(v) - 2 x_+(r)`. -/
def fromAdvanced2 (V' B C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![V', -2 / (B * C);
     0, 1]

/-- Clock reparametrization matrix `diag(V', 1)`. -/
def clockDiag2 (V' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![V', 0;
     0, 1]

/-- Radial compactification Jacobian `diag(1, -1/x^2)` for `x = 1/r`. -/
def compactify2 (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, -(1 / x ^ 2)]

/-- Fixed-radius waiting curve timelikeness across all five charts, exact outgoing tube match at
`ζ = 1`, radial causal quadratic identity in the actual late chart (wiring directly into
`late_radial_escape_curve`), and settled-seam waiting direction and metric agreement. -/
theorem late_escape_five_chart_waiting_and_matches
    {B C F Ntrain Btrain V' ζ uDot : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hF : 0 < F) (hN : 0 < Ntrain) :
    (advancedMetric2 B C 0 0 / F ^ 2 < 0) ∧
      (diagonalMetric2 B C 0 0 / F ^ 2 < 0) ∧
      (trainMetric2 Ntrain Btrain 0 0 / F ^ 2 < 0) ∧
      (retiredMetric2 B C ζ 0 0 / F ^ 2 < 0) ∧
      (retardedMetric2 B C 0 0 / F ^ 2 < 0) ∧
      ((toTime2 1)ᵀ * retiredMetric2 B C 1 * (toTime2 1) = retardedMetric2 B C) ∧
      (![uDot, 1] ⬝ᵥ ((toTime2 ζ)ᵀ * retiredMetric2 B C ζ * (toTime2 ζ)).mulVec ![uDot, 1] =
        -(B ^ 2 * C) * (uDot + ζ / (B * C)) ^ 2 + 1 / C) ∧
      ((fromAdvanced2 V' B C)ᵀ * retardedMetric2 B C * (fromAdvanced2 V' B C) =
        (clockDiag2 V')ᵀ * advancedMetric2 B C * (clockDiag2 V')) := by
  have hNegBC : -(B ^ 2 * C) / F ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hNegN : -(Ntrain ^ 2) / F ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine ⟨by simpa [advancedMetric2] using hNegBC,
    by simpa [diagonalMetric2] using hNegBC,
    by simpa [trainMetric2] using hNegN,
    by simpa [retiredMetric2] using hNegBC,
    by simpa [retardedMetric2] using hNegBC, ?_, ?_, ?_⟩
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, toTime2, retiredMetric2,
        retardedMetric2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      field_simp [hB.ne', hC.ne'] <;> ring
  · simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      toTime2, retiredMetric2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hB.ne', hC.ne']
    ring
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, fromAdvanced2, retardedMetric2,
        clockDiag2, advancedMetric2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      field_simp [hB.ne', hC.ne'] <;> ring

/-- Constant-`u` radial null Christoffel vector `[0, B'/B]` and exact `d_affine = B dr`
geodesic equation via `HasDerivAt`, compactified `ℐ^+` unphysical boundary (`det = -1`,
inverse `(1, 1) = 0`), and switch-coordinate / late compact-wait crossing identities. -/
theorem late_escape_radial_null_geodesic_and_scri_plus
    {B : ℝ → ℝ} {r B' C x rPos α v vStar uLate H delay : ℝ}
    (hBr : 0 < B r) (hdB : HasDerivAt B B' r)
    (hx : x ≠ 0) (hrPos : 0 < rPos) :
    let gInv : Matrix (Fin 2) (Fin 2) ℝ := !![0, -(1 / B r); -(1 / B r), C]
    let boundary : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (retardedMetric2 (B r) C * gInv = 1 ∧ gInv * retardedMetric2 (B r) C = 1) ∧
      HasDerivAt (fun s => retardedMetric2 (B s) C 0 1) (-B') r ∧
      HasDerivAt (fun s => retardedMetric2 (B s) C 1 1) 0 r ∧
      gInv.mulVec ![-B', 0] = ![0, B' / B r] ∧
      HasDerivAt (fun s => (B s)⁻¹) (-B' / (B r) ^ 2) r ∧
      ((-B' / (B r) ^ 2) / B r + (B' / B r) / (B r) ^ 2 = 0) ∧
      (x ^ 2 • ((compactify2 x)ᵀ * retardedMetric2 (B r) C * (compactify2 x)) =
        !![-x ^ 2 * (B r) ^ 2 * C, B r; B r, 0]) ∧
      (boundary.det = -1 ∧ boundary * boundary = 1 ∧ boundary 1 1 = 0) ∧
      HasDerivAt (fun w : ℝ => (w - vStar) / rPos ^ α) (1 / rPos ^ α) v ∧
      0 < 1 / rPos ^ α ∧
      ((vStar + 2 * rPos ^ α - vStar) / rPos ^ α = 2) ∧
      ((uLate + H + delay) - H - uLate = delay) := by
  dsimp only
  have hRα : 0 < rPos ^ α := Real.rpow_pos_of_pos hrPos α
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, by positivity, ?_, by ring⟩
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, retardedMetric2, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      field_simp [hBr.ne'] <;> ring
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, retardedMetric2, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_ne_one, one_ne_zero, ↓reduceIte] <;>
      field_simp [hBr.ne'] <;> ring
  · have hEq : (fun s => retardedMetric2 (B s) C 0 1) = fun s => -B s := by
      ext s; simp [retardedMetric2]
    rw [hEq]
    exact hdB.neg
  · have hEq : (fun s => retardedMetric2 (B s) C 1 1) = fun _ => (0 : ℝ) := by
      ext s; simp [retardedMetric2]
    rw [hEq]
    exact hasDerivAt_const r (0 : ℝ)
  · apply ext_vec2 <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> ring
  · exact hdB.inv hBr.ne'
  · field_simp [hBr.ne']
    ring
  · apply ext_mat2 <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        compactify2, retardedMetric2, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      field_simp [hx] <;> ring
  · simp [Matrix.det_fin_two]
  · apply ext_mat2 <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_ne_one, one_ne_zero, ↓reduceIte] <;> ring
  · simp
  · simpa using ((hasDerivAt_id v).sub_const vStar).div_const (rPos ^ α)
  · field_simp [hRα.ne']
    ring

/-- Compactified unphysical radial metric `x^2 compactifyᵀ retarded(B(1/x), C(1/x)) compactify`. -/
def unphysicalCompactifiedMetric2 (B_fn C_fn : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  x ^ 2 • ((compactify2 x)ᵀ * retardedMetric2 (B_fn (1 / x)) (C_fn (1 / x)) * (compactify2 x))

/-- Null-infinity boundary matrix `!![0, 1; 1, 0]` at `x = 0` (`ℐ^+`). -/
def scriPlusBoundary2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- As `x → 0⁺`, whenever `B(1/x) → 1` and `C(1/x) → 1`, the compactified unphysical radial
metric `x^2 compactifyᵀ retarded(B(1/x), C(1/x)) compactify` converges (in the full matrix
topology and entrywise) to `scriPlusBoundary2 = !![0, 1; 1, 0]`, which is nonsingular with
`det = -1`, `boundary * boundary = 1` (self-inverse), and inverse `(1, 1)` entry `0`. -/
theorem late_escape_scri_plus_limit
    {B_fn C_fn : ℝ → ℝ}
    (hBLim : Tendsto (fun x : ℝ => B_fn (1 / x)) (𝓝[>] 0) (𝓝 1))
    (hCLim : Tendsto (fun x : ℝ => C_fn (1 / x)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (unphysicalCompactifiedMetric2 B_fn C_fn) (𝓝[>] 0) (𝓝 scriPlusBoundary2) ∧
      (∀ i j : Fin 2,
        Tendsto (fun x => unphysicalCompactifiedMetric2 B_fn C_fn x i j)
          (𝓝[>] 0) (𝓝 (scriPlusBoundary2 i j))) ∧
      scriPlusBoundary2.det = -1 ∧
      scriPlusBoundary2 * scriPlusBoundary2 = 1 ∧
      scriPlusBoundary2 1 1 = 0 := by
  have hEvEq : ∀ᶠ x : ℝ in 𝓝[>] 0,
      unphysicalCompactifiedMetric2 B_fn C_fn x =
        !![-x ^ 2 * (B_fn (1 / x)) ^ 2 * C_fn (1 / x), B_fn (1 / x);
           B_fn (1 / x), 0] := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxNe : x ≠ 0 := ne_of_gt hx
    apply ext_mat2 <;>
      simp only [unphysicalCompactifiedMetric2, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, compactify2, retardedMetric2,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      field_simp [hxNe] <;> ring
  have h00 : Tendsto (fun x => unphysicalCompactifiedMetric2 B_fn C_fn x 0 0)
      (𝓝[>] 0) (𝓝 (scriPlusBoundary2 0 0)) := by
    have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hProd : Tendsto (fun x : ℝ => -x ^ 2 * (B_fn (1 / x)) ^ 2 * C_fn (1 / x))
        (𝓝[>] 0) (𝓝 (-(0 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * 1)) :=
      (((hx0.pow 2).neg).mul (hBLim.pow 2)).mul hCLim
    have hLim : Tendsto (fun x : ℝ => -x ^ 2 * (B_fn (1 / x)) ^ 2 * C_fn (1 / x))
        (𝓝[>] 0) (𝓝 (scriPlusBoundary2 0 0)) := by
      simpa [scriPlusBoundary2] using hProd
    refine hLim.congr' ?_
    filter_upwards [hEvEq] with x hx
    rw [hx]
    simp
  have h01 : Tendsto (fun x => unphysicalCompactifiedMetric2 B_fn C_fn x 0 1)
      (𝓝[>] 0) (𝓝 (scriPlusBoundary2 0 1)) := by
    have hLim : Tendsto (fun x : ℝ => B_fn (1 / x)) (𝓝[>] 0) (𝓝 (scriPlusBoundary2 0 1)) := by
      simpa [scriPlusBoundary2] using hBLim
    refine hLim.congr' ?_
    filter_upwards [hEvEq] with x hx
    rw [hx]
    simp
  have h10 : Tendsto (fun x => unphysicalCompactifiedMetric2 B_fn C_fn x 1 0)
      (𝓝[>] 0) (𝓝 (scriPlusBoundary2 1 0)) := by
    have hLim : Tendsto (fun x : ℝ => B_fn (1 / x)) (𝓝[>] 0) (𝓝 (scriPlusBoundary2 1 0)) := by
      simpa [scriPlusBoundary2] using hBLim
    refine hLim.congr' ?_
    filter_upwards [hEvEq] with x hx
    rw [hx]
    simp
  have h11 : Tendsto (fun x => unphysicalCompactifiedMetric2 B_fn C_fn x 1 1)
      (𝓝[>] 0) (𝓝 (scriPlusBoundary2 1 1)) := by
    have hLim : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 (scriPlusBoundary2 1 1)) := by
      simp [scriPlusBoundary2]
    refine hLim.congr' ?_
    filter_upwards [hEvEq] with x hx
    rw [hx]
    simp
  have hEntry : ∀ i j : Fin 2,
      Tendsto (fun x => unphysicalCompactifiedMetric2 B_fn C_fn x i j)
        (𝓝[>] 0) (𝓝 (scriPlusBoundary2 i j)) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩
  have hMat : Tendsto (unphysicalCompactifiedMetric2 B_fn C_fn) (𝓝[>] 0) (𝓝 scriPlusBoundary2) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hEntry i j
  have hDet : scriPlusBoundary2.det = -1 := by
    simp [scriPlusBoundary2, Matrix.det_fin_two]
  have hInv : scriPlusBoundary2 * scriPlusBoundary2 = 1 := by
    apply ext_mat2 <;>
      simp only [scriPlusBoundary2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_ne_one, one_ne_zero, ↓reduceIte] <;> ring
  exact ⟨hMat, hEntry, hDet, hInv, by simp [scriPlusBoundary2]⟩

/-- Direct wiring of the late radial causal matrix identity
(`late_escape_five_chart_waiting_and_matches`) into
`LateRadialEscape.fractional_retirement_outgoing_path`: constructs an explicit future-directed
causal outgoing curve `U : ℝ → ℝ` satisfying the actual `2×2` matrix cone inequality
`[U'(r), 1]ᵀ (toTime2 ζ)ᵀ retiredMetric2 (toTime2 ζ) [U'(r), 1] ≤ 0`, remaining constant on
the exterior `r ≥ tube`, with infinite exterior affine extent `∫ B(U, s) ds → +∞`. -/
theorem late_escape_wired_fractional_outgoing_curve
    {r0 tube u0 : ℝ} (hr0 : 0 ≤ r0)
    {zeta : ℝ → ℝ} (hzeta : Continuous zeta) (hswitch : ∀ r, zeta r ∈ Icc (0 : ℝ) 1)
    (hswitchTail : ∀ r ≥ tube, zeta r = 1)
    {stockSlope : ℝ → ℝ} {fraction mass : ℝ → ℝ → ℝ}
    (hStock : IntegrableOn stockSlope (Ioi (0 : ℝ))) (hStockCont : Continuous stockSlope)
    (hStockNonneg : ∀ r ≥ 0, 0 ≤ stockSlope r)
    (hfrac : ∀ u ≥ u0, Continuous (fraction u))
    (hrange : ∀ u ≥ u0, ∀ r ≥ 0, fraction u r ∈ Icc (0 : ℝ) 1)
    (hweak : ∀ u ≥ u0, ∀ r ≥ 0, 2 * mass u r / r ≤ 1 / 4) :
    let B := fractionalEscapeLapse stockSlope fraction
    let C := fun u r => 1 - 2 * mass u r / r
    ∃ U : ℝ → ℝ, U r0 = u0 ∧
      (∀ r ≥ r0, u0 ≤ U r ∧ DifferentiableAt ℝ U r ∧
        0 < deriv U r + zeta r * (B (U r) r * C (U r) r)⁻¹ ∧
        ![deriv U r, 1] ⬝ᵥ
          ((toTime2 (zeta r))ᵀ * retiredMetric2 (B (U r) r) (C (U r) r) (zeta r) *
            (toTime2 (zeta r))).mulVec ![deriv U r, 1] ≤ 0) ∧
      (∀ r ≥ tube, U r = U tube) ∧
      Tendsto (fun r => ∫ s in (max r0 tube)..r, B (U (max r0 tube)) s) atTop atTop := by
  dsimp only
  obtain ⟨U, hStart, hCurve, hTail, hAff⟩ :=
    fractional_retirement_outgoing_path hr0 hzeta hswitch hswitchTail hStock hStockCont
      hStockNonneg hfrac hrange hweak
  refine ⟨U, hStart, fun r hr => ?_, hTail, hAff⟩
  obtain ⟨hUge, hDiff, hAdvPos, hConeScalar⟩ := hCurve r hr
  have hBpos : 0 < fractionalEscapeLapse stockSlope fraction (U r) r := Real.exp_pos _
  have hCpos : 0 < 1 - 2 * mass (U r) r / r := by linarith [hweak (U r) hUge r (hr0.trans hr)]
  have hQuad := (late_escape_five_chart_waiting_and_matches
    (B := fractionalEscapeLapse stockSlope fraction (U r) r)
    (C := 1 - 2 * mass (U r) r / r) (F := 1) (Ntrain := 1) (Btrain := 1) (V' := 1)
    (ζ := zeta r) (uDot := deriv U r) hBpos hCpos zero_lt_one zero_lt_one).2.2.2.2.2.2.1
  refine ⟨hUge, hDiff, hAdvPos, ?_⟩
  rw [hQuad]
  simpa [div_eq_mul_inv, one_div] using hConeScalar

/-- Core bump normalization integral `(γ b)^3 / 3`, exact inner tube mass matching, weak inner
mass bound integral and `b → ∞` vanishing limit, exterior compactness limit `2 M / b → 0`,
and improper exterior power-law lapse slope integral `∫_b^∞ r^(-2 - k) = b^(-1 - k) / (1 + k)`. -/
theorem late_escape_core_bump_integrals_and_tails
    {b γ M densityCap K_d k norm enclosed baseInt : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hk : 0 < k) (hNorm : 0 < norm) :
    ((∫ r in (0 : ℝ)..(γ * b), r ^ 2) = (γ * b) ^ 3 / 3) ∧
      (norm * ((enclosed - baseInt) / norm) + baseInt = enclosed) ∧
      (2 * (∫ r in (0 : ℝ)..b, (densityCap + M / ((γ * b) ^ 3 / 3)) * r ^ 2) / b =
        2 * densityCap * b ^ 2 / 3 + 2 * M / (γ ^ 3 * b)) ∧
      (2 * (K_d * (b / 4) ^ (-3 - k)) * b ^ 2 / 3 + 2 * M / (γ ^ 3 * b) =
        2 * K_d * (4 : ℝ) ^ (3 + k) / (3 * b ^ (1 + k)) + 2 * M / (γ ^ 3 * b)) ∧
      Tendsto (fun t : ℝ =>
        2 * K_d * (4 : ℝ) ^ (3 + k) / (3 * t ^ (1 + k)) + 2 * M / (γ ^ 3 * t))
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => 2 * M / t) atTop (𝓝 0) ∧
      ((∫ r in Ioi b, r ^ (-2 - k)) = b ^ (-1 - k) / (1 + k)) := by
  have hInt1 : (∫ r in (0 : ℝ)..(γ * b), r ^ 2) = (γ * b) ^ 3 / 3 := by
    rw [integral_pow]
    ring
  have hInt2 :
      2 * (∫ r in (0 : ℝ)..b, (densityCap + M / ((γ * b) ^ 3 / 3)) * r ^ 2) / b =
        2 * densityCap * b ^ 2 / 3 + 2 * M / (γ ^ 3 * b) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp [hb.ne', hγ.ne']
    ring
  have hSub :
      2 * (K_d * (b / 4) ^ (-3 - k)) * b ^ 2 / 3 + 2 * M / (γ ^ 3 * b) =
        2 * K_d * (4 : ℝ) ^ (3 + k) / (3 * b ^ (1 + k)) + 2 * M / (γ ^ 3 * b) := by
    have hDivPow : (b / 4) ^ (-3 - k) = b ^ (-3 - k) * (4 : ℝ) ^ (3 + k) := by
      rw [Real.div_rpow hb.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
      congr 2
      ring
    have hCombine : b ^ (-3 - k) * b ^ 2 = (b ^ (1 + k))⁻¹ := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_add hb,
        show (-3 - k) + (2 : ℕ) = -(1 + k) by push_cast; ring, Real.rpow_neg hb.le]
    rw [hDivPow]
    calc
      2 * (K_d * (b ^ (-3 - k) * (4 : ℝ) ^ (3 + k))) * b ^ 2 / 3 + 2 * M / (γ ^ 3 * b) =
          (2 * K_d * (4 : ℝ) ^ (3 + k) / 3) * (b ^ (-3 - k) * b ^ 2) + 2 * M / (γ ^ 3 * b) := by
        ring
      _ = (2 * K_d * (4 : ℝ) ^ (3 + k) / 3) * (b ^ (1 + k))⁻¹ + 2 * M / (γ ^ 3 * b) := by
        rw [hCombine]
      _ = 2 * K_d * (4 : ℝ) ^ (3 + k) / (3 * b ^ (1 + k)) + 2 * M / (γ ^ 3 * b) := by
        ring
  have hLim1 : Tendsto (fun t : ℝ =>
      2 * K_d * (4 : ℝ) ^ (3 + k) / (3 * t ^ (1 + k)) + 2 * M / (γ ^ 3 * t))
      atTop (𝓝 0) := by
    have hTerm1 : Tendsto (fun t : ℝ =>
        (2 * K_d * (4 : ℝ) ^ (3 + k) / 3) * t ^ (-(1 + k))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < 1 + k by linarith)).const_mul
        (2 * K_d * (4 : ℝ) ^ (3 + k) / 3)
    have hTerm2 : Tendsto (fun t : ℝ => (2 * M / γ ^ 3) * t⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (2 * M / γ ^ 3)
      rwa [mul_zero] at h
    have hSum := hTerm1.add hTerm2
    rw [add_zero] at hSum
    refine hSum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht.le]
    ring
  have hLim2 : Tendsto (fun t : ℝ => 2 * M / t) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 * M)
    rw [mul_zero] at h
    exact h.congr fun t => (div_eq_mul_inv (2 * M) t).symm
  have hImproper : (∫ r in Ioi b, r ^ (-2 - k)) = b ^ (-1 - k) / (1 + k) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -2 - k < -1) hb]
    have h1 : (-2 - k) + 1 = -(1 + k) := by ring
    rw [h1, show (-1 - k : ℝ) = -(1 + k) by ring]
    field_simp [show (1 + k : ℝ) ≠ 0 by linarith]
  refine ⟨hInt1, by field_simp [hNorm.ne']; ring, hInt2, hSub, hLim1, hLim2, hImproper⟩

/-! ### Section 4: Pre-Retirement & Late Geodesic Energy Rates
(`verify_pre_retirement_energy_rates`, `verify_geodesic_energy_rates`) -/

/-- Full 4D advanced (`sign = 1`) and retarded (`sign = -1`) geodesic Euler energy rate via
real `HasDerivAt`, retaining BOTH angular velocities `(θDot, φDot)`, together with exact
energy normalization, exterior radial cone identity, and direct wiring into
`exterior_geodesic_log_energy_rate`. -/
theorem pre_retirement_4d_euler_energy_rate
    {sign : ℝ} (hSign : sign = -1 ∨ sign = 1)
    {B C : ℝ → ℝ} {w B' C' E r sinTheta clockDot θDot φDot : ℝ}
    (hB : 0 < B w) (hC : 0 < C w)
    (hdB : HasDerivAt B B' w) (hdC : HasDerivAt C C' w) :
    let p : ℝ := (B w) ^ 2 * C w * clockDot
    let rDot : ℝ := sign * (p - E) / B w
    let v4 : Fin 4 → ℝ := ![clockDot, rDot, θDot, φDot]
    let v2 : Fin 2 → ℝ := ![clockDot, rDot]
    (-((exteriorMetric4 sign (B w) (C w) r sinTheta).mulVec v4) 0 = E) ∧
      ((B w) ^ 2 * C w * (v2 ⬝ᵥ (!![-(B w) ^ 2 * C w, sign * B w; sign * B w, 0]).mulVec v2) =
        p * (p - 2 * E)) ∧
      HasDerivAt (fun t => -(v4 ⬝ᵥ (exteriorMetric4 sign (B t) (C t) r sinTheta).mulVec v4) / 2)
        ((E * B' / B w + p * C' / (2 * C w)) * clockDot) w ∧
      (0 < E → 0 ≤ clockDot →
        v4 ⬝ᵥ (exteriorMetric4 sign (B w) (C w) r sinTheta).mulVec v4 ≤ 0 →
        p ≤ 2 * E ∧ |p - E| ≤ E ∧
          |(E * (B' / B w) + (p / 2) * (C' / C w)) * clockDot / E| ≤
            (|B' / B w| + |C' / C w|) * clockDot) := by
  dsimp only
  have hSignSq : sign ^ 2 = 1 := by rcases hSign with rfl | rfl <;> norm_num
  have hEnergy : -((exteriorMetric4 sign (B w) (C w) r sinTheta).mulVec
      ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w, θDot, φDot]) 0 = E := by
    simp only [Matrix.mulVec, dotProduct, exteriorMetric4, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    have h1 : sign * B w * (sign * ((B w) ^ 2 * C w * clockDot - E) / B w) =
        sign ^ 2 * ((B w) ^ 2 * C w * clockDot - E) := by
      field_simp [hB.ne']
    rw [h1, hSignSq]
    ring
  have hRadCone :
      (B w) ^ 2 * C w *
          (![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w] ⬝ᵥ
            (!![-(B w) ^ 2 * C w, sign * B w; sign * B w, 0]).mulVec
              ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w]) =
        ((B w) ^ 2 * C w * clockDot) * (((B w) ^ 2 * C w * clockDot) - 2 * E) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h2 :
        (B w) ^ 2 * C w *
          (clockDot * (-(B w) ^ 2 * C w * clockDot +
              sign * B w * (sign * ((B w) ^ 2 * C w * clockDot - E) / B w)) +
            sign * ((B w) ^ 2 * C w * clockDot - E) / B w *
              (sign * B w * clockDot + 0 * (sign * ((B w) ^ 2 * C w * clockDot - E) / B w))) =
        (B w) ^ 2 * C w * clockDot *
          (-(B w) ^ 2 * C w * clockDot +
            2 * sign ^ 2 * ((B w) ^ 2 * C w * clockDot - E)) := by
      field_simp [hB.ne']
      ring
    rw [h2, hSignSq]
    ring
  have hEuler :
      HasDerivAt
        (fun t => -((![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w, θDot, φDot] ⬝ᵥ
            (exteriorMetric4 sign (B t) (C t) r sinTheta).mulVec
              ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w, θDot, φDot])) / 2)
        ((E * B' / B w + (B w) ^ 2 * C w * clockDot * C' / (2 * C w)) * clockDot) w := by
    let rDot : ℝ := sign * ((B w) ^ 2 * C w * clockDot - E) / B w
    have hQuadEq :
        (fun t => -((![clockDot, rDot, θDot, φDot] ⬝ᵥ
            (exteriorMetric4 sign (B t) (C t) r sinTheta).mulVec
              ![clockDot, rDot, θDot, φDot])) / 2) =
        fun t => ((B t) ^ 2 * C t * clockDot ^ 2) / 2 - sign * B t * clockDot * rDot -
          (r ^ 2 * θDot ^ 2 + r ^ 2 * sinTheta ^ 2 * φDot ^ 2) / 2 := by
      ext t
      rw [exteriorMetric4_quad]
      ring
    rw [hQuadEq]
    have hB2 : HasDerivAt (fun t => (B t) ^ 2) (2 * B w * B') w := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hdB.pow 2
    have hB2C : HasDerivAt (fun t => (B t) ^ 2 * C t)
        (2 * B w * B' * C w + (B w) ^ 2 * C') w := hB2.mul hdC
    have hTerm1 : HasDerivAt (fun t => ((B t) ^ 2 * C t * clockDot ^ 2) / 2)
        (((2 * B w * B' * C w + (B w) ^ 2 * C') * clockDot ^ 2) / 2) w :=
      (hB2C.mul_const (clockDot ^ 2)).div_const 2
    have hTerm2 : HasDerivAt (fun t => sign * B t * clockDot * rDot)
        (sign * B' * clockDot * rDot) w := by
      simpa [mul_assoc] using ((hdB.const_mul sign).mul_const clockDot).mul_const rDot
    have hDiff := (hTerm1.sub hTerm2).sub_const
      ((r ^ 2 * θDot ^ 2 + r ^ 2 * sinTheta ^ 2 * φDot ^ 2) / 2)
    convert hDiff using 1
    dsimp only [rDot]
    have hMul : sign * B' * clockDot * (sign * ((B w) ^ 2 * C w * clockDot - E) / B w) =
        sign ^ 2 * B' * clockDot * ((B w) ^ 2 * C w * clockDot - E) / B w := by ring
    rw [hMul, hSignSq]
    field_simp [hB.ne', hC.ne']
    ring
  refine ⟨hEnergy, hRadCone, hEuler, ?_⟩
  intro hE hClock hCausal4
  have hRadLe :
      ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w] ⬝ᵥ
        (!![-(B w) ^ 2 * C w, sign * B w; sign * B w, 0]).mulVec
          ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w] ≤ 0 := by
    have hSplit :
        (![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w, θDot, φDot] ⬝ᵥ
          (exteriorMetric4 sign (B w) (C w) r sinTheta).mulVec
            ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w, θDot, φDot]) =
        (![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w] ⬝ᵥ
          (!![-(B w) ^ 2 * C w, sign * B w; sign * B w, 0]).mulVec
            ![clockDot, sign * ((B w) ^ 2 * C w * clockDot - E) / B w]) +
          (r ^ 2 * θDot ^ 2 + r ^ 2 * sinTheta ^ 2 * φDot ^ 2) := by
      rw [exteriorMetric4_quad]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hAng : 0 ≤ r ^ 2 * θDot ^ 2 + r ^ 2 * sinTheta ^ 2 * φDot ^ 2 := by positivity
    linarith
  have hCone :
      ((B w) ^ 2 * C w * clockDot) * (((B w) ^ 2 * C w * clockDot) - 2 * E) ≤ 0 := by
    rw [← hRadCone]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hRadLe
  exact exterior_geodesic_log_energy_rate hE (by positivity) hClock hCone

/-- Pre-retirement seam derivative, normalized-lapse log derivative, seam time-multiplier
matching, late interface interpolation, improper exterior integrals `∫_r^∞ s^(-3)` and
`∫_1^∞ s^(-1-excess)`, ancient retarded splice rate, exterior clock exponent gaps, and
compact-slab integral. -/
theorem pre_retirement_seam_splice_and_clock_integrals
    {B Γ : ℝ → ℝ} {w B' Γ' r α β C vStar spliceWeight radialShift
      elapsed u ε χ χ' V' radialCutoff excess tInit tEnd price : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hBw : 0 < B w) (hΓw : 0 < Γ w) (hdB : HasDerivAt B B' w) (hdΓ : HasDerivAt Γ Γ' w)
    (hElapsed : 0 < elapsed) (hu : u < 0) (hV' : 0 < V') (hExcess : 0 < excess) :
    HasDerivAt (fun s => ((vStar + 2 * r ^ α + s) - vStar) / (r + s * (B w * C / 2)) ^ α)
        ((1 - α * r ^ (α - 1) * B w * C) / r ^ α) 0 ∧
      HasDerivAt (fun t => Real.log (B t / Γ t)) (B' / B w - Γ' / Γ w) w ∧
      ((!![Γ w, -2 / (B w * C); 0, 1]).mulVec ![1 / Γ w, 0] = ![1, 0]) ∧
      (spliceWeight • ((!![1, radialShift; 0, 1]).mulVec ![1, 0]) +
          (1 - spliceWeight) • ![1, 0] = ![1, 0]) ∧
      ((∫ s in Ioi r, s ^ (-(3 : ℝ))) = 1 / (2 * r ^ 2)) ∧
      (((elapsed / 2) ^ (1 / α)) ^ (-(2 : ℝ)) = (elapsed / 2) ^ (-2 / α)) ∧
      HasDerivAt (fun s : ℝ => ε / (-s)) (ε / u ^ 2) u ∧
      (-radialCutoff * (χ * (ε / u ^ 2) + χ' * (1 / (V' * r ^ α)) * (ε / (-u))) =
        -radialCutoff * ε * (χ / u ^ 2 + χ' / (V' * r ^ α * (-u)))) ∧
      ((∫ s in Ioi (1 : ℝ), s ^ (-1 - excess)) = 1 / excess) ∧
      (0 < 2 / α - 1 ∧ 0 < (1 + β) / α ∧ 0 < α) ∧
      ((∫ _ in tInit..tEnd, price) = price * (tEnd - tInit)) := by
  have hSeam := (early_retarded_cap_seam_crossing (R := r) (α := α) (B := B w) (C := C)
    (vStar := vStar) (dv := 1) (dr := B w * C / 2) hr hα)
  have hSeamDeriv :
      HasDerivAt (fun s => ((vStar + 2 * r ^ α + s) - vStar) / (r + s * (B w * C / 2)) ^ α)
        ((1 - α * r ^ (α - 1) * B w * C) / r ^ α) 0 := by
    have h1 := hSeam.1
    have h2 := hSeam.2.1 (by ring)
    rw [h2] at h1
    convert h1 using 1
    · ext s; ring
    · ring
  have hLog : HasDerivAt (fun t => Real.log (B t / Γ t)) (B' / B w - Γ' / Γ w) w := by
    have hDiv := hdB.div hdΓ hΓw.ne'
    have hLogDiv := hDiv.log (div_pos hBw hΓw).ne'
    dsimp only [Pi.div_apply] at hLogDiv
    convert hLogDiv using 1
    field_simp [hBw.ne', hΓw.ne']
  have hTimeMatch : (!![Γ w, -2 / (B w * C); 0, 1]).mulVec ![1 / Γ w, 0] = ![1, 0] := by
    apply ext_vec2 <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      field_simp [hΓw.ne'] <;> ring
  have hInterp :
      spliceWeight • ((!![1, radialShift; 0, 1]).mulVec ![1, 0]) +
          (1 - spliceWeight) • ![1, 0] = ![1, 0] := by
    apply ext_vec2 <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
  have hInt3 : (∫ s in Ioi r, s ^ (-(3 : ℝ))) = 1 / (2 * r ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hr]
    rw [show (-(3 : ℝ)) + 1 = -2 by norm_num, Real.rpow_neg hr.le, Real.rpow_ofNat]
    field_simp [hr.ne']
  have hClockPow : ((elapsed / 2) ^ (1 / α)) ^ (-(2 : ℝ)) = (elapsed / 2) ^ (-2 / α) := by
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hDelta : HasDerivAt (fun s : ℝ => ε / (-s)) (ε / u ^ 2) u := by
    have hNeg : HasDerivAt (fun s : ℝ => -s) (-1) u := (hasDerivAt_id u).neg
    have hInv := hNeg.inv (by linarith : -u ≠ 0)
    have hMul := hInv.const_mul ε
    have hEqFun : (fun s : ℝ => ε / (-s)) = fun s : ℝ => ε * (-s)⁻¹ := by
      ext s; rw [div_eq_mul_inv]
    rw [hEqFun]
    convert hMul using 1
    field_simp [hu.ne]
  have hIntExc : (∫ s in Ioi (1 : ℝ), s ^ (-1 - excess)) = 1 / excess := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -1 - excess < -1) zero_lt_one]
    rw [Real.one_rpow]
    have h1 : (-1 - excess) + 1 = -excess := by ring
    rw [h1]
    field_simp [hExcess.ne']
  have hGaps : 0 < 2 / α - 1 ∧ 0 < (1 + β) / α ∧ 0 < α := by
    refine ⟨?_, by positivity, hα⟩
    have h2 : 1 < 2 / α := (one_lt_div hα).2 (by linarith)
    linarith
  have hSlab : (∫ _ in tInit..tEnd, price) = price * (tEnd - tInit) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hSeamDeriv, hLog, hTimeMatch, hInterp, hInt3, hClockPow, hDelta, ?_, hIntExc, hGaps, hSlab⟩
  have hRα : (r ^ α) ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  field_simp [hu.ne, hV'.ne', hRα]

/-- Full 4D late retired metric retaining both angular directions `(θ, φ)`. -/
def lateMetric4 (N C ζ r sinTheta : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d := ζ * (1 / (N * Real.sqrt C) - 1)
  !![-N ^ 2, -N ^ 2 * d, 0, 0;
     -N ^ 2 * d, 1 / C - N ^ 2 * d ^ 2, 0, 0;
     0, 0, r ^ 2, 0;
     0, 0, 0, r ^ 2 * sinTheta ^ 2]

private lemma lateMetric4_quad (N C ζ r sinTheta tDot rDot θDot φDot : ℝ) :
    let d := ζ * (1 / (N * Real.sqrt C) - 1)
    (![tDot, rDot, θDot, φDot] ⬝ᵥ
        (lateMetric4 N C ζ r sinTheta).mulVec ![tDot, rDot, θDot, φDot]) =
      -N ^ 2 * (tDot + d * rDot) ^ 2 + rDot ^ 2 / C +
        r ^ 2 * (θDot ^ 2 + sinTheta ^ 2 * φDot ^ 2) := by
  dsimp only
  simp only [dotProduct, Matrix.mulVec, lateMetric4, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- Full 4D late affine geodesic Euler energy rate via real `HasDerivAt` retaining both angular
velocities `(θDot, φDot)`, exact retarded clock derivative, cone factorization
`(1 - ζ z)^2 - (z - ζ)^2 = (z - 1)(z + 1)(ζ - 1)(ζ + 1)`, regular-axis Cartesian factor,
and direct wiring into `late_geodesic_log_energy_rate`. -/
theorem late_geodesic_4d_euler_energy_rate
    {N C : ℝ → ℝ} {t N' C' ζ r sinTheta e z tDot0 rDot0 θDot φDot xDotX : ℝ}
    (hN : 0 < N t) (hC : 0 < C t) (he : 0 < e) (hr : 0 < r)
    (hdN : HasDerivAt N N' t) (hdC : HasDerivAt C C' t) :
    let shift : ℝ := ζ * (1 / (N t * Real.sqrt (C t)) - 1)
    let rDot : ℝ := Real.sqrt (C t) * e * z
    let tDot : ℝ := e / N t - shift * rDot
    let v4 : Fin 4 → ℝ := ![tDot, rDot, θDot, φDot]
    (-((lateMetric4 (N t) (C t) ζ r sinTheta).mulVec ![tDot0, rDot0, θDot, φDot]) 0 =
        (N t) ^ 2 * (tDot0 + shift * rDot0)) ∧
      (tDot - ζ * rDot = e * (1 - ζ * z) / N t) ∧
      HasDerivAt (fun s => -(v4 ⬝ᵥ (lateMetric4 (N s) (C s) ζ r sinTheta).mulVec v4) / 2)
        (e ^ 2 * ((1 - ζ * z) * (N' / N t) + z * (z - ζ) * (C' / C t) / 2)) t ∧
      ((1 - ζ * z) ^ 2 - (z - ζ) ^ 2 = (z - 1) * (z + 1) * (ζ - 1) * (ζ + 1)) ∧
      (C' * (xDotX / (r * Real.sqrt (C t) * e)) ^ 2 / (2 * C t) =
        (C' / r ^ 2) * xDotX ^ 2 / (2 * (C t) ^ 2 * e ^ 2)) ∧
      (z ∈ Icc (-1 : ℝ) 1 → ζ ∈ Icc (0 : ℝ) 1 →
        0 ≤ e * (1 - ζ * z) / N t ∧
          |e ^ 2 * ((1 - ζ * z) * (N' / N t) + (1 / 2) * z * (z - ζ) * (C' / C t)) /
              (N t * e)| ≤
            (|N' / N t| + |C' / C t| / 2) * (e * (1 - ζ * z) / N t)) := by
  dsimp only
  have hSqrtC : 0 < Real.sqrt (C t) := Real.sqrt_pos.2 hC
  have hSqSqrtC : Real.sqrt (C t) ^ 2 = C t := Real.sq_sqrt hC.le
  have hTimeMult :
      -((lateMetric4 (N t) (C t) ζ r sinTheta).mulVec ![tDot0, rDot0, θDot, φDot]) 0 =
        (N t) ^ 2 * (tDot0 + ζ * (1 / (N t * Real.sqrt (C t)) - 1) * rDot0) := by
    simp only [Matrix.mulVec, dotProduct, lateMetric4, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    ring
  have hUDot :
      e / N t - ζ * (1 / (N t * Real.sqrt (C t)) - 1) * (Real.sqrt (C t) * e * z) -
          ζ * (Real.sqrt (C t) * e * z) =
        e * (1 - ζ * z) / N t := by
    field_simp [hN.ne', hSqrtC.ne']
    ring
  have hEuler :
      HasDerivAt
        (fun s =>
          -(![e / N t - ζ * (1 / (N t * Real.sqrt (C t)) - 1) * (Real.sqrt (C t) * e * z),
                Real.sqrt (C t) * e * z, θDot, φDot] ⬝ᵥ
              (lateMetric4 (N s) (C s) ζ r sinTheta).mulVec
                ![e / N t - ζ * (1 / (N t * Real.sqrt (C t)) - 1) * (Real.sqrt (C t) * e * z),
                  Real.sqrt (C t) * e * z, θDot, φDot]) / 2)
        (e ^ 2 * ((1 - ζ * z) * (N' / N t) + z * (z - ζ) * (C' / C t) / 2)) t := by
    let rDot : ℝ := Real.sqrt (C t) * e * z
    let tDot : ℝ := e / N t - ζ * (1 / (N t * Real.sqrt (C t)) - 1) * rDot
    let uDot : ℝ := tDot - ζ * rDot
    have hNPosNhd : ∀ᶠ s in 𝓝 t, 0 < N s :=
      hdN.continuousAt.eventually (lt_mem_nhds hN)
    have hCPosNhd : ∀ᶠ s in 𝓝 t, 0 < C s :=
      hdC.continuousAt.eventually (lt_mem_nhds hC)
    have hQuadEq :
        (fun s => -(![tDot, rDot, θDot, φDot] ⬝ᵥ
            (lateMetric4 (N s) (C s) ζ r sinTheta).mulVec ![tDot, rDot, θDot, φDot]) / 2)
          =ᶠ[𝓝 t]
        fun s =>
          ((N s) ^ 2 * uDot ^ 2) / 2 + (ζ * rDot * uDot) * (N s / Real.sqrt (C s)) +
            ((ζ ^ 2 - 1) * rDot ^ 2 / 2) * (C s)⁻¹ -
            (r ^ 2 * θDot ^ 2 + r ^ 2 * sinTheta ^ 2 * φDot ^ 2) / 2 := by
      filter_upwards [hNPosNhd, hCPosNhd] with s hNs hCs
      rw [lateMetric4_quad]
      have hSqrtCs : 0 < Real.sqrt (C s) := Real.sqrt_pos.2 hCs
      have hSqCs : Real.sqrt (C s) ^ 2 = C s := Real.sq_sqrt hCs.le
      have hSub : tDot = uDot + ζ * rDot := by dsimp [uDot]; ring
      rw [hSub]
      generalize Real.sqrt (C s) = sc at hSqrtCs hSqCs ⊢
      rw [← hSqCs]
      field_simp [hNs.ne', hSqrtCs.ne']
      ring
    have hN2 : HasDerivAt (fun s => ((N s) ^ 2 * uDot ^ 2) / 2)
        ((2 * N t * N' * uDot ^ 2) / 2) t := by
      have h1 : HasDerivAt (fun s => (N s) ^ 2) (2 * N t * N') t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hdN.pow 2
      exact (h1.mul_const (uDot ^ 2)).div_const 2
    have hSqrt : HasDerivAt (fun s => Real.sqrt (C s)) (C' / (2 * Real.sqrt (C t))) t :=
      hdC.sqrt hC.ne'
    have hQuot : HasDerivAt (fun s => N s / Real.sqrt (C s))
        ((N' * Real.sqrt (C t) - N t * (C' / (2 * Real.sqrt (C t)))) /
          (Real.sqrt (C t)) ^ 2) t :=
      hdN.div hSqrt hSqrtC.ne'
    have hTerm2 : HasDerivAt (fun s => (ζ * rDot * uDot) * (N s / Real.sqrt (C s)))
        ((ζ * rDot * uDot) *
          ((N' * Real.sqrt (C t) - N t * (C' / (2 * Real.sqrt (C t)))) /
            (Real.sqrt (C t)) ^ 2)) t :=
      hQuot.const_mul (ζ * rDot * uDot)
    have hTerm3 : HasDerivAt (fun s => ((ζ ^ 2 - 1) * rDot ^ 2 / 2) * (C s)⁻¹)
        (((ζ ^ 2 - 1) * rDot ^ 2 / 2) * (-C' / (C t) ^ 2)) t :=
      (hdC.inv hC.ne').const_mul ((ζ ^ 2 - 1) * rDot ^ 2 / 2)
    have hTotal := ((hN2.add hTerm2).add hTerm3).sub_const
      ((r ^ 2 * θDot ^ 2 + r ^ 2 * sinTheta ^ 2 * φDot ^ 2) / 2)
    refine (hTotal.congr_of_eventuallyEq hQuadEq).congr_deriv ?_
    have huVal : uDot = e * (1 - ζ * z) / N t := hUDot
    rw [huVal, hSqSqrtC]
    dsimp only [rDot]
    field_simp [hN.ne', hC.ne', hSqrtC.ne']
    simp only [hSqSqrtC]
    ring
  have hAxis :
      C' * (xDotX / (r * Real.sqrt (C t) * e)) ^ 2 / (2 * C t) =
        (C' / r ^ 2) * xDotX ^ 2 / (2 * (C t) ^ 2 * e ^ 2) := by
    field_simp [hr.ne', hC.ne', hSqrtC.ne', he.ne']
    rw [hSqSqrtC]
  refine ⟨hTimeMult, hUDot, hEuler, by ring, hAxis, ?_⟩
  intro hz hζ
  exact late_geodesic_log_energy_rate hN he hz hζ

/-- Moving saturation `A(r)` weight derivative, retimed inner-core loss derivative, normalized
frame log derivative, exterior compactness rate (all via real `HasDerivAt`), and uniform
exterior logarithmic `C` price `2 / (b * (3/4)) = 8 / (3 b)`. -/
theorem late_geodesic_saturation_core_and_exterior_rates
    {sat q lam B C massQ : ℝ → ℝ} {t q' lam' B' C' sat' massQ' A coreMass r b : ℝ}
    (hBt : 0 < B t) (hCt : 0 < C t) (hb : 0 < b)
    (hdq : HasDerivAt q q' t) (hdlam : HasDerivAt lam lam' t)
    (hdB : HasDerivAt B B' t) (hdC : HasDerivAt C C' t)
    (hdsat : HasDerivAt sat sat' (q t * A)) (hdmq : HasDerivAt massQ massQ' (q t)) :
    HasDerivAt (fun s => sat (q s * A)) (q' * A * sat') t ∧
      HasDerivAt (fun s => lam s * q s * coreMass)
        (coreMass * (lam t * q' + q t * lam')) t ∧
      HasDerivAt (fun s => Real.log (B s * Real.sqrt (C s)))
        (B' / B t + C' / (2 * C t)) t ∧
      HasDerivAt (fun s => 1 - 2 * (lam s * massQ (q s)) / r)
        (-(2 / r) * (lam' * massQ (q t) + lam t * q' * massQ')) t ∧
      (2 / (b * (3 / 4 : ℝ)) = 8 / (3 * b)) := by
  have hSat : HasDerivAt (fun s => sat (q s * A)) (q' * A * sat') t := by
    have h1 := hdsat.comp t (hdq.mul_const A)
    convert h1 using 1
    ring
  have hCore : HasDerivAt (fun s => lam s * q s * coreMass)
      (coreMass * (lam t * q' + q t * lam')) t := by
    have h1 := (hdlam.mul hdq).mul_const coreMass
    convert h1 using 1
    ring
  have hLog : HasDerivAt (fun s => Real.log (B s * Real.sqrt (C s)))
      (B' / B t + C' / (2 * C t)) t := by
    have hSqrt : HasDerivAt (fun s => Real.sqrt (C s)) (C' / (2 * Real.sqrt (C t))) t :=
      hdC.sqrt hCt.ne'
    have hProd := hdB.mul hSqrt
    have hPos : 0 < B t * Real.sqrt (C t) := mul_pos hBt (Real.sqrt_pos.2 hCt)
    have hL := hProd.log hPos.ne'
    dsimp only [Pi.mul_apply] at hL
    convert hL using 1
    have hS : Real.sqrt (C t) ≠ 0 := (Real.sqrt_pos.2 hCt).ne'
    have hSq : Real.sqrt (C t) ^ 2 = C t := Real.sq_sqrt hCt.le
    field_simp [hBt.ne', hCt.ne', hS]
    simp only [hSq]
    ring
  have hExt : HasDerivAt (fun s => 1 - 2 * (lam s * massQ (q s)) / r)
      (-(2 / r) * (lam' * massQ (q t) + lam t * q' * massQ')) t := by
    have hmq : HasDerivAt (fun s => massQ (q s)) (massQ' * q') t := hdmq.comp t hdq
    have hProd := hdlam.mul hmq
    have hScaled := (hProd.const_mul (2 : ℝ)).div_const r
    convert hScaled.const_sub 1 using 1
    ring
  have hPrice : 2 / (b * (3 / 4 : ℝ)) = 8 / (3 * b) := by
    field_simp [hb.ne']
    ring
  exact ⟨hSat, hCore, hLog, hExt, hPrice⟩

/-! ### Section 5: Forming Trapped Band, Ray Bracket & Ray Chart
(`verify_forming_trapped_band`, `verify_forming_ray_bracket`, `verify_forming_ray_chart`) -/

/-- Future-directed radial null pair, exact physical conformal area expansions wired directly to
`jordan_outgoing_plateau_rate` and `jordan_ingoing_plateau_rate`, and nonminimal mean identity. -/
theorem forming_trapped_band_null_pair_expansions_and_mean
    {F : ℝ → ℝ} {v r B C dF κ deficit : ℝ}
    (hr : 0 < r) (hFv : 0 < F v) (hdF : HasDerivAt F dF v)
    (hκ : 0 < κ) (hDef : 0 < deficit) :
    let aux := advancedMetric2 B C
    let outgoing : Fin 2 → ℝ := ![1, B * C / 2]
    let ingoing : Fin 2 → ℝ := ![0, -1]
    let mean : ℝ := Real.sqrt (6 * deficit / κ)
    (outgoing ⬝ᵥ aux.mulVec outgoing = 0) ∧
      (ingoing ⬝ᵥ aux.mulVec ingoing = 0) ∧
      (outgoing ⬝ᵥ aux.mulVec ingoing = -B) ∧
      (2 * jordanOutgoingAreaRate F v r B C / jordanArealRadius r (F v) =
        B * C / r - dF / F v) ∧
      (2 * jordanIngoingAreaRate F v r / jordanArealRadius r (F v) = -(2 / r)) ∧
      (1 - κ * mean ^ 2 / 6 = 1 - deficit) := by
  dsimp only
  have hSqrtF : 0 < Real.sqrt (F v) := Real.sqrt_pos.2 hFv
  have hRadPos : 0 < jordanArealRadius r (F v) := div_pos hr hSqrtF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dotProduct, Matrix.mulVec, advancedMetric2, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [dotProduct, Matrix.mulVec, advancedMetric2, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [dotProduct, Matrix.mulVec, advancedMetric2, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [jordan_outgoing_plateau_rate hr hFv hdF]
    field_simp [hRadPos.ne']
  · rw [(jordan_ingoing_plateau_rate hFv).1, jordanArealRadius]
    field_simp [hr.ne', hSqrtF.ne']
  · rw [Real.sq_sqrt (by positivity)]
    field_simp [hκ.ne']

/-- Exact rational forming-collar margins (`q_bound < 24/25`, anchor band separation,
`collar_lower > 1/20`, `final_collar_lower > 1/20`), exact averaged collar derivative and
diffuse-stock corrected cap derivative via real `HasDerivAt`. -/
theorem forming_trapped_band_collar_margins_and_cap_deriv
    {heldDiffuse : ℝ → ℝ} {r μ3 heldCore qWeight dDiff : ℝ}
    (hr : 0 < r) (hdDiff : HasDerivAt heldDiffuse dDiff r) :
    let smoothing : ℝ := 1 / 1000
    let w0 : ℝ := 7 / 10
    let w1 : ℝ := 3 / 10
    let R0 : ℝ := 9 / 5
    let R1 : ℝ := 17 / 5
    let lo : ℝ := 99 / 50
    let hi : ℝ := 101 / 50
    let smallR0 : ℝ := R0 * (1 - smoothing)
    let smallR1 : ℝ := R1 * (1 - smoothing)
    let largeR0 : ℝ := R0 * (1 + smoothing)
    let largeR1 : ℝ := R1 * (1 + smoothing)
    let qBound : ℝ := 2 * w0 / smallR0 + 2 * w1 / smallR1
    let collarLower : ℝ := 4 * w0 / hi ^ 3 - 1 / lo ^ 2 - 2 * w1 * hi / smallR1 ^ 3
    let reserveDiffuse : ℝ := (collarLower - 1 / 20) / 4
    let lapseLower : ℝ := 999 / 1000
    let finalCollarLower : ℝ := lapseLower * (collarLower - 2 * reserveDiffuse)
    let collarDeriv : ℝ := 4 * w0 / r ^ 3 - 1 / r ^ 2 - 2 * w1 * μ3
    (qBound < 24 / 25) ∧
      (largeR0 < lo ∧ lo < hi ∧ hi < smallR1 ∧ largeR1 < 4) ∧
      (1 / 20 < collarLower ∧ 1 / 20 < finalCollarLower) ∧
      HasDerivAt (fun s => (1 - 2 * (w0 + w1 * μ3 * s ^ 3) / s) / s) collarDeriv r ∧
      HasDerivAt
        (fun s => (1 - 2 * (heldCore + heldDiffuse s + qWeight * (w0 + w1 * μ3 * s ^ 3)) / s) / s)
        (4 * (heldCore + heldDiffuse r) / r ^ 3 - 2 * dDiff / r ^ 2 +
          qWeight * (collarDeriv + 1 / r ^ 2) - 1 / r ^ 2) r := by
  dsimp only
  have hCollar :
      HasDerivAt (fun s => (1 - 2 * (7 / 10 + 3 / 10 * μ3 * s ^ 3) / s) / s)
        (4 * (7 / 10) / r ^ 3 - 1 / r ^ 2 - 2 * (3 / 10) * μ3) r := by
    have hEq :
        ∀ᶠ s in 𝓝 r,
          (1 - 2 * (7 / 10 + 3 / 10 * μ3 * s ^ 3) / s) / s =
            s⁻¹ - 2 * (7 / 10) * (s ^ 2)⁻¹ - 2 * (3 / 10) * μ3 * s := by
      filter_upwards [eventually_ne_nhds hr.ne'] with s hs
      field_simp [hs]
      ring
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have h2 : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
      have hSq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      simpa using hSq.inv (pow_ne_zero 2 hr.ne')
    have h3 : HasDerivAt (fun s : ℝ => 2 * (3 / 10) * μ3 * s) (2 * (3 / 10) * μ3) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * (3 / 10) * μ3)
    have hSum := (h1.sub (h2.const_mul (2 * (7 / 10)))).sub h3
    refine hSum.congr_of_eventuallyEq hEq |>.congr_deriv ?_
    field_simp [hr.ne']
    ring
  have hCap :
      HasDerivAt
        (fun s => (1 - 2 * (heldCore + heldDiffuse s +
          qWeight * (7 / 10 + 3 / 10 * μ3 * s ^ 3)) / s) / s)
        (4 * (heldCore + heldDiffuse r) / r ^ 3 - 2 * dDiff / r ^ 2 +
          qWeight * (4 * (7 / 10) / r ^ 3 - 1 / r ^ 2 - 2 * (3 / 10) * μ3 + 1 / r ^ 2) -
          1 / r ^ 2) r := by
    have hEq :
        ∀ᶠ s in 𝓝 r,
          (1 - 2 * (heldCore + heldDiffuse s +
              qWeight * (7 / 10 + 3 / 10 * μ3 * s ^ 3)) / s) / s =
            s⁻¹ - 2 * (heldCore + heldDiffuse s) / s ^ 2 -
              2 * qWeight * (7 / 10) * (s ^ 2)⁻¹ - 2 * qWeight * (3 / 10) * μ3 * s := by
      filter_upwards [eventually_ne_nhds hr.ne'] with s hs
      field_simp [hs]
      ring
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    have hSq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hCoreDiff : HasDerivAt (fun s => 2 * (heldCore + heldDiffuse s) / s ^ 2)
        ((2 * dDiff * r ^ 2 - 2 * (heldCore + heldDiffuse r) * (2 * r)) / (r ^ 2) ^ 2) r :=
      ((hdDiff.const_add heldCore).const_mul 2).div hSq (pow_ne_zero 2 hr.ne')
    have h2 : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
      simpa using hSq.inv (pow_ne_zero 2 hr.ne')
    have h3 : HasDerivAt (fun s : ℝ => 2 * qWeight * (3 / 10) * μ3 * s)
        (2 * qWeight * (3 / 10) * μ3) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * qWeight * (3 / 10) * μ3)
    have hSum := ((h1.sub hCoreDiff).sub (h2.const_mul (2 * qWeight * (7 / 10)))).sub h3
    refine hSum.congr_of_eventuallyEq hEq |>.congr_deriv ?_
    field_simp [hr.ne']
    ring
  exact ⟨by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, hCollar, hCap⟩

/-- BA.2 total affine mass conservation and forming mass rate (`HasDerivAt`), subcriticality
reserves, `P_rep` three-piece shoulder with exact joins at `x = 1, 4` and strictly decreasing
densities, and BA.3 physical anchor `r = 2`, unit timelike tangent, and initial areal speed `-1`. -/
theorem forming_trapped_band_ba2_mass_shoulder_and_ba3_anchor
    {retained incoming : ℝ → ℝ}
    {v dRet dInc bulk removed stock core Q aCore δ D qSlack x B C : ℝ}
    (hdRet : HasDerivAt retained dRet v) (hdInc : HasDerivAt incoming dInc v)
    (hx : 0 < x) (hB : 0 < B) :
    let formedMass : ℝ → ℝ := fun w =>
      core + retained w * bulk + (incoming w + (1 - retained w) * (stock - removed)) * Q
    let pt : Fin 2 → ℝ := ![1 / 2, B * (C / 4 - 1)]
    ((core = removed → bulk = stock - removed → Q = 1 →
        formedMass v = incoming v + stock) ∧
      HasDerivAt formedMass (dInc * Q + dRet * (bulk - (stock - removed) * Q)) v ∧
      (1 - (1 - δ + D * aCore ^ 2) = δ - D * aCore ^ 2) ∧
      (1 - (24 / 25 + 1 / 25 - qSlack) = qSlack)) ∧
      ((x - (2 * x ^ 3 - x ^ 5) = x * (1 - x ^ 2) ^ 2) ∧
        HasDerivAt (fun s => 2 * s ^ 3 - s ^ 5) (x ^ 2 * (6 - 5 * x ^ 2)) x ∧
        HasDerivAt (fun s => 6 - 5 * s ^ 2) (-10 * x) x ∧ -10 * x < 0 ∧
        (x - x = 0) ∧
        HasDerivAt (fun s : ℝ => s) (x ^ 2 * x ^ (-(2 : ℝ))) x ∧
        HasDerivAt (fun s : ℝ => s ^ (-(2 : ℝ))) (-2 * x ^ (-(3 : ℝ))) x ∧
        -2 * x ^ (-(3 : ℝ)) < 0 ∧
        (x - (8 - 16 / x) = (x - 4) ^ 2 / x) ∧
        HasDerivAt (fun s : ℝ => 8 - 16 / s) (x ^ 2 * (16 / x ^ 4)) x ∧
        HasDerivAt (fun s : ℝ => 16 / s ^ 4) (-64 / x ^ 5) x ∧ -64 / x ^ 5 < 0 ∧
        (2 * (1 : ℝ) ^ 3 - (1 : ℝ) ^ 5 = 1 ∧
          6 - 5 * (1 : ℝ) ^ 2 = (1 : ℝ) ^ (-(2 : ℝ))) ∧
        ((4 : ℝ) = 8 - 16 / 4 ∧ (4 : ℝ) ^ (-(2 : ℝ)) = 16 / (4 : ℝ) ^ 4)) ∧
      ((2 * B / Real.sqrt (B ^ 2) = 2) ∧
        ((pt ⬝ᵥ (advancedMetric2 B C).mulVec pt) / B ^ 2 = -1) ∧
        (pt 1 / B - 2 * pt 0 * (B * C / (2 * B)) / 2 = -1)) := by
  dsimp only
  have hFormedDeriv :
      HasDerivAt (fun w => core + retained w * bulk +
          (incoming w + (1 - retained w) * (stock - removed)) * Q)
        (dInc * Q + dRet * (bulk - (stock - removed) * Q)) v := by
    have h1 := (hdRet.mul_const bulk).const_add core
    have h2 := (hdInc.add ((hdRet.const_sub 1).mul_const (stock - removed))).mul_const Q
    convert h1.add h2 using 1
    ring
  have hP1 : HasDerivAt (fun s : ℝ => 2 * s ^ 3 - s ^ 5) (x ^ 2 * (6 - 5 * x ^ 2)) x := by
    have h3 := (hasDerivAt_pow 3 x).const_mul (2 : ℝ)
    have h5 := hasDerivAt_pow 5 x
    convert h3.sub h5 using 1
    ring
  have hD1 : HasDerivAt (fun s : ℝ => 6 - 5 * s ^ 2) (-10 * x) x := by
    have h2 := (hasDerivAt_pow 2 x).const_mul (5 : ℝ)
    convert h2.const_sub 6 using 1
    ring
  have hP2 : HasDerivAt (fun s : ℝ => s) (x ^ 2 * x ^ (-(2 : ℝ))) x := by
    convert hasDerivAt_id x using 1
    rw [Real.rpow_neg hx.le, Real.rpow_ofNat]
    field_simp [hx.ne']
  have hD2 : HasDerivAt (fun s : ℝ => s ^ (-(2 : ℝ))) (-2 * x ^ (-(3 : ℝ))) x := by
    have h := Real.hasDerivAt_rpow_const (p := -(2 : ℝ)) (Or.inl hx.ne')
    convert h using 1
    norm_num
  have hP3 : HasDerivAt (fun s : ℝ => 8 - 16 / s) (x ^ 2 * (16 / x ^ 4)) x := by
    have hInv : HasDerivAt (fun s : ℝ => 16 / s) (-(16 / x ^ 2)) x := by
      have h := (hasDerivAt_inv hx.ne').const_mul (16 : ℝ)
      have hEq : (fun s : ℝ => 16 / s) = fun s : ℝ => 16 * s⁻¹ := by
        ext s; rw [div_eq_mul_inv]
      rw [hEq]
      convert h using 1
      ring
    convert hInv.const_sub 8 using 1
    field_simp [hx.ne']
  have hD3 : HasDerivAt (fun s : ℝ => 16 / s ^ 4) (-64 / x ^ 5) x := by
    have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have hInv := (h4.inv (pow_ne_zero 4 hx.ne')).const_mul (16 : ℝ)
    have hEq : (fun s : ℝ => 16 / s ^ 4) = fun s : ℝ => 16 * (s ^ 4)⁻¹ := by
      ext s; rw [div_eq_mul_inv]
    rw [hEq]
    convert hInv using 1
    field_simp [hx.ne']
    ring
  have hJoin1 : 2 * (1 : ℝ) ^ 3 - (1 : ℝ) ^ 5 = 1 ∧
      6 - 5 * (1 : ℝ) ^ 2 = (1 : ℝ) ^ (-(2 : ℝ)) := by
    norm_num
  have hJoin4 : (4 : ℝ) = 8 - 16 / 4 ∧ (4 : ℝ) ^ (-(2 : ℝ)) = 16 / (4 : ℝ) ^ 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_ofNat]
    norm_num
  have hAnchorR : 2 * B / Real.sqrt (B ^ 2) = 2 := by
    rw [Real.sqrt_sq hB.le]
    field_simp [hB.ne']
  have hAnchorNorm :
      (![1 / 2, B * (C / 4 - 1)] ⬝ᵥ
          (advancedMetric2 B C).mulVec ![1 / 2, B * (C / 4 - 1)]) / B ^ 2 = -1 := by
    simp only [dotProduct, Matrix.mulVec, advancedMetric2, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hB.ne']
    ring
  have hAnchorSpeed :
      B * (C / 4 - 1) / B - 2 * (1 / 2) * (B * C / (2 * B)) / 2 = -1 := by
    field_simp [hB.ne']
    ring
  refine ⟨⟨fun hc hb hq => by rw [hc, hb, hq]; ring, hFormedDeriv, by ring, by ring⟩,
    ⟨by ring, hP1, hD1, by linarith, sub_self x, hP2, hD2,
      mul_neg_of_neg_of_pos (by norm_num) (Real.rpow_pos_of_pos hx _),
      by field_simp [hx.ne']; ring, hP3, hD3,
      div_neg_of_neg_of_pos (by norm_num) (pow_pos hx 5), hJoin1, hJoin4⟩,
    ⟨hAnchorR, hAnchorNorm, hAnchorSpeed⟩⟩

/-- Linear delay annulus speed cap, slow/fast advance budgets, literal fixed-lapse
diffuse-reference mass perturbation and linear-in-`δ` velocity tuning, baseline `early_C_floor = 1/4`,
and exact iterated Gronwall limit (`a → 0⁺` then `K_1 → +∞`). -/
theorem forming_ray_bracket_delay_tuning_and_gronwall_limit
    {a d1 d2 K0 K1 D Bmin Bmax L Ptotal T K r δ δCmp mOther
      μ core stock diffuse Q retained cut incoming Pr B : ℝ}
    (ha : 0 < a) (hK0 : 0 < K0) (hK1 : 0 < K1) (hBmin : 0 < Bmin) (hBmax : 0 < Bmax)
    (hr : 0 < r) (hmOther : 0 ≤ mOther) :
    let redistribution : ℝ := retained * cut + (1 - retained) * Q
    let formed : ℝ := core + retained * (diffuse - μ * cut) +
      (incoming + (1 - retained) * (stock - μ)) * Q
    let baseline : ℝ := retained * diffuse + (incoming + (1 - retained) * stock) * Q
    let trialField : ℝ → ℝ := fun d =>
      B * (1 - 2 * ((1 - d) * a * Pr / 2 +
        retained * (diffuse - ((1 - d) * a * Ptotal / 2) * cut) +
        (incoming + (1 - retained) * (stock - (1 - d) * a * Ptotal / 2)) * Q) / r) / 2
    let endpointError : ℝ → ℝ → ℝ := fun a' K1' =>
      (Real.sqrt a' + Bmax * (4 * L / (Bmin * K1') + 4 * Real.sqrt a' / Bmin) / 2 +
        T * (Bmax * Ptotal * Real.sqrt a' / 2)) * Real.exp (K * T)
    (1 - 2 * ((1 - δ) * r / 2 + mOther) / r = δ - 2 * mOther / r ∧
      δ - 2 * mOther / r ≤ δ) ∧
      (((d2 - d1) * a) / (Bmax * K0 * a ^ 2 / 2) = 2 * (d2 - d1) / (Bmax * K0 * a)) ∧
      ((K1 * a - D * a ^ 2) - K1 * a / 2 = a * (K1 / 2 - D * a)) ∧
      ((L * a) / (Bmin * K1 * a / 4) = 4 * L / (Bmin * K1)) ∧
      ((Real.sqrt a - L * a) / (Bmin / 4) - 4 * Real.sqrt a / Bmin = -(4 * L * a / Bmin)) ∧
      (formed - baseline = core - μ * redistribution) ∧
      (1 - redistribution = retained * (1 - cut) + (1 - retained) * (1 - Q)) ∧
      (trialField δ - trialField δCmp =
        B * a * (δ - δCmp) * (Pr - Ptotal * redistribution) / (2 * r)) ∧
      (Bmax * (a * Ptotal / 2) / Real.sqrt a = Bmax * Ptotal * Real.sqrt a / 2) ∧
      (1 - 2 * ((1 / 2 : ℝ) + 1 / 16) / (3 / 2) = 1 / 4) ∧
      Tendsto (fun a' => endpointError a' K1) (𝓝[>] 0)
        (𝓝 (2 * L * Bmax * Real.exp (K * T) / (Bmin * K1))) ∧
      Tendsto (fun K1' => 2 * L * Bmax * Real.exp (K * T) / (Bmin * K1')) atTop (𝓝 0) := by
  dsimp only
  have hAnnEq : 1 - 2 * ((1 - δ) * r / 2 + mOther) / r = δ - 2 * mOther / r := by
    field_simp [hr.ne']
    ring
  have hAnnLe : δ - 2 * mOther / r ≤ δ := by
    have : 0 ≤ 2 * mOther / r := by positivity
    linarith
  have hOuterErr : Bmax * (a * Ptotal / 2) / Real.sqrt a = Bmax * Ptotal * Real.sqrt a / 2 := by
    have hSqrtA : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
    field_simp [hSqrtA.ne']
    rw [Real.sq_sqrt ha.le]
    ring
  have hLimA :
      Tendsto (fun a' : ℝ =>
        (Real.sqrt a' + Bmax * (4 * L / (Bmin * K1) + 4 * Real.sqrt a' / Bmin) / 2 +
          T * (Bmax * Ptotal * Real.sqrt a' / 2)) * Real.exp (K * T))
        (𝓝[>] 0) (𝓝 (2 * L * Bmax * Real.exp (K * T) / (Bmin * K1))) := by
    have hCont : Continuous (fun a' : ℝ =>
        (Real.sqrt a' + Bmax * (4 * L / (Bmin * K1) + 4 * Real.sqrt a' / Bmin) / 2 +
          T * (Bmax * Ptotal * Real.sqrt a' / 2)) * Real.exp (K * T)) := by
      fun_prop
    have hAt0 :
        Tendsto (fun a' : ℝ =>
          (Real.sqrt a' + Bmax * (4 * L / (Bmin * K1) + 4 * Real.sqrt a' / Bmin) / 2 +
            T * (Bmax * Ptotal * Real.sqrt a' / 2)) * Real.exp (K * T))
          (𝓝[>] 0)
          (𝓝 ((Real.sqrt 0 + Bmax * (4 * L / (Bmin * K1) + 4 * Real.sqrt 0 / Bmin) / 2 +
            T * (Bmax * Ptotal * Real.sqrt 0 / 2)) * Real.exp (K * T))) :=
      (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert hAt0 using 2
    simp only [Real.sqrt_zero, mul_zero, zero_div, add_zero, zero_add]
    field_simp [hBmin.ne', hK1.ne']
    ring
  have hLimK1 :
      Tendsto (fun K1' : ℝ => 2 * L * Bmax * Real.exp (K * T) / (Bmin * K1')) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (2 * L * Bmax * Real.exp (K * T) / Bmin)
    rw [mul_zero] at h
    refine h.congr fun K1' => by ring
  refine ⟨⟨hAnnEq, hAnnLe⟩,
    by field_simp [ha.ne', hBmax.ne', hK0.ne'],
    by ring,
    by field_simp [ha.ne', hBmin.ne', hK1.ne'],
    by field_simp [hBmin.ne']; ring,
    by ring,
    by ring,
    by field_simp [hr.ne']; ring,
    hOuterErr,
    by norm_num,
    hLimA,
    hLimK1⟩

/-- BA.2 regular even cubic mass coefficient and axis extension (`field(0) = B(0)/2`,
`∂_δ field(0) = 0`), three compactness margins and `[S - 4, S + 8] × [0, 6]` chart bounds,
and diffuse precursor speed deficit & pulse reserve `stock_cost = available / 2`, wired
directly into `forming_weak_precursor_radius` and `forming_diffuse_baseline_overshoot`. -/
theorem forming_ray_chart_axis_margins_and_precursor_reserve
    {a A2 A4 Q3 Ptotal remaining δ stock incoming diffuse3
      D coreSlack trialSlack outerSlack S Ds stockSmall lapseDeficit Bmin width : ℝ}
    {B : ℝ → ℝ}
    (ha : 0 < a) (hCoreSlack : 0 < coreSlack) (hTrialSlack : 0 < trialSlack)
    (hDs : 0 < Ds) (hStockSmall : 0 < stockSmall) (hLapseDef : 0 < lapseDeficit) :
    let coeff : ℝ → ℝ → ℝ := fun d r =>
      (1 - d) * (2 * A2 / a ^ 2 - A4 * r ^ 2 / a ^ 4) / 2 +
        remaining * diffuse3 +
        (incoming + (1 - remaining) * (stock - (1 - d) * a * Ptotal / 2)) * Q3
    let centralMass : ℝ → ℝ := fun r =>
      (1 - δ) * a * (2 * A2 * (r / a) ^ 3 - A4 * (r / a) ^ 5) / 2 +
        remaining * diffuse3 * r ^ 3 +
        (incoming + (1 - remaining) * (stock - (1 - δ) * a * Ptotal / 2)) * Q3 * r ^ 3
    let centralField : ℝ → ℝ → ℝ := fun d r => B r * (1 - 2 * r ^ 2 * coeff d r) / 2
    let floor : ℝ := 1 / 2
    let massDeficit : ℝ := 2 * Ds * stockSmall * (floor * 4) ^ 2
    let ε : ℝ := (lapseDeficit + massDeficit) / 2
    let available : ℝ := Bmin * width / 8
    let stockCost : ℝ → ℝ → ℝ := fun ld ss =>
      4 * ((ld + 2 * Ds * ss * (floor * 4) ^ 2) / 2) + 2 * ss
    let lapseCap : ℝ := available / 8
    let stockCap : ℝ := available / (4 * (16 * Ds + 2))
    (∀ r : ℝ, r ≠ 0 → centralMass r / r ^ 3 = coeff δ r) ∧
      (∀ r : ℝ, coeff δ (-r) = coeff δ r) ∧
      (centralField δ 0 = B 0 / 2) ∧
      HasDerivAt (fun d => centralField d 0) 0 δ ∧
      (0 < ((D + coreSlack) * a ^ 2 + trialSlack) - D * a ^ 2) ∧
      (1 - 2 * (1 / 4 : ℝ) = floor) ∧
      (1 - (24 / 25 + 1 / 25 - outerSlack) = outerSlack) ∧
      ((S + 8) - (S - 4) = 12 ∧ floor * 12 = 6 ∧ floor * 4 = 2) ∧
      (floor - ε < (1 - lapseDeficit) * (1 - massDeficit) / 2) ∧
      ((2 - 4 * ε + available) - 2 * (1 + stockSmall) =
        available - stockCost lapseDeficit stockSmall) ∧
      HasDerivAt (fun ld => stockCost ld stockSmall) 2 lapseDeficit ∧
      HasDerivAt (fun ss => stockCost lapseDeficit ss) (16 * Ds + 2) stockSmall ∧
      (0 < (2 : ℝ) ∧ 0 < 16 * Ds + 2) ∧
      (stockCost lapseCap stockCap = available / 2) := by
  dsimp only
  have hMassDefPos : 0 < 2 * Ds * stockSmall * (1 / 2 * 4) ^ 2 := by positivity
  have hCrossPos : 0 < lapseDeficit * (2 * Ds * stockSmall * (1 / 2 * 4) ^ 2) / 2 := by
    positivity
  have hStockDerivL :
      HasDerivAt (fun ld => 4 * ((ld + 2 * Ds * stockSmall * (1 / 2 * 4) ^ 2) / 2) +
        2 * stockSmall) 2 lapseDeficit := by
    have hEq :
        (fun ld => 4 * ((ld + 2 * Ds * stockSmall * (1 / 2 * 4) ^ 2) / 2) + 2 * stockSmall) =
        fun ld => 2 * ld + (16 * Ds + 2) * stockSmall := by
      ext ld; ring
    rw [hEq]
    simpa using ((hasDerivAt_id lapseDeficit).const_mul (2 : ℝ)).add_const
      ((16 * Ds + 2) * stockSmall)
  have hStockDerivS :
      HasDerivAt (fun ss => 4 * ((lapseDeficit + 2 * Ds * ss * (1 / 2 * 4) ^ 2) / 2) + 2 * ss)
        (16 * Ds + 2) stockSmall := by
    have hEq :
        (fun ss => 4 * ((lapseDeficit + 2 * Ds * ss * (1 / 2 * 4) ^ 2) / 2) + 2 * ss) =
        fun ss => 2 * lapseDeficit + (16 * Ds + 2) * ss := by
      ext ss; ring
    rw [hEq]
    simpa using ((hasDerivAt_id stockSmall).const_mul (16 * Ds + 2)).const_add (2 * lapseDeficit)
  have hAxisDeriv :
      HasDerivAt (fun d => B 0 * (1 - 2 * 0 ^ 2 *
        ((1 - d) * (2 * A2 / a ^ 2 - A4 * 0 ^ 2 / a ^ 4) / 2 + remaining * diffuse3 +
          (incoming + (1 - remaining) * (stock - (1 - d) * a * Ptotal / 2)) * Q3)) / 2) 0 δ := by
    have hEq :
        (fun d => B 0 * (1 - 2 * 0 ^ 2 *
          ((1 - d) * (2 * A2 / a ^ 2 - A4 * 0 ^ 2 / a ^ 4) / 2 + remaining * diffuse3 +
            (incoming + (1 - remaining) * (stock - (1 - d) * a * Ptotal / 2)) * Q3)) / 2) =
        fun _ => B 0 / 2 := by
      ext d; ring
    rw [hEq]
    exact hasDerivAt_const δ (B 0 / 2)
  refine ⟨?_, ?_, by ring, hAxisDeriv, ?_, by norm_num, by ring,
    ⟨by ring, by norm_num, by norm_num⟩, ?_, by ring, hStockDerivL, hStockDerivS,
    ⟨by norm_num, by linarith⟩, ?_⟩
  · intro r hr
    field_simp [ha.ne', hr]
  · intro r
    ring
  · have : 0 < coreSlack * a ^ 2 := by positivity
    linarith
  · linarith
  · have hDen : (16 * Ds + 2 : ℝ) ≠ 0 := by linarith
    field_simp [hDen]
    ring

/-- Direct wiring of the diffuse precursor reserve into `forming_weak_precursor_radius` and
`forming_diffuse_baseline_overshoot`: when `lapseDeficit ≤ available / 8` and
`stockSmall ≤ available / (4 * (16 * Ds + 2))` with `available = Bmin * width / 8 ≤ 1`,
the precursor reaches `3/2 ≤ ray S` and clears `2 * (1 + stockSmall) < ray S + available`,
so `forming_diffuse_baseline_overshoot` yields `2 * (1 + stockSmall) < ray mark`. -/
theorem forming_precursor_wired_baseline_overshoot
    {S width mark Bmin Ds stockSmall lapseDeficit : ℝ}
    {ray speed : ℝ → ℝ} {B mass : ℝ → ℝ → ℝ}
    (hWidth : 0 < width) (hAfter : S + width ≤ mark) (hBmin : 0 < Bmin)
    (hDs : 0 < Ds) (hStockSmall : 0 < stockSmall) (hLapseDef : 0 < lapseDeficit)
    (hAvail : Bmin * width / 8 ≤ 1)
    (hLapseCap : lapseDeficit ≤ (Bmin * width / 8) / 8)
    (hStockCap : stockSmall ≤ (Bmin * width / 8) / (4 * (16 * Ds + 2)))
    (hLaunch : ray (S - 4) = 0)
    (hDiff : Differentiable ℝ ray)
    (hMono : MonotoneOn ray (Icc S mark))
    (hPreDeriv : ∀ t ∈ Icc (S - 4) S, HasDerivAt ray (speed t) t)
    (hPreSpeed : ∀ t ∈ Icc (S - 4) S,
      (1 - lapseDeficit) * (1 - 2 * Ds * stockSmall * (1 / 2 * 4) ^ 2) / 2 ≤ speed t)
    (hLapse : ∀ v ∈ Icc S (S + width), Bmin ≤ B v (ray v))
    (hMass : ∀ v ∈ Icc S (S + width), mass v (ray v) ≤ 9 / 16)
    (hRay : ∀ v ∈ Icc S (S + width),
      deriv ray v = B v (ray v) / 2 * (1 - 2 * mass v (ray v) / ray v)) :
    2 * (1 + stockSmall) < ray mark := by
  let available : ℝ := Bmin * width / 8
  let massDeficit : ℝ := 2 * Ds * stockSmall * ((1 / 2 : ℝ) * 4) ^ 2
  let ε : ℝ := (lapseDeficit + massDeficit) / 2
  have hAvailEq : available = Bmin * width / 8 := rfl
  have hAvailPos : 0 < available := by dsimp [available]; positivity
  have hChart := forming_ray_chart_axis_margins_and_precursor_reserve
    (a := 1) (A2 := 0) (A4 := 0) (Q3 := 0) (Ptotal := 0) (remaining := 0) (δ := 0)
    (stock := 0) (incoming := 0) (diffuse3 := 0) (D := 0) (coreSlack := 1)
    (trialSlack := 1) (outerSlack := 1) (S := S) (Ds := Ds) (stockSmall := stockSmall)
    (lapseDeficit := lapseDeficit) (Bmin := Bmin) (width := width) (B := fun _ => 1)
    zero_lt_one zero_lt_one zero_lt_one hDs hStockSmall hLapseDef
  have hOneSided : 1 / 2 - ε < (1 - lapseDeficit) * (1 - massDeficit) / 2 :=
    hChart.2.2.2.2.2.2.2.2.1
  have hRayS : 2 - 4 * ε ≤ ray S :=
    forming_weak_precursor_radius hLaunch hPreDeriv (fun t ht => hOneSided.le.trans (hPreSpeed t ht))
  have hCostLe : 4 * ε + 2 * stockSmall ≤ available / 2 := by
    have h4eps : 4 * ε + 2 * stockSmall = 2 * lapseDeficit + (16 * Ds + 2) * stockSmall := by
      dsimp only [ε, massDeficit]; ring
    have hDenPos : 0 < 16 * Ds + 2 := by linarith
    have hTerm1 : 2 * lapseDeficit ≤ available / 4 := by linarith [hLapseCap, hAvailEq]
    have hTerm2 : (16 * Ds + 2) * stockSmall ≤ available / 4 := by
      have hMul := mul_le_mul_of_nonneg_left hStockCap hDenPos.le
      calc
        (16 * Ds + 2) * stockSmall ≤
            (16 * Ds + 2) * (available / (4 * (16 * Ds + 2))) := by
          simpa [hAvailEq] using hMul
        _ = available / 4 := by field_simp [hDenPos.ne']
    linarith
  have hStart : 3 / 2 ≤ ray S := by linarith [hAvail, hAvailEq, hStockSmall, hCostLe, hRayS]
  have hMargin : 2 * (1 + stockSmall) < ray S + Bmin * width / 8 := by
    linarith [hAvailPos, hAvailEq, hCostLe, hRayS]
  exact forming_diffuse_baseline_overshoot hWidth hAfter hBmin hDiff hMono hStart hMargin
    hLapse hMass hRay

/-! ### Section 6: Master Return Theorem -/

/-- Master return bundle combining all kernel-checked early-retarded, late radial escape,
pre-retirement and late geodesic energy rate, and forming trapped band / ray bracket / ray chart
theorems on standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem matched_history_retarded_and_forming_master_return
    {T : Matrix (Fin 4) (Fin 4) ℝ} (hSym : Tᵀ = T)
    -- Nonzero weak ordinary-cone perturbation inputs (early-retarded masks)
    {sign ab ac ax εMask : ℝ} (hSignAbs : |sign| = 1)
    (hεMask0 : 0 ≤ εMask) (hεMask1 : εMask ≤ 1)
    (hab : |ab| ≤ εMask) (hac : |ac| ≤ εMask) (hax : |ax| ≤ εMask)
    -- Early-retarded cap same-radius taper & 4D cone inputs
    {uCap RCap mCap maxMassCap depthCap lapseCap cCap zetaChiCap sinThetaCap
      duCap drCap dVCap θDotCap φDotCap epsCap cAgeCap : ℝ}
    (hRCap1 : 1 ≤ RCap) (hmCap0 : 0 ≤ mCap) (hmCapLe : mCap ≤ maxMassCap)
    (hdCap0 : 0 ≤ depthCap) (hdCapLe : depthCap ≤ lapseCap / RCap)
    (hcCap : 0 < cCap) (hCCap : cCap ≤ 1 - 2 * mCap / RCap)
    (huCap : uCap < 0) (hEpsCap : 0 ≤ epsCap) (hDeltaCapLe : epsCap / (-uCap) ≤ 1)
    (hZetaCap : zetaChiCap ∈ Icc 0 1) (hcAgeCap : 0 < cAgeCap)
    (hRAgeCap : cAgeCap * (-uCap) ≤ RCap) (hduCap : 0 < duCap)
    (hCausalCap4 :
      let delta := epsCap / (-uCap)
      let a := 1 - delta * zetaChiCap
      ![duCap, drCap, θDotCap, φDotCap] ⬝ᵥ
        (exteriorMetric4 (-1) (Real.exp (-a * depthCap)) (1 - 2 * a * mCap / RCap)
          RCap sinThetaCap).mulVec ![duCap, drCap, θDotCap, φDotCap] ≤ 0)
    (hClockCap : dVCap = duCap + 2 / (Real.exp (-depthCap) * (1 - 2 * mCap / RCap)) * drCap)
    -- Early-retarded base held-lapse, compensation, width, and P^(-2) inputs
    {rBase sB BPlus BBar XBase BBase LBase mBase blendBase P1Base P1xBase
      DBase b0Base PBase hbarBase stressDivBase : ℝ}
    (hrBase : 0 < rBase) (hsB : 0 < sB) (hBBar : 0 < BBar) (hXBase : 0 < XBase)
    (hDBase : 0 ≤ DBase) (hb0Base : 0 ≤ b0Base) (hPBase : 0 < PBase)
    -- Late radial escape, ℐ^+ limit, and fractional outgoing curve inputs
    {B C N : ℝ → ℝ} {w B' C' N' E r sinTheta clockDot θDot φDot ζ e z : ℝ}
    (hBw : 0 < B w) (hCw : 0 < C w) (hNw : 0 < N w) (he : 0 < e)
    (hdB : HasDerivAt B B' w) (hdC : HasDerivAt C C' w) (hdN : HasDerivAt N N' w)
    {B_scri C_scri : ℝ → ℝ}
    (hBScri : Tendsto (fun x : ℝ => B_scri (1 / x)) (𝓝[>] 0) (𝓝 1))
    (hCScri : Tendsto (fun x : ℝ => C_scri (1 / x)) (𝓝[>] 0) (𝓝 1))
    {r0Esc tubeEsc u0Esc : ℝ} (hr0Esc : 0 ≤ r0Esc)
    {zetaEsc : ℝ → ℝ} (hzetaEsc : Continuous zetaEsc)
    (hswitchEsc : ∀ s, zetaEsc s ∈ Icc (0 : ℝ) 1) (hswitchTailEsc : ∀ s ≥ tubeEsc, zetaEsc s = 1)
    {stockSlopeEsc : ℝ → ℝ} {fractionEsc massEsc : ℝ → ℝ → ℝ}
    (hStockEsc : IntegrableOn stockSlopeEsc (Ioi (0 : ℝ))) (hStockContEsc : Continuous stockSlopeEsc)
    (hStockNonnegEsc : ∀ s ≥ 0, 0 ≤ stockSlopeEsc s)
    (hfracEsc : ∀ u ≥ u0Esc, Continuous (fractionEsc u))
    (hrangeEsc : ∀ u ≥ u0Esc, ∀ s ≥ 0, fractionEsc u s ∈ Icc (0 : ℝ) 1)
    (hweakEsc : ∀ u ≥ u0Esc, ∀ s ≥ 0, 2 * massEsc u s / s ≤ 1 / 4)
    {b γ K_d k M : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hk : 0 < k)
    -- Forming trapped band, ray bracket, and ray chart inputs
    {F : ℝ → ℝ} {v dF κ deficit : ℝ}
    (hr : 0 < r) (hFv : 0 < F v) (hdF : HasDerivAt F dF v)
    (hκ : 0 < κ) (hDef : 0 < deficit)
    {Bmin Bmax L Ptotal Tadv Kgron Ds width : ℝ}
    (hBmin : 0 < Bmin) (hBmax : 0 < Bmax) (hDs : 0 < Ds) :
    -- 1. Early-retarded source, cap (derived hOptical), masks (nonzero perturbation), and base
    (nullTraceReverse4 T 0 0 = T 0 0 ∧
      nullTraceReverse4 T 1 1 = T 1 1 ∧
      nullTraceReverse4 T 0 1 + (nullTraceReverse4 T 2 2 + nullTraceReverse4 T 3 3) / 2 =
        T 0 1 + (T 2 2 + T 3 3) / 2) ∧
    (tangentQuarterTurn4 * T * tangentQuarterTurn4ᵀ = T ↔
      T 0 2 = 0 ∧ T 0 3 = 0 ∧ T 1 2 = 0 ∧ T 1 3 = 0 ∧ T 2 3 = 0 ∧ T 3 3 = T 2 2) ∧
    (0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) ∧ (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1) ∧
    (let delta := epsCap / (-uCap)
     let a := 1 - delta * zetaChiCap
     let Bcap := Real.exp (-a * depthCap)
     let Ccap := 1 - 2 * a * mCap / RCap
     let stockProd := Real.exp (-depthCap) * (1 - 2 * mCap / RCap)
     let Kcap := Real.exp lapseCap * (lapseCap + 2 * maxMassCap / cCap)
     (Bcap * Ccap / stockProd =
       Real.exp (delta * zetaChiCap * depthCap) *
         (1 + delta * zetaChiCap * (2 * mCap / (RCap * (1 - 2 * mCap / RCap))))) ∧
       (Bcap * Ccap / stockProd - 1 ≤ Kcap * (epsCap / (-uCap)) / RCap) ∧
       (-((Kcap * epsCap / cAgeCap) * duCap / uCap ^ 2) ≤ dVCap)) ∧
    (perturbedOrdinaryCone2 sign 0 0 0 = 0 ∧
      (∀ i j, |perturbedOrdinaryCone2 sign ab ac ax i j| ≤ 11 * εMask)) ∧
    (let sB' := (BPlus / rBase ^ 2) / (BBar / sB ^ 2)
     let ω := rBase / sB
     let timeChange := 2 * P1Base / XBase - P1xBase
     let radialChange := P1xBase - P1Base / XBase
     let ν := 1 / (8 * (DBase + 1))
     let γb := b0Base / (2 * (DBase + 1))
     (-ω ^ 2 * BBar * sB' + BPlus = 0) ∧
       HasDerivAt (fun m' : ℝ => (retardedMetric2 BBase (1 - 2 * m' / XBase)) 0 0)
         (2 * BBase ^ 2 / XBase) mBase ∧
       HasDerivAt (fun b' : ℝ => ![1, b' * LBase] ⬝ᵥ
         (retardedMetric2 BBase (1 - 2 * mBase / XBase)).mulVec ![1, b' * LBase])
         (-2 * BBase * LBase) blendBase ∧
       ((2 * BBase ^ 2 / XBase) * XBase * LBase / BBase + (-2 * BBase * LBase) = 0) ∧
       (-2 * BBase ^ 2 * timeChange - 2 * BBase ^ 2 * radialChange +
         2 * BBase ^ 2 * P1Base / XBase = 0) ∧
       (3 / 8 < 1 / 2 - ν * DBase ∧ b0Base / 2 ≤ b0Base - γb * DBase) ∧
       ((PBase * XBase) ^ 2 * (hbarBase * PBase ^ (-(4 : ℝ)) * stressDivBase) =
         hbarBase * PBase ^ (-(2 : ℝ)) * XBase ^ 2 * stressDivBase)) ∧
    -- 2. Late radial escape: tube match, ℐ^+ limit, wired LateRadialEscape curve, & tail integrals
    ((toTime2 1)ᵀ * retiredMetric2 (B w) (C w) 1 * (toTime2 1) =
      retardedMetric2 (B w) (C w)) ∧
    (Tendsto (unphysicalCompactifiedMetric2 B_scri C_scri) (𝓝[>] 0) (𝓝 scriPlusBoundary2) ∧
      scriPlusBoundary2.det = -1 ∧ scriPlusBoundary2 * scriPlusBoundary2 = 1 ∧
      scriPlusBoundary2 1 1 = 0) ∧
    (let BEsc := fractionalEscapeLapse stockSlopeEsc fractionEsc
     let CEsc := fun u s => 1 - 2 * massEsc u s / s
     ∃ U : ℝ → ℝ, U r0Esc = u0Esc ∧
       (∀ s ≥ r0Esc, u0Esc ≤ U s ∧ DifferentiableAt ℝ U s ∧
         0 < deriv U s + zetaEsc s * (BEsc (U s) s * CEsc (U s) s)⁻¹ ∧
         ![deriv U s, 1] ⬝ᵥ
           ((toTime2 (zetaEsc s))ᵀ * retiredMetric2 (BEsc (U s) s) (CEsc (U s) s) (zetaEsc s) *
             (toTime2 (zetaEsc s))).mulVec ![deriv U s, 1] ≤ 0) ∧
       (∀ s ≥ tubeEsc, U s = U tubeEsc) ∧
       Tendsto (fun s => ∫ t in (max r0Esc tubeEsc)..s, BEsc (U (max r0Esc tubeEsc)) t)
         atTop atTop) ∧
    Tendsto (fun t : ℝ =>
      2 * K_d * (4 : ℝ) ^ (3 + k) / (3 * t ^ (1 + k)) + 2 * M / (γ ^ 3 * t))
      atTop (𝓝 0) ∧
    ((∫ s in Ioi b, s ^ (-2 - k)) = b ^ (-1 - k) / (1 + k)) ∧
    -- 3. Full 4D retarded & late affine geodesic Euler energy rates retaining both angular velocities
    (let p := (B w) ^ 2 * C w * clockDot
     let v4 : Fin 4 → ℝ := ![clockDot, -(p - E) / B w, θDot, φDot]
     HasDerivAt (fun t => -(v4 ⬝ᵥ (exteriorMetric4 (-1) (B t) (C t) r sinTheta).mulVec v4) / 2)
       ((E * B' / B w + p * C' / (2 * C w)) * clockDot) w) ∧
    (let shift := ζ * (1 / (N w * Real.sqrt (C w)) - 1)
     let rDot := Real.sqrt (C w) * e * z
     let tDot := e / N w - shift * rDot
     let v4 : Fin 4 → ℝ := ![tDot, rDot, θDot, φDot]
     HasDerivAt (fun s => -(v4 ⬝ᵥ (lateMetric4 (N s) (C s) ζ r sinTheta).mulVec v4) / 2)
       (e ^ 2 * ((1 - ζ * z) * (N' / N w) + z * (z - ζ) * (C' / C w) / 2)) w ∧
       (1 - ζ * z) ^ 2 - (z - ζ) ^ 2 = (z - 1) * (z + 1) * (ζ - 1) * (ζ + 1)) ∧
    -- 4. Forming trapped band, ray bracket & ray chart: area expansions, nonminimal mean,
    --    Gronwall K1 → ∞ vanishing limit, and precursor half-reserve attainment
    (2 * jordanOutgoingAreaRate F v r (B w) (C w) / jordanArealRadius r (F v) =
      B w * C w / r - dF / F v) ∧
    (2 * jordanIngoingAreaRate F v r / jordanArealRadius r (F v) = -(2 / r)) ∧
    (1 - κ * (Real.sqrt (6 * deficit / κ)) ^ 2 / 6 = 1 - deficit) ∧
    (1 - 2 * ((1 / 2 : ℝ) + 1 / 16) / (3 / 2) = 1 / 4 ∧
      Tendsto (fun K1' : ℝ => 2 * L * Bmax * Real.exp (Kgron * Tadv) / (Bmin * K1'))
        atTop (𝓝 0)) ∧
    (let available := Bmin * width / 8
     4 * (((available / 8) +
       2 * Ds * (available / (4 * (16 * Ds + 2))) * ((1 / 2 : ℝ) * 4) ^ 2) / 2) +
       2 * (available / (4 * (16 * Ds + 2))) = available / 2) := by
  have hTR := early_retarded_null_trace_reversal_preserves_prices T hSym
  have hQT := early_retarded_quarter_turn_invariance_iff T hSym
  have hDec := early_retarded_crossed_and_base_decay_exponents
  have hCap := early_retarded_cap_cone_and_optical_return hRCap1 hmCap0 hmCapLe hdCap0 hdCapLe
    hcCap hCCap huCap hEpsCap hDeltaCapLe hZetaCap hcAgeCap hRAgeCap hduCap hCausalCap4 hClockCap
  have hMask := early_retarded_masks_perturbed_cone_margin (sign := sign) (ab := ab) (ac := ac)
    (ax := ax) (ε := εMask) hSignAbs
  have hMaskBound := hMask.2.2.2.2.2 hεMask0 hεMask1 hab hac hax
  have hBase := early_retarded_base_lapse_compensation_and_width
    (r := rBase) (sB := sB) (BPlus := BPlus) (BBar := BBar) (X := XBase) (B := BBase)
    (L := LBase) (m := mBase) (blend := blendBase) (P1 := P1Base) (P1x := P1xBase)
    (D := DBase) (b0 := b0Base) (P := PBase) (hbar := hbarBase) (stressDiv := stressDivBase)
    hrBase hsB hBBar hXBase hDBase hb0Base hPBase
  have hLate := late_escape_five_chart_waiting_and_matches (B := B w) (C := C w) (F := 1)
    (Ntrain := 1) (Btrain := 1) (V' := 1) (ζ := 1) (uDot := 0) hBw hCw zero_lt_one zero_lt_one
  have hScri := late_escape_scri_plus_limit hBScri hCScri
  have hEsc := late_escape_wired_fractional_outgoing_curve hr0Esc hzetaEsc hswitchEsc
    hswitchTailEsc hStockEsc hStockContEsc hStockNonnegEsc hfracEsc hrangeEsc hweakEsc
  have hTail := late_escape_core_bump_integrals_and_tails (b := b) (γ := γ) (M := M)
    (densityCap := 0) (K_d := K_d) (k := k) (norm := 1) (enclosed := 0) (baseInt := 0)
    hb hγ hk zero_lt_one
  have hEuler := pre_retirement_4d_euler_energy_rate (sign := -1) (Or.inl rfl)
    (r := r) (sinTheta := sinTheta) (clockDot := clockDot) (θDot := θDot) (φDot := φDot)
    (E := E) hBw hCw hdB hdC
  have hLateEuler := late_geodesic_4d_euler_energy_rate (N := N) (C := C) (t := w)
    (N' := N') (C' := C') (ζ := ζ) (r := r) (sinTheta := sinTheta) (e := e) (z := z)
    (tDot0 := 0) (rDot0 := 0) (θDot := θDot) (φDot := φDot) (xDotX := 0)
    hNw hCw he hr hdN hdC
  have hForm := forming_trapped_band_null_pair_expansions_and_mean (B := B w) (C := C w)
    hr hFv hdF hκ hDef
  have hBr := forming_ray_bracket_delay_tuning_and_gronwall_limit
    (a := 1) (d1 := 0) (d2 := 0) (K0 := 1) (K1 := 1) (D := 0) (Bmin := Bmin) (Bmax := Bmax)
    (L := L) (Ptotal := Ptotal) (T := Tadv) (K := Kgron) (r := 1) (δ := 0) (δCmp := 0)
    (mOther := 0) (μ := 0) (core := 0) (stock := 0) (diffuse := 0) (Q := 0) (retained := 0)
    (cut := 0) (incoming := 0) (Pr := 0) (B := 1)
    zero_lt_one zero_lt_one zero_lt_one hBmin hBmax zero_lt_one le_rfl
  have hCh := forming_ray_chart_axis_margins_and_precursor_reserve
    (a := 1) (A2 := 0) (A4 := 0) (Q3 := 0) (Ptotal := 0) (remaining := 0) (δ := 0)
    (stock := 0) (incoming := 0) (diffuse3 := 0) (D := 0) (coreSlack := 1)
    (trialSlack := 1) (outerSlack := 1) (S := 0) (Ds := Ds) (stockSmall := 1)
    (lapseDeficit := 1) (Bmin := Bmin) (width := width) (B := fun _ => 1)
    zero_lt_one zero_lt_one zero_lt_one hDs zero_lt_one zero_lt_one
  refine ⟨hTR, hQT, ⟨hDec.2.2.2.2.2.2.2.2.2.2.2.1, hDec.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    hCap,
    ⟨hMask.1, hMaskBound.2.2.2.2⟩,
    ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2.1,
      ⟨hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1⟩, hBase.2.2.2.2.2.2.2.2⟩,
    hLate.2.2.2.2.2.1,
    ⟨hScri.1, hScri.2.2.1, hScri.2.2.2.1, hScri.2.2.2.2⟩,
    hEsc,
    hTail.2.2.2.2.1, hTail.2.2.2.2.2.2, ?_,
    ⟨hLateEuler.2.2.1, hLateEuler.2.2.2.1⟩,
    hForm.2.2.2.1, hForm.2.2.2.2.1, hForm.2.2.2.2.2,
    ⟨hBr.2.2.2.2.2.2.2.2.2.1, hBr.2.2.2.2.2.2.2.2.2.2.2⟩,
    hCh.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  simpa [neg_one_mul] using hEuler.2.2.1

#print axioms early_retarded_null_trace_reversal_preserves_prices
#print axioms early_retarded_quarter_turn_invariance_iff
#print axioms early_retarded_crossed_and_base_decay_exponents
#print axioms early_retarded_source_telescope_at_quarter_ratio
#print axioms early_retarded_cap_causal_cones_4d
#print axioms early_retarded_cap_seam_crossing
#print axioms early_retarded_cap_taper_optical_ratio
#print axioms early_retarded_cap_cone_and_optical_return
#print axioms early_retarded_masks_ordinary_cone_pullback
#print axioms early_retarded_masks_perturbed_cone_margin
#print axioms early_retarded_masks_seam_drift_and_symbol
#print axioms early_retarded_base_lapse_compensation_and_width
#print axioms late_escape_five_chart_waiting_and_matches
#print axioms late_escape_radial_null_geodesic_and_scri_plus
#print axioms late_escape_scri_plus_limit
#print axioms late_escape_wired_fractional_outgoing_curve
#print axioms late_escape_core_bump_integrals_and_tails
#print axioms pre_retirement_4d_euler_energy_rate
#print axioms pre_retirement_seam_splice_and_clock_integrals
#print axioms late_geodesic_4d_euler_energy_rate
#print axioms late_geodesic_saturation_core_and_exterior_rates
#print axioms forming_trapped_band_null_pair_expansions_and_mean
#print axioms forming_trapped_band_collar_margins_and_cap_deriv
#print axioms forming_trapped_band_ba2_mass_shoulder_and_ba3_anchor
#print axioms forming_ray_bracket_delay_tuning_and_gronwall_limit
#print axioms forming_ray_chart_axis_margins_and_precursor_reserve
#print axioms forming_precursor_wired_baseline_overshoot
#print axioms matched_history_retarded_and_forming_master_return

end SixBirdsBH.Singularity
