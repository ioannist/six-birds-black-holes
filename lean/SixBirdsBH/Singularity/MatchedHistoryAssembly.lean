import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Matched Four-Dimensional History Source Identities, AL.1–AL.3 Material Coframe Return,
Replay-Front Weak Equations, Retarded-Metric Radial Ricci, and Penrose Hypothesis Disjunction
(`prop:source`, `thm:history`, Appendix C.3)

Public Lean mechanization of selected algebraic, variational, weak-front, retarded-metric curvature,
schedule-integral, and causal-logic clauses of Proposition `prop:source`
(`paper/manuscript/sections/s04.tex:95-136`), Theorem `thm:history`
(`sections/s04.tex:172-226, 300-316`), and Appendix C.3 (`appendices/app_c.tex:86-96`),
lifting selected exact SymPy identities from `scripts/verify_claims.py` (`verify_conformal_algebra`,
selected AL.1–AL.3 clauses of `verify_material_coframe_return`, the retarded-metric Ricci and
dilation identities of `verify_stock_operator`, the early integral and left-end rate ordering of
`verify_rank_7_blend`, and the raw `F`/`D` clearance of `verify_exact_margins`) into kernel-checked
Lean 4. Additional exact-code checks in `scripts/verify_claims.py` (constructing the radial block
from the actual residual with both mixed rows retained and verifying the anisotropic angular block
in `verify_material_coframe_return`, the `ℓ = 1` stock-operator reduction and frozen-lapse
identification in `verify_stock_operator`/`verify_stock_lapse`, and the Rank 7b blend jets,
envelopes, taper, and overlap controls in `verify_rank_7_blend`) remain exact-code evidence.

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Conformal wave covariance, canonical symplectic cocycle & tied mass scaling
   (`matched_conformal_wave_and_symplectic_cocycle`, lifting `verify_conformal_algebra`):**
   - Exact 4-term conformal wave identity
     `box_new - R_new * Q * φ / 6 = Q³ * (box_φ - R * φ / 6)` (`app_c.tex:90`);
   - Canonical symplectic transformation `M(Q, dQ, ρ) = [[Q, 0], [ρ dQ / Q², 1/Q]]`: preserves
     the symplectic form `J = [[0, 1], [-1, 0]]`, obeys the exact cocycle composition law
     `M(S, dS, ρ / Q²) * M(Q, dQ, ρ) = M(Q S, S dQ + Q dS, ρ)` for `Q, S ≠ 0`, and equals `I_2`
     at `(Q = 1, dQ = 0)`;
   - Tied mass scaling `M = √(8π / c_ε) a_tr^(-4/3)` obeys `8π / M² = c_ε a_tr^(8/3)` for all
     `a_tr > 0, c_ε > 0`.
2. **4D Minkowski conformal Ward divergence & AL.1–AL.3 null-frame material coframe return
   (`matched_ward_connection_divergence_and_trace_reversal`, lifting `verify_conformal_algebra`
   and `verify_material_coframe_return`):**
   - In 4D Minkowski signature `η = diag(-1, 1, 1, 1)`, for EVERY symmetric `4×4` tensor `T`
     (`Tᵀ = T`) and covector `k`, the conformal connection-change contraction obeys
     `-∑_{i,a} η_{ii} (Γ^a_{ii} T_{aν} + Γ^a_{iν} T_{ia}) = -2 (T η k)_ν + (Tr(η T)) k_ν`
     for every component `ν : Fin 4` (`app_c.tex:90`), and `traceReverse4D` is an exact involution
     negating `Tr(η T)`;
   - **AL.3 null-frame action variation & trace-reversal return (`verify_material_coframe_return`):**
     In the 4D null frame `g_null = !![0,-1,0,0; -1,0,0,0; 0,0,1,0; 0,0,0,1]`, for EVERY symmetric
     residual `A`, EVERY symmetric metric perturbation `δ`, and EVERY potential `P : ℝ`:
     the AL.3 kinetic tensor `K = A + P • g_null`, Lagrangian `L = Tr(g_null * K)/2 - P`, and
     metric stress `T_mat = K - L • g_null` satisfy the exact multilinear determinant first-variation
     identity `-(nullDetRate δ / 2) * L - Tr(δ * K)/2 + Tr(δ * T_mat)/2 = 0`, exact 4D null-frame
     trace reversal `traceReverseNull T_mat = A`, and Einstein residual recovery
     `G = κ • (T_known + al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P)`;
   - **AL.1–AL.2 normalized radial null block & scalar Schur identity (selected clauses):** Starting
     from `alRadialBlock γ = !![1, -γ/2; -γ/2, 1]` (`γ ∈ [0, 1]`) and two abstract scalars `m0, m1`,
     proves exact eigenvalues `1 ± γ/2`, exact inverse `alRadialBlockInv γ`, inverse-cost eigenvalues
     `(1 ∓ γ)/(1 ∓ γ/2) ≥ 0` for `2 I - (alRadialBlock γ)⁻¹`, and the scalar transverse Schur
     equality `2 ((m0 / √X)² + (m1 / √Z)²) = 2 (m0² / X + m1² / Z)`. (Constructing the block from
     the actual residual, retaining both mixed rows, and verifying the anisotropic angular block
     remain exact-code evidence in `verify_material_coframe_return`.)
3. **Two separate conditional weak laws (`matched_weak_replay_front_ibp_and_force_cancellation`):**
   - **Piecewise-smooth replay-front weak IBP (genuinely allowing a kink):** For ANY `a ≤ c ≤ b`,
     ANY continuous function `f` on `[a, b]` differentiable on the OPEN subintervals `(a, c)` and
     `(c, b)` (`HasDerivAt f (f'_L x) x` on `Set.Ioo a c` with `f'_L` continuous on `[a, c]`, and
     `HasDerivAt f (f'_R x) x` on `Set.Ioo c b` with `f'_R` continuous on `[c, b]`, genuinely
     allowing `f'_L c ≠ f'_R c`), and ANY `C¹` test function `φ` on `[a, b]` with `φ a = 0` and
     `φ b = 0`:
     `(∫ x in a..c, f'_L x * φ x) + (∫ x in c..b, f'_R x * φ x) = -(∫ x in a..b, f x * φ' x)`;
   - **Algebraic weak force cancellation:** On arbitrary functionals `B_G, B_known, B_cof : V → ℝ`,
     supplied `hWeakEin` (`B_G v = κ (B_known v + B_cof v)`) and `hWeakBianchi` (`B_G v = 0`) with
     `κ ≠ 0` imply `B_cof v = -B_known v`. (Hypersurface variation and identifying the actual
     coframe Euler force remain open obligations.)
4. **Retarded-metric derivation of `Ric_rr = 2 N_r / (r N)`, large-radius positive collar sign,
   early mass-loss schedule, & raw `F`/`D` clearance (`matched_stock_collar_positive_ricci_and_early_schedule`,
   lifting selected clauses of `verify_stock_operator`, `verify_rank_7_blend`, `verify_exact_margins`):**
   - From the actual `2×2` retarded collar metric `h = !![-N² C, -N; -N, 0]`, derives the optical
     pullback matrix identity `Jᵀ h J = (N² C) diag(-1, 1)` (a nondegenerate coordinate change on
     the stock collar `C ≠ 0`), exact inverse `h⁻¹ = !![0, -1/N; -1/N, C]`, exact spherical area
     mass `r (1 - h⁻¹_{rr})/2 = m` for `C = 1 - 2m/r`, exact Christoffel symbol
     `Γ^r_{rr} = ∑_a h^{ra} ∂_r h_{ar} = N_r / N`, exact warped radial Ricci identity
     `R_base * h_{rr}/2 + 2 Γ^r_{rr} / r = 2 N_r / (r N)`, and physical areal-radius dilation
     scaling by `1 / M²`;
   - Wires large-radius domination `r > (C_rem / a_s)^{1/(β - k)}` directly through the supplied
     collar slope floor `a_s r^{-2-k} - C_rem r^{-2-β} ≤ N_r / N` to **derive** `0 < N_r / N`,
     `0 < warpedRicRR`, and `0 < warpedRicRR / M²` (without assuming `0 < N_r`);
   - Exact early mass-loss integral `∫ t in u_1..u, ε / t² = ε / (-u) - ε / (-u_1) → ε / (-u)` as
     `u_1 → -∞` (`u < 0`), left-end minimum ordering `0 < ε/(2U + δ_u)² ≤ ε/(4U²) < ε/U² < ε/(U/4)²`,
     and exact raw `F`/`D` axis clearance `785/100 + 997/1000 * (11 - 505/100) = 1378215/100000 > 1304/100`.
5. **Penrose propositional contraposition & independence controls
   (`matched_penrose_hypothesis_negation_disjunction`):**
   - Valid propositional contraposition conditional on trapping, completeness, and the Penrose
     implication `(NoncompactCauchy ∧ ClosedFutureTrapped ∧ NullConvergence) → ¬FutureNullComplete`
     (with items 2 and 4 of `thm:history` supplying inputs to that consequence), yielding
     `¬NoncompactCauchy ∨ ¬NullConvergence`, paired with 3 explicit truth-table controls showing
     neither individual disjunct is forced alone.
6. **Master bundle (`matched_history_assembly_master_return`):** bundles Theorems 1–5 1-to-1;
   sharing `κ` between Theorems 2 and 3 does NOT link Theorem 3's abstract functionals to the
   scalar front or to Theorem 2's AL.3 stress.

**Remaining written-analysis inputs (external to this Lean module, matching `s04.tex:95-226, 300-316`
and `app_c.tex`):** constructing the full 4D matched-smooth spacetime metric and constrained
formation data, propagating the Hadamard quantum state and renormalized stress tensor, proving
strict positivity of the coframe kinetic matrix on the complete 4D patch cover, full 4D hypersurface
distributional variation and identifying the actual coframe Euler force across replay fronts,
deriving `verify_stock_lapse`'s frozen Weyl lapse slope bound `a_s r^{-2-k} - C_rem r^{-2-β} ≤ N_r / N`,
and verifying the seven pinned parent PDE proofs on one cofinal member remain in the written
analysis and companion public modules.
-/

noncomputable section

open scoped BigOperators Matrix

namespace SixBirdsBH.Singularity.MatchedHistory

/-! ### Section 1: Conformal Wave Covariance, Symplectic Cocycle & Tied Mass Scaling -/

/-- Canonical `2×2` symplectic transformation `M(Q, dQ, ρ)` of `app_c.tex:90`. -/
def canonicalSymplecticMat (Q dQ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Q, 0; ρ * dQ / Q ^ 2, 1 / Q]

/-- Standard `2×2` symplectic form `J = !![0, 1; -1, 0]`. -/
def symplecticJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Theorem 1 (`prop:source`, `app_c.tex:90`, lifting `verify_conformal_algebra`):
1. All four conformal wave coefficients cancel identically:
   `box_new - R_new * Q * φ / 6 = Q ^ 3 * (box_φ - R * φ / 6)`;
2. `M(Q, dQ, ρ)ᵀ * J * M(Q, dQ, ρ) = J` for every `Q ≠ 0`;
3. Exact cocycle composition `M(S, dS, ρ / Q ^ 2) * M(Q, dQ, ρ) = M(Q * S, S * dQ + Q * dS, ρ)`
   for every `Q ≠ 0, S ≠ 0`, and identity endpoint `M(1, 0, ρ) = 1`;
4. Tied mass scaling: for `a_tr > 0, c_ε > 0`, `M = √(8π / c_ε) * a_tr ^ (-4/3)` satisfies
   `8 * π / M ^ 2 = c_ε * a_tr ^ (8 / 3 : ℝ)`. -/
theorem matched_conformal_wave_and_symplectic_cocycle
    (Q S ρ φ R box_φ box_Q grad_cross grad_Q2 dQ dS : ℝ)
    (hQ : Q ≠ 0) (hS : S ≠ 0)
    (a_tr c_ε : ℝ) (ha : 0 < a_tr) (hc : 0 < c_ε) :
    (let box_prod := Q * box_φ + φ * box_Q + 2 * grad_cross;
      let grad_prod := Q * grad_cross + φ * grad_Q2;
      let box_new := Q ^ 2 * box_prod - 2 * Q * grad_prod;
      let R_new := Q ^ 2 * R + 6 * Q * box_Q - 12 * grad_Q2;
      box_new - R_new * Q * φ / 6 = Q ^ 3 * (box_φ - R * φ / 6)) ∧
    ((canonicalSymplecticMat Q dQ ρ)ᵀ * symplecticJ2 * canonicalSymplecticMat Q dQ ρ =
      symplecticJ2) ∧
    (canonicalSymplecticMat S dS (ρ / Q ^ 2) * canonicalSymplecticMat Q dQ ρ =
      canonicalSymplecticMat (Q * S) (S * dQ + Q * dS) ρ) ∧
    (canonicalSymplecticMat 1 0 ρ = 1) ∧
    (let M_tied := Real.sqrt (8 * Real.pi / c_ε) * a_tr ^ (-4 / 3 : ℝ);
      8 * Real.pi / M_tied ^ 2 = c_ε * a_tr ^ (8 / 3 : ℝ)) := by
  have hWave :
      (Q ^ 2 * (Q * box_φ + φ * box_Q + 2 * grad_cross) - 2 * Q * (Q * grad_cross + φ * grad_Q2)) -
        (Q ^ 2 * R + 6 * Q * box_Q - 12 * grad_Q2) * Q * φ / 6 =
      Q ^ 3 * (box_φ - R * φ / 6) := by
    ring
  have hSymp : (canonicalSymplecticMat Q dQ ρ)ᵀ * symplecticJ2 * canonicalSymplecticMat Q dQ ρ =
      symplecticJ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [canonicalSymplecticMat, symplecticJ2, Matrix.mul_apply, Fin.sum_univ_two];
       try field_simp [hQ];
       try ring)
  have hComp : canonicalSymplecticMat S dS (ρ / Q ^ 2) * canonicalSymplecticMat Q dQ ρ =
      canonicalSymplecticMat (Q * S) (S * dQ + Q * dS) ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [canonicalSymplecticMat, Matrix.mul_apply, Fin.sum_univ_two];
       try field_simp [hQ, hS];
       try ring)
  have hId : canonicalSymplecticMat 1 0 ρ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [canonicalSymplecticMat]
  have hMass : 8 * Real.pi / (Real.sqrt (8 * Real.pi / c_ε) * a_tr ^ (-4 / 3 : ℝ)) ^ 2 =
      c_ε * a_tr ^ (8 / 3 : ℝ) := by
    have h8pi : 0 < 8 * Real.pi / c_ε := div_pos (mul_pos (by norm_num) Real.pi_pos) hc
    have hsq : (Real.sqrt (8 * Real.pi / c_ε)) ^ 2 = 8 * Real.pi / c_ε :=
      Real.sq_sqrt (le_of_lt h8pi)
    have hpow_sq : (a_tr ^ (-4 / 3 : ℝ)) ^ 2 = (a_tr ^ (8 / 3 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha), ← Real.rpow_neg (le_of_lt ha)]
      congr 1; norm_num
    have hpow_ne : a_tr ^ (8 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha _)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hc_ne : c_ε ≠ 0 := ne_of_gt hc
    rw [mul_pow, hsq, hpow_sq]
    field_simp [hpow_ne, hpi_ne, hc_ne]
  exact ⟨hWave, hSymp, hComp, hId, hMass⟩

/-! ### Section 2: 4D Ward Divergence & AL.1–AL.3 Null-Frame Material Coframe Return -/

/-- 4D Minkowski metric `η = diag(-1, 1, 1, 1)` on `Fin 4`. -/
def minkowskiEta : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Conformal connection change `Γ^a_{ij} = -δ^a_i k_j - δ^a_j k_i + η_{ij} k^a` (`app_c.tex:90`). -/
def conformalConn (k : Fin 4 → ℝ) (a i j : Fin 4) : ℝ :=
  -(if i = a then k j else 0) - (if j = a then k i else 0) +
    minkowskiEta i j * (minkowskiEta *ᵥ k) a

/-- 4D Minkowski metric trace reversal `T̄ = T - (1/2) (Tr(η T)) η`. -/
def traceReverse4D (T : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  T - ((1 / 2 : ℝ) * Matrix.trace (minkowskiEta * T)) • minkowskiEta

/-- 4D physical null-frame metric `g_null = !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]`
(`verify_material_coframe_return`, `scripts/verify_claims.py:1968-1970`). -/
def nullMetric4D : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- 4D null-frame trace reversal `T̄ = T - (1/2) (Tr(g_null * T)) • g_null`. -/
def traceReverseNull (T : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  T - ((1 / 2 : ℝ) * Matrix.trace (nullMetric4D * T)) • nullMetric4D

/-- AL.3 kinetic tensor `K(A, P) = A + P • g_null`. -/
def al3Kinetic (A : Matrix (Fin 4) (Fin 4) ℝ) (P : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A + P • nullMetric4D

/-- AL.3 Lagrangian `L(A, P) = (1/2) Tr(g_null * K(A, P)) - P`. -/
def al3Lagrangian (A : Matrix (Fin 4) (Fin 4) ℝ) (P : ℝ) : ℝ :=
  Matrix.trace (nullMetric4D * al3Kinetic A P) / 2 - P

/-- AL.3 metric stress `T_mat(A, P) = K(A, P) - L(A, P) • g_null`. -/
def al3Stress (A : Matrix (Fin 4) (Fin 4) ℝ) (P : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  al3Kinetic A P - al3Lagrangian A P • nullMetric4D

/-- Multilinear first variation of `det(g^{-1})` at `nullMetric4D` in direction `δ`. -/
def nullDetRate (δ : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ col : Fin 4, (Matrix.of fun i j : Fin 4 => if j = col then δ i j else nullMetric4D i j).det

/-- AL.1–AL.2 normalized `2×2` radial null block `!![1, -γ/2; -γ/2, 1]`. -/
def alRadialBlock (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -γ / 2; -γ / 2, 1]

/-- Exact inverse of `alRadialBlock γ` for `|γ| < 2`. -/
def alRadialBlockInv (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (1 - γ ^ 2 / 4)) • !![1, γ / 2; γ / 2, 1]

/-- Theorem 2 (`prop:source`, `app_c.tex:90`, lifting `verify_conformal_algebra` and
`verify_material_coframe_return`):
1. **4D Minkowski Ward connection-change divergence & trace reversal:** For EVERY symmetric `4×4`
   `T` (`Tᵀ = T`) and covector `k`:
   `-∑ i, ∑ a, η i i * (Γ a i i * T a ν + Γ a i ν * T i a) = -2 * (T *ᵥ (η *ᵥ k)) ν + Tr(η * T) * k ν`,
   `Tr(η * traceReverse4D T) = -Tr(η * T)`, and `traceReverse4D (traceReverse4D T) = T`;
2. **AL.3 null-frame metric action variation & exact trace-reversal Einstein return:** For EVERY
   symmetric residual `A` (`Aᵀ = A`), EVERY symmetric perturbation `δ` (`δᵀ = δ`), EVERY potential
   `P : ℝ`, and ANY `G, T_known` with `κ ≠ 0`:
   - `nullDetRate δ = -(Matrix.trace (nullMetric4D * δ))` (exact multilinear determinant variation
     at `det(g_null) = -1`);
   - Exact AL.3 action differentiation identity:
     `-(nullDetRate δ / 2) * al3Lagrangian A P - Matrix.trace (δ * al3Kinetic A P) / 2 + Matrix.trace (δ * al3Stress A P) / 2 = 0`;
   - Exact 4D null-frame trace reversal recovers the residual `A`: `traceReverseNull (al3Stress A P) = A`;
   - Exact Einstein residual recovery from the AL.3 stress:
     `G = κ • (T_known + al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P)`;
3. **AL.1–AL.2 normalized radial null block, inverse cost `≤ 2`, & transverse Schur reserve:**
   For EVERY `γ ∈ [0, 1]` and `X > 0, Z > 0`, `m0, m1 : ℝ`:
   - Exact null eigenvalues: `alRadialBlock γ *ᵥ ![1, 1] = (1 - γ / 2) • ![1, 1]` and
     `alRadialBlock γ *ᵥ ![1, -1] = (1 + γ / 2) • ![1, -1]`;
   - Exact inverse `alRadialBlock γ * alRadialBlockInv γ = 1` and inverse-cost eigenvalues
     `((2 : ℝ) • 1 - alRadialBlockInv γ) *ᵥ ![1, 1] = ((1 - γ) / (1 - γ / 2)) • ![1, 1]` (`≥ 0`) and
     `((2 : ℝ) • 1 - alRadialBlockInv γ) *ᵥ ![1, -1] = ((1 + γ) / (1 + γ / 2)) • ![1, -1]` (`≥ 0`);
   - Exact transverse Schur cost `2 * ((m0 / Real.sqrt X) ^ 2 + (m1 / Real.sqrt Z) ^ 2) = 2 * (m0 ^ 2 / X + m1 ^ 2 / Z)`. -/
theorem matched_ward_connection_divergence_and_trace_reversal
    (T A δ G T_known : Matrix (Fin 4) (Fin 4) ℝ)
    (hTsym : Tᵀ = T) (hδsym : δᵀ = δ)
    (k : Fin 4 → ℝ) (P κ : ℝ) (hκ : κ ≠ 0)
    (γ X Z m0 m1 : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hX : 0 < X) (hZ : 0 < Z) :
    ((∀ ν : Fin 4,
        -(∑ i : Fin 4, ∑ a : Fin 4,
          minkowskiEta i i * (conformalConn k a i i * T a ν + conformalConn k a i ν * T i a)) =
        -2 * (T *ᵥ (minkowskiEta *ᵥ k)) ν + Matrix.trace (minkowskiEta * T) * k ν) ∧
      Matrix.trace (minkowskiEta * traceReverse4D T) = -Matrix.trace (minkowskiEta * T) ∧
      traceReverse4D (traceReverse4D T) = T) ∧
    (nullDetRate δ = -(Matrix.trace (nullMetric4D * δ)) ∧
      (-(nullDetRate δ / 2) * al3Lagrangian A P - Matrix.trace (δ * al3Kinetic A P) / 2 +
        Matrix.trace (δ * al3Stress A P) / 2 = 0) ∧
      traceReverseNull (al3Stress A P) = A ∧
      G = κ • (T_known + al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P)) ∧
    (alRadialBlock γ *ᵥ ![1, 1] = (1 - γ / 2) • ![1, 1] ∧
      alRadialBlock γ *ᵥ ![1, -1] = (1 + γ / 2) • ![1, -1] ∧
      alRadialBlock γ * alRadialBlockInv γ = 1 ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, 1] =
        ((1 - γ) / (1 - γ / 2)) • ![1, 1] ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, -1] =
        ((1 + γ) / (1 + γ / 2)) • ![1, -1] ∧
      0 ≤ (1 - γ) / (1 - γ / 2) ∧ 0 ≤ (1 + γ) / (1 + γ / 2) ∧
      2 * ((m0 / Real.sqrt X) ^ 2 + (m1 / Real.sqrt Z) ^ 2) = 2 * (m0 ^ 2 / X + m1 ^ 2 / Z)) := by
  have hsym : ∀ i j : Fin 4, T j i = T i j := fun i j => by
    have h := congrFun (congrFun hTsym i) j
    simpa [Matrix.transpose_apply] using h
  have hWard : ∀ ν : Fin 4,
      -(∑ i : Fin 4, ∑ a : Fin 4,
        minkowskiEta i i * (conformalConn k a i i * T a ν + conformalConn k a i ν * T i a)) =
      -2 * (T *ᵥ (minkowskiEta *ᵥ k)) ν + Matrix.trace (minkowskiEta * T) * k ν := by
    intro ν
    have h10 : T 1 0 = T 0 1 := hsym 0 1
    have h20 : T 2 0 = T 0 2 := hsym 0 2
    have h30 : T 3 0 = T 0 3 := hsym 0 3
    have h21 : T 2 1 = T 1 2 := hsym 1 2
    have h31 : T 3 1 = T 1 3 := hsym 1 3
    have h32 : T 3 2 = T 2 3 := hsym 2 3
    fin_cases ν
    · simp [Fin.sum_univ_four, minkowskiEta, conformalConn, Matrix.mulVec, dotProduct,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, h10, h20, h30]; ring
    · simp [Fin.sum_univ_four, minkowskiEta, conformalConn, Matrix.mulVec, dotProduct,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, h10, h21, h31]; ring
    · simp [Fin.sum_univ_four, minkowskiEta, conformalConn, Matrix.mulVec, dotProduct,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, h20, h21, h32]; ring
    · simp [Fin.sum_univ_four, minkowskiEta, conformalConn, Matrix.mulVec, dotProduct,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, h30, h31, h32]; ring
  have hEta2 : minkowskiEta * minkowskiEta = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiEta, Matrix.mul_apply, Fin.sum_univ_four]
  have hTrEta : Matrix.trace (minkowskiEta * minkowskiEta) = 4 := by
    rw [hEta2, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hTrRev : Matrix.trace (minkowskiEta * traceReverse4D T) = -Matrix.trace (minkowskiEta * T) := by
    unfold traceReverse4D
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hTrEta, smul_eq_mul]
    ring
  have hInvol : traceReverse4D (traceReverse4D T) = T := by
    unfold traceReverse4D
    rw [show Matrix.trace (minkowskiEta * (T - ((1 / 2 : ℝ) * Matrix.trace (minkowskiEta * T)) • minkowskiEta)) =
        -Matrix.trace (minkowskiEta * T) from hTrRev]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Part 2: AL.3 null-frame metric action variation & trace-reversal Einstein return
  have hNull2 : nullMetric4D * nullMetric4D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nullMetric4D, Matrix.mul_apply, Fin.sum_univ_four]
  have hTrNull : Matrix.trace (nullMetric4D * nullMetric4D) = 4 := by
    rw [hNull2, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hδ10 : δ 1 0 = δ 0 1 := by
    have h := congrFun (congrFun hδsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have hDetRate : nullDetRate δ = -(Matrix.trace (nullMetric4D * δ)) := by
    have hdet4 : ∀ M : Matrix (Fin 4) (Fin 4) ℝ,
        M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
                M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
                M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
                M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
      intro M
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp; ring
    have hc0 : (Matrix.of fun i j : Fin 4 => if j = 0 then δ i j else nullMetric4D i j).det = δ 1 0 := by
      rw [hdet4]
      simp [Matrix.det_fin_three, nullMetric4D, Fin.succAbove]
    have hc1 : (Matrix.of fun i j : Fin 4 => if j = 1 then δ i j else nullMetric4D i j).det = δ 0 1 := by
      rw [hdet4]
      simp [Matrix.det_fin_three, nullMetric4D, Fin.succAbove]
    have hc2 : (Matrix.of fun i j : Fin 4 => if j = 2 then δ i j else nullMetric4D i j).det = -δ 2 2 := by
      rw [hdet4]
      simp [Matrix.det_fin_three, nullMetric4D, Fin.succAbove]
    have hc3 : (Matrix.of fun i j : Fin 4 => if j = 3 then δ i j else nullMetric4D i j).det = -δ 3 3 := by
      rw [hdet4]
      simp [Matrix.det_fin_three, nullMetric4D, Fin.succAbove]
    unfold nullDetRate
    rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, nullMetric4D, hδ10]
    ring
  have hActionVar : -(nullDetRate δ / 2) * al3Lagrangian A P -
      Matrix.trace (δ * al3Kinetic A P) / 2 + Matrix.trace (δ * al3Stress A P) / 2 = 0 := by
    have hTrSym : Matrix.trace (δ * nullMetric4D) = Matrix.trace (nullMetric4D * δ) :=
      Matrix.trace_mul_comm _ _
    unfold al3Stress
    rw [hDetRate, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, hTrSym]
    ring
  have hStressRevAll : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, traceReverseNull (al3Stress M P) = M := by
    intro M
    have hTrKin : Matrix.trace (nullMetric4D * al3Kinetic M P) =
        Matrix.trace (nullMetric4D * M) + 4 * P := by
      unfold al3Kinetic
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, hTrNull, smul_eq_mul]
      ring
    have hLag : al3Lagrangian M P = Matrix.trace (nullMetric4D * M) / 2 + P := by
      unfold al3Lagrangian; rw [hTrKin]; ring
    have hStress_eq : al3Stress M P = M - (Matrix.trace (nullMetric4D * M) / 2) • nullMetric4D := by
      unfold al3Stress al3Kinetic
      rw [hLag]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hTrStress : Matrix.trace (nullMetric4D * al3Stress M P) = -Matrix.trace (nullMetric4D * M) := by
      rw [hStress_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
        hTrNull, smul_eq_mul]
      ring
    unfold traceReverseNull
    rw [hTrStress, hStress_eq]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hStressRev : traceReverseNull (al3Stress A P) = A := hStressRevAll A
  have hNullInvol : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, traceReverseNull (traceReverseNull M) = M := by
    intro M
    have h1 : Matrix.trace (nullMetric4D * traceReverseNull M) = -Matrix.trace (nullMetric4D * M) := by
      unfold traceReverseNull
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hTrNull, smul_eq_mul]
      ring
    unfold traceReverseNull
    rw [show Matrix.trace (nullMetric4D * (M - ((1 / 2 : ℝ) * Matrix.trace (nullMetric4D * M)) • nullMetric4D)) =
        -Matrix.trace (nullMetric4D * M) from h1]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hEinAL3 : G = κ • (T_known + al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P) := by
    have hStress_id : al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P = κ⁻¹ • G - T_known := by
      calc al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P
          = traceReverseNull (traceReverseNull (al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P)) :=
            (hNullInvol _).symm
        _ = traceReverseNull (traceReverseNull (κ⁻¹ • G - T_known)) := by
            rw [hStressRevAll]
        _ = κ⁻¹ • G - T_known := hNullInvol _
    rw [hStress_id, add_sub_cancel, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  -- Part 3: AL.1–AL.2 radial null block, inverse cost ≤ 2, & Schur reserve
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
  have hRadInv : alRadialBlock γ * alRadialBlockInv γ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [alRadialBlock, alRadialBlockInv, Matrix.mul_apply, Fin.sum_univ_two];
       try field_simp [hden_ne, hden4]; try ring)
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
  have hSchur : 2 * ((m0 / Real.sqrt X) ^ 2 + (m1 / Real.sqrt Z) ^ 2) =
      2 * (m0 ^ 2 / X + m1 ^ 2 / Z) := by
    rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hX), Real.sq_sqrt (le_of_lt hZ)]
  exact ⟨⟨hWard, hTrRev, hInvol⟩,
    ⟨hDetRate, hActionVar, hStressRev, hEinAL3⟩,
    ⟨hEigP, hEigM, hRadInv, hCostP, hCostM, hCostP_nn, hCostM_nn, hSchur⟩⟩

/-! ### Section 3: Piecewise-Smooth Replay-Front Weak IBP & Variational Force Cancellation -/

/-- Theorem 3 (`prop:source`, `s04.tex:105-128` — Two separate conditional weak laws: piecewise-`C¹`
replay-front weak IBP with genuine derivative kink across `c`, plus algebraic weak force cancellation):
1. **Replay-front jump cancellation (genuinely allowing `f'_L c ≠ f'_R c`):** Let `a ≤ c ≤ b`, let
   `f : ℝ → ℝ` be continuous on `[a, b]` and differentiable on the OPEN subintervals `(a, c)` and
   `(c, b)` (`HasDerivAt f (f'_L x) x` on `Set.Ioo a c` with `f'_L` continuous on `[a, c]`, and
   `HasDerivAt f (f'_R x) x` on `Set.Ioo c b` with `f'_R` continuous on `[c, b]`), and let
   `φ : ℝ → ℝ` be `C¹` on `[a, b]` with `φ a = 0` and `φ b = 0`. Then:
   `(∫ x in a..c, f'_L x * φ x) + (∫ x in c..b, f'_R x * φ x) = -(∫ x in a..b, f x * φ' x)`
   (continuity of `f` across the replay front cancels the boundary terms `± f c * φ c` identically,
   without requiring `f` to be differentiable at `c`);
2. **Algebraic weak force cancellation:** On arbitrary functionals `B_G, B_known, B_cof : V → ℝ`,
   supplied `hWeakEin` (`∀ v, B_G v = κ * (B_known v + B_cof v)`) and `hWeakBianchi` (`∀ v, B_G v = 0`)
   with `κ ≠ 0` imply `∀ v, B_cof v = -B_known v`. (The 4D hypersurface variation and identification
   of the actual coframe Euler force are separate open obligations.) -/
theorem matched_weak_replay_front_ibp_and_force_cancellation
    (a c b : ℝ) (hac : a ≤ c) (hcb : c ≤ b)
    (f f'_L f'_R φ φ' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_L : ∀ x ∈ Set.Ioo a c, HasDerivAt f (f'_L x) x)
    (hf_R : ∀ x ∈ Set.Ioo c b, HasDerivAt f (f'_R x) x)
    (hf'_L_cont : ContinuousOn f'_L (Set.Icc a c))
    (hf'_R_cont : ContinuousOn f'_R (Set.Icc c b))
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ'_cont : ContinuousOn φ' (Set.Icc a b))
    (hφa : φ a = 0) (hφb : φ b = 0)
    {V : Type*} (B_G B_known B_cof : V → ℝ) (κ : ℝ) (hκ : κ ≠ 0)
    (hWeakEin : ∀ v : V, B_G v = κ * (B_known v + B_cof v))
    (hWeakBianchi : ∀ v : V, B_G v = 0) :
    ((∫ x in a..c, f'_L x * φ x) + (∫ x in c..b, f'_R x * φ x) =
      -(∫ x in a..b, f x * φ' x)) ∧
    (∀ v : V, B_cof v = -B_known v) := by
  have hsub_L : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hcb
  have hsub_R : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hac
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hf_cont_L : ContinuousOn f (Set.Icc a c) := hf_cont.mono hsub_L
  have hf_cont_R : ContinuousOn f (Set.Icc c b) := hf_cont.mono hsub_R
  have hL : (∫ x in a..c, f'_L x * φ x) + (∫ x in a..c, f x * φ' x) = f c * φ c - f a * φ a := by
    have hprod : ∀ x ∈ Set.Ioo a c,
        HasDerivAt (fun t => f t * φ t) (f'_L x * φ x + f x * φ' x) x :=
      fun x hx => (hf_L x hx).mul (hφ x (hsub_L (Set.Ioo_subset_Icc_self hx)))
    have hint1 : IntervalIntegrable (fun x => f'_L x * φ x) MeasureTheory.volume a c :=
      ContinuousOn.intervalIntegrable_of_Icc hac (hf'_L_cont.mul (hφ_cont.mono hsub_L))
    have hint2 : IntervalIntegrable (fun x => f x * φ' x) MeasureTheory.volume a c :=
      ContinuousOn.intervalIntegrable_of_Icc hac (hf_cont_L.mul (hφ'_cont.mono hsub_L))
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
      (hf_cont_L.mul (hφ_cont.mono hsub_L)) hprod (hint1.add hint2)
  have hR : (∫ x in c..b, f'_R x * φ x) + (∫ x in c..b, f x * φ' x) = f b * φ b - f c * φ c := by
    have hprod : ∀ x ∈ Set.Ioo c b,
        HasDerivAt (fun t => f t * φ t) (f'_R x * φ x + f x * φ' x) x :=
      fun x hx => (hf_R x hx).mul (hφ x (hsub_R (Set.Ioo_subset_Icc_self hx)))
    have hint1 : IntervalIntegrable (fun x => f'_R x * φ x) MeasureTheory.volume c b :=
      ContinuousOn.intervalIntegrable_of_Icc hcb (hf'_R_cont.mul (hφ_cont.mono hsub_R))
    have hint2 : IntervalIntegrable (fun x => f x * φ' x) MeasureTheory.volume c b :=
      ContinuousOn.intervalIntegrable_of_Icc hcb (hf_cont_R.mul (hφ'_cont.mono hsub_R))
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb
      (hf_cont_R.mul (hφ_cont.mono hsub_R)) hprod (hint1.add hint2)
  have hglue : (∫ x in a..c, f x * φ' x) + (∫ x in c..b, f x * φ' x) =
      ∫ x in a..b, f x * φ' x := by
    exact intervalIntegral.integral_add_adjacent_intervals
      (ContinuousOn.intervalIntegrable_of_Icc hac (hf_cont_L.mul (hφ'_cont.mono hsub_L)))
      (ContinuousOn.intervalIntegrable_of_Icc hcb (hf_cont_R.mul (hφ'_cont.mono hsub_R)))
  have hIBP : (∫ x in a..c, f'_L x * φ x) + (∫ x in c..b, f'_R x * φ x) =
      -(∫ x in a..b, f x * φ' x) := by
    rw [hφa, mul_zero] at hL
    rw [hφb, mul_zero] at hR
    linarith
  have hForce : ∀ v : V, B_cof v = -B_known v := by
    intro v
    have h0 : κ * (B_known v + B_cof v) = 0 := by rw [← hWeakEin v, hWeakBianchi v]
    have hsum : B_known v + B_cof v = 0 := (mul_eq_zero.mp h0).resolve_left hκ
    linarith
  exact ⟨hIBP, hForce⟩

/-! ### Section 4: Retarded-Metric Derivation of `Ric_rr > 0`, Early Schedule Integral, & Margins -/

/-- Actual `2×2` retarded collar metric `h = !![-N² C, -N; -N, 0]` (`verify_stock_operator:410`). -/
def retardedMetric2D (N C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-N ^ 2 * C, -N; -N, 0]

/-- Inverse `2×2` retarded collar metric `h⁻¹ = !![0, -1/N; -1/N, C]`. -/
def retardedMetric2DInv (N C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1 / N; -1 / N, C]

/-- Optical coordinate Jacobian `du = dt - dx, dr = N C dx` (`verify_stock_operator:411`). -/
def opticalJac2D (N C : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -1; 0, N * C]

/-- Radial derivative `∂_r h` of the retarded collar metric. -/
def retardedMetricDr (N N_r C C_r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(2 * N * N_r * C + N ^ 2 * C_r), -N_r; -N_r, 0]

/-- Radial Christoffel symbol `Γ^r_{rr} = ∑_a h^{ra} ∂_r h_{ar}` (`verify_stock_operator:429`). -/
def retardedGammaRRR (N N_r C C_r : ℝ) : ℝ :=
  ∑ a : Fin 2, retardedMetric2DInv N C 1 a * retardedMetricDr N N_r C C_r a 1

/-- Warped radial Ricci curvature `Ric_rr = R_base * h_{rr} / 2 + 2 * Γ^r_{rr} / r`
(`verify_stock_operator:432`), computed from the retarded metric rather than defined as `2 N_r / (r N)`. -/
def warpedRicRR (r R_base N N_r C C_r : ℝ) : ℝ :=
  R_base * retardedMetric2D N C 1 1 / 2 + 2 * retardedGammaRRR N N_r C C_r / r

/-- Theorem 4 (`thm:history` item 8, `s04.tex:215-226`, `app_c.tex:87-96`, lifting selected clauses of
`verify_stock_operator`, `verify_rank_7_blend`, `verify_exact_margins`):
1. **Metric derivation of `Ric_rr = 2 N_r / (r N)` & dilation scaling:**
   - Optical pullback matrix identity `(opticalJac2D N C)ᵀ * retardedMetric2D N C * opticalJac2D N C = (N² C) • diag(-1, 1)`
     (holds algebraically for all `C`, and is a nondegenerate coordinate change on the stock collar `C ≠ 0`);
   - Exact inverse `retardedMetric2D N C * retardedMetric2DInv N C = 1` (`N > 0`);
   - Exact spherical area mass `r * (1 - retardedMetric2DInv N (1 - 2 * m / r) 1 1) / 2 = m` (`r > 0`);
   - Exact Christoffel and warped Ricci identities `retardedGammaRRR N N_r C C_r = N_r / N` and
     `warpedRicRR r R_base N N_r C C_r = 2 * N_r / (r * N)` (independent of `R_base, C, C_r`);
   - Physical areal-radius dilation `r_phys = M * r` scales `Ric_rr` by `1 / M²` (`M > 0`);
2. **Large-radius domination wired directly to collar positivity (WITHOUT assuming `0 < N_r`):**
   Given `r > (C_rem / a_s) ^ (1 / (β - k))` (`a_s, C_rem > 0, k < β`) and the supplied collar slope
   floor `a_s * r ^ (-2 - k) - C_rem * r ^ (-2 - β) ≤ N_r / N`: derives
   `0 < a_s * r ^ (-2 - k) - C_rem * r ^ (-2 - β)`, `0 < N_r / N`,
   `0 < warpedRicRR r R_base N N_r C C_r`, and `0 < warpedRicRR r R_base N N_r C C_r / M ^ 2`;
3. **Exact early mass-loss integral & limit:** For any `ε > 0` and `u < 0`,
   `∀ u_1 ≤ u, ∫ t in u_1..u, ε / t ^ 2 = ε / (-u) - ε / (-u_1)` and tends to `ε / (-u)` as `u_1 → -∞`;
4. **Left-end release-rate ordering (`verify_rank_7_blend:943-948`) & exact `F`/`D` clearance
   (`verify_exact_margins:135-136`):**
   `0 < ε / (2 * U + δ_u) ^ 2 ≤ ε / (4 * U ^ 2) < ε / U ^ 2 < ε / (U / 4) ^ 2` (`U > 0, δ_u ≥ 0`),
   `785 / 100 + 997 / 1000 * (11 - 505 / 100) = 1378215 / 100000`, and
   `(1304 / 100 : ℝ) < 1378215 / 100000`. -/
theorem matched_stock_collar_positive_ricci_and_early_schedule
    (r M R_base N N_r C C_r m : ℝ) (hr : 0 < r) (hM : 0 < M) (hN : 0 < N)
    (a_s C_rem k β : ℝ) (has : 0 < a_s) (hC : 0 < C_rem) (hkβ : k < β)
    (hr_large : (C_rem / a_s) ^ (1 / (β - k)) < r)
    (hslope : a_s * r ^ (-2 - k) - C_rem * r ^ (-2 - β) ≤ N_r / N)
    (ε u U δ_u : ℝ) (hε : 0 < ε) (hu : u < 0) (hU : 0 < U) (hδu : 0 ≤ δ_u) :
    ((opticalJac2D N C)ᵀ * retardedMetric2D N C * opticalJac2D N C =
        (N ^ 2 * C) • Matrix.diagonal ![-1, 1] ∧
      retardedMetric2D N C * retardedMetric2DInv N C = 1 ∧
      r * (1 - retardedMetric2DInv N (1 - 2 * m / r) 1 1) / 2 = m ∧
      retardedGammaRRR N N_r C C_r = N_r / N ∧
      warpedRicRR r R_base N N_r C C_r = 2 * N_r / (r * N) ∧
      2 * (N_r / M) / ((M * r) * N) = warpedRicRR r R_base N N_r C C_r / M ^ 2) ∧
    (0 < a_s * r ^ (-2 - k) - C_rem * r ^ (-2 - β) ∧
      0 < N_r / N ∧
      0 < warpedRicRR r R_base N N_r C C_r ∧
      0 < warpedRicRR r R_base N N_r C C_r / M ^ 2) ∧
    ((∀ u_1 ≤ u, (∫ t in u_1..u, ε / t ^ 2) = ε / (-u) - ε / (-u_1)) ∧
      Filter.Tendsto (fun u_1 : ℝ => ∫ t in u_1..u, ε / t ^ 2)
        Filter.atBot (nhds (ε / (-u)))) ∧
    (0 < ε / (2 * U + δ_u) ^ 2 ∧
      ε / (2 * U + δ_u) ^ 2 ≤ ε / (4 * U ^ 2) ∧
      ε / (4 * U ^ 2) < ε / U ^ 2 ∧
      ε / U ^ 2 < ε / (U / 4) ^ 2 ∧
      (785 / 100 : ℝ) + 997 / 1000 * (11 - 505 / 100) = 1378215 / 100000 ∧
      (1304 / 100 : ℝ) < 1378215 / 100000) := by
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hOpt : (opticalJac2D N C)ᵀ * retardedMetric2D N C * opticalJac2D N C =
      (N ^ 2 * C) • Matrix.diagonal ![-1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [opticalJac2D, retardedMetric2D, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  have hInv : retardedMetric2D N C * retardedMetric2DInv N C = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [retardedMetric2D, retardedMetric2DInv, Matrix.mul_apply, Fin.sum_univ_two];
       try field_simp [hN_ne]; try ring)
  have hAreaMass : r * (1 - retardedMetric2DInv N (1 - 2 * m / r) 1 1) / 2 = m := by
    simp only [retardedMetric2DInv, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hr_ne]; ring
  have hGam : retardedGammaRRR N N_r C C_r = N_r / N := by
    unfold retardedGammaRRR
    simp only [Fin.sum_univ_two, retardedMetric2DInv, retardedMetricDr,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hN_ne]; ring
  have hRicEq : warpedRicRR r R_base N N_r C C_r = 2 * N_r / (r * N) := by
    unfold warpedRicRR
    rw [hGam]
    simp only [retardedMetric2D, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hr_ne, hN_ne]; ring
  have hDil : 2 * (N_r / M) / ((M * r) * N) = warpedRicRR r R_base N N_r C C_r / M ^ 2 := by
    rw [hRicEq]
    field_simp [hr_ne, hN_ne, hM_ne]
  have hDom : 0 < a_s * r ^ (-2 - k) - C_rem * r ^ (-2 - β) := by
    have hdiff_pos : 0 < β - k := sub_pos.mpr hkβ
    have hratio_pos : 0 < C_rem / a_s := div_pos hC has
    have hpow_gt : C_rem / a_s < r ^ (β - k) := by
      have h1 := Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hratio_pos _)) hr_large hdiff_pos
      rw [← Real.rpow_mul (le_of_lt hratio_pos), one_div_mul_cancel (ne_of_gt hdiff_pos),
        Real.rpow_one] at h1
      exact h1
    have hC_lt : C_rem < a_s * r ^ (β - k) := by
      have h := (div_lt_iff₀ has).mp hpow_gt
      linarith
    have hmul := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hr (-2 - β))
    have hexp : r ^ (β - k) * r ^ (-2 - β) = r ^ (-2 - k) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    rw [mul_assoc, hexp] at hmul
    linarith
  have hNr_div_pos : 0 < N_r / N := lt_of_lt_of_le hDom hslope
  have hRic_pos : 0 < warpedRicRR r R_base N N_r C C_r := by
    rw [hRicEq]
    have : 2 * N_r / (r * N) = (2 / r) * (N_r / N) := by ring
    rw [this]
    exact mul_pos (div_pos (by norm_num) hr) hNr_div_pos
  have hRic_dil_pos : 0 < warpedRicRR r R_base N N_r C C_r / M ^ 2 :=
    div_pos hRic_pos (sq_pos_of_pos hM)
  have hInt : ∀ u_1 ≤ u, (∫ t in u_1..u, ε / t ^ 2) = ε / (-u) - ε / (-u_1) := by
    intro u_1 hu1
    have hderiv : ∀ t ∈ Set.uIcc u_1 u, HasDerivAt (fun x => -ε / x) (ε / t ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hu1] at ht
      have ht_ne : t ≠ 0 := ne_of_lt (lt_of_le_of_lt ht.2 hu)
      have h1 := (hasDerivAt_const t (-ε)).div (hasDerivAt_id t) ht_ne
      convert h1 using 1; dsimp only [id]; field_simp [ht_ne]; ring
    have hcont : ContinuousOn (fun t : ℝ => ε / t ^ 2) (Set.uIcc u_1 u) := by
      refine continuousOn_const.div (continuousOn_pow 2) fun t ht => ?_
      rw [Set.uIcc_of_le hu1] at ht
      exact pow_ne_zero 2 (ne_of_lt (lt_of_le_of_lt ht.2 hu))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hftc]; ring
  have hLim : Filter.Tendsto (fun u_1 : ℝ => ∫ t in u_1..u, ε / t ^ 2)
      Filter.atBot (nhds (ε / (-u))) := by
    have hinv : Filter.Tendsto (fun u_1 : ℝ => ε / (-u_1)) Filter.atBot (nhds 0) := by
      have hneg : Filter.Tendsto (fun u_1 : ℝ => -u_1) Filter.atBot Filter.atTop :=
        Filter.tendsto_neg_atBot_atTop
      have h1 : Filter.Tendsto (fun y : ℝ => ε / y) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul ε)
      exact h1.comp hneg
    have hsub : Filter.Tendsto (fun u_1 : ℝ => ε / (-u) - ε / (-u_1))
        Filter.atBot (nhds (ε / (-u))) := by
      simpa [sub_zero] using hinv.const_sub (ε / (-u))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_le_atBot u] with u_1 hu1
    exact (hInt u_1 hu1).symm
  have hord1 : ε / (2 * U + δ_u) ^ 2 ≤ ε / (4 * U ^ 2) := by
    have hden1 : 0 < 4 * U ^ 2 := by positivity
    have hden2 : 4 * U ^ 2 ≤ (2 * U + δ_u) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (le_of_lt hε) hden1 hden2
  have hord2 : ε / (4 * U ^ 2) < ε / U ^ 2 := by
    exact div_lt_div_of_pos_left hε (sq_pos_of_pos hU) (by nlinarith)
  have hord3 : ε / U ^ 2 < ε / (U / 4) ^ 2 := by
    exact div_lt_div_of_pos_left hε (by positivity) (by nlinarith)
  exact ⟨⟨hOpt, hInv, hAreaMass, hGam, hRicEq, hDil⟩,
    ⟨hDom, hNr_div_pos, hRic_pos, hRic_dil_pos⟩,
    ⟨hInt, hLim⟩,
    ⟨by positivity, hord1, hord2, hord3, by norm_num, by norm_num⟩⟩

/-! ### Section 5: Penrose Hypothesis-Negation Disjunction & Independence Controls -/

/-- Theorem 5 (`s04.tex:300-316` — Penrose propositional contraposition & independence controls):
1. Valid propositional contraposition conditional on trapping, completeness, and the Penrose
   implication `(NoncompactCauchy ∧ ClosedFutureTrapped ∧ NullConvergence) → ¬FutureNullComplete`
   (items 2 and 4 of `thm:history` supply inputs to this consequence), yielding
   `¬NoncompactCauchy ∨ ¬NullConvergence`;
2. Neither individual disjunct is forced alone (explicit truth-table controls where only
   `NoncompactCauchy` fails, where only `NullConvergence` fails, and where both fail). -/
theorem matched_penrose_hypothesis_negation_disjunction
    (NoncompactCauchy ClosedFutureTrapped NullConvergence FutureNullComplete : Prop)
    (hPenrose : (NoncompactCauchy ∧ ClosedFutureTrapped ∧ NullConvergence) → ¬FutureNullComplete)
    (hTrapped : ClosedFutureTrapped)
    (hComplete : FutureNullComplete) :
    (¬NoncompactCauchy ∨ ¬NullConvergence) ∧
    (∃ (NC CT NV FC : Prop),
      ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ ¬NC ∧ NV) ∧
    (∃ (NC CT NV FC : Prop),
      ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ NC ∧ ¬NV) ∧
    (∃ (NC CT NV FC : Prop),
      ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ ¬NC ∧ ¬NV) := by
  have hDisj : ¬NoncompactCauchy ∨ ¬NullConvergence := by
    by_cases hNC : NoncompactCauchy
    · right; intro hNV; exact hPenrose ⟨hNC, hTrapped, hNV⟩ hComplete
    · exact Or.inl hNC
  refine ⟨hDisj,
    ⟨False, True, True, True, fun h => False.elim h.1, trivial, trivial, not_false, trivial⟩,
    ⟨True, True, False, True, fun h => False.elim h.2.2, trivial, trivial, trivial, not_false⟩,
    ⟨False, True, False, True, fun h => False.elim h.1, trivial, trivial, not_false, not_false⟩⟩

/-! ### Section 6: Master Assembly Theorem (`prop:source` & `thm:history`) -/

/-- Theorem 6 (Master bundle for `prop:source` & `thm:history` algebraic/variational/collar/Penrose
component assembly): bundles Theorems 1–5 1-to-1; sharing the parameter `κ` between Theorem 2 and
Theorem 3 does not link Theorem 3's abstract functionals to the scalar front or to Theorem 2's
AL.3 stress. -/
theorem matched_history_assembly_master_return
    (Q S ρ φ R box_φ box_Q grad_cross grad_Q2 dQ dS : ℝ)
    (hQ : Q ≠ 0) (hS : S ≠ 0)
    (a_tr c_ε : ℝ) (ha : 0 < a_tr) (hc : 0 < c_ε)
    (T A δ G T_known : Matrix (Fin 4) (Fin 4) ℝ)
    (hTsym : Tᵀ = T) (hδsym : δᵀ = δ)
    (k_vec : Fin 4 → ℝ) (P κ : ℝ) (hκ : κ ≠ 0)
    (γ X Z m0 m1 : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hX : 0 < X) (hZ : 0 < Z)
    (a c b : ℝ) (hac : a ≤ c) (hcb : c ≤ b)
    (f f'_L f'_R ψ ψ' : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_L : ∀ x ∈ Set.Ioo a c, HasDerivAt f (f'_L x) x)
    (hf_R : ∀ x ∈ Set.Ioo c b, HasDerivAt f (f'_R x) x)
    (hf'_L_cont : ContinuousOn f'_L (Set.Icc a c))
    (hf'_R_cont : ContinuousOn f'_R (Set.Icc c b))
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc a b))
    (hψa : ψ a = 0) (hψb : ψ b = 0)
    {V : Type*} (B_G B_known B_cof : V → ℝ)
    (hWeakEin : ∀ v : V, B_G v = κ * (B_known v + B_cof v))
    (hWeakBianchi : ∀ v : V, B_G v = 0)
    (r M R_base N N_r C_c C_r m : ℝ) (hr : 0 < r) (hM : 0 < M) (hN : 0 < N)
    (a_s C_rem k_exp β_exp : ℝ) (has : 0 < a_s) (hC : 0 < C_rem) (hkβ : k_exp < β_exp)
    (hr_large : (C_rem / a_s) ^ (1 / (β_exp - k_exp)) < r)
    (hslope : a_s * r ^ (-2 - k_exp) - C_rem * r ^ (-2 - β_exp) ≤ N_r / N)
    (ε u U δ_u : ℝ) (hε : 0 < ε) (hu : u < 0) (hU : 0 < U) (hδu : 0 ≤ δ_u)
    (NoncompactCauchy ClosedFutureTrapped NullConvergence FutureNullComplete : Prop)
    (hPenrose : (NoncompactCauchy ∧ ClosedFutureTrapped ∧ NullConvergence) → ¬FutureNullComplete)
    (hTrapped : ClosedFutureTrapped) (hComplete : FutureNullComplete) :
    -- 1. Conformal wave covariance, symplectic pairing & cocycle, identity endpoint, tied mass
    ((let box_prod := Q * box_φ + φ * box_Q + 2 * grad_cross;
      let grad_prod := Q * grad_cross + φ * grad_Q2;
      let box_new := Q ^ 2 * box_prod - 2 * Q * grad_prod;
      let R_new := Q ^ 2 * R + 6 * Q * box_Q - 12 * grad_Q2;
      box_new - R_new * Q * φ / 6 = Q ^ 3 * (box_φ - R * φ / 6)) ∧
      ((canonicalSymplecticMat Q dQ ρ)ᵀ * symplecticJ2 * canonicalSymplecticMat Q dQ ρ =
        symplecticJ2) ∧
      (canonicalSymplecticMat S dS (ρ / Q ^ 2) * canonicalSymplecticMat Q dQ ρ =
        canonicalSymplecticMat (Q * S) (S * dQ + Q * dS) ρ) ∧
      (canonicalSymplecticMat 1 0 ρ = 1) ∧
      (let M_tied := Real.sqrt (8 * Real.pi / c_ε) * a_tr ^ (-4 / 3 : ℝ);
        8 * Real.pi / M_tied ^ 2 = c_ε * a_tr ^ (8 / 3 : ℝ))) ∧
    -- 2. 4D Ward divergence & AL.1–AL.3 null-frame material coframe return
    (((∀ ν : Fin 4,
        -(∑ i : Fin 4, ∑ a : Fin 4,
          minkowskiEta i i * (conformalConn k_vec a i i * T a ν + conformalConn k_vec a i ν * T i a)) =
        -2 * (T *ᵥ (minkowskiEta *ᵥ k_vec)) ν + Matrix.trace (minkowskiEta * T) * k_vec ν) ∧
      Matrix.trace (minkowskiEta * traceReverse4D T) = -Matrix.trace (minkowskiEta * T) ∧
      traceReverse4D (traceReverse4D T) = T) ∧
    (nullDetRate δ = -(Matrix.trace (nullMetric4D * δ)) ∧
      (-(nullDetRate δ / 2) * al3Lagrangian A P - Matrix.trace (δ * al3Kinetic A P) / 2 +
        Matrix.trace (δ * al3Stress A P) / 2 = 0) ∧
      traceReverseNull (al3Stress A P) = A ∧
      G = κ • (T_known + al3Stress (traceReverseNull (κ⁻¹ • G - T_known)) P)) ∧
    (alRadialBlock γ *ᵥ ![1, 1] = (1 - γ / 2) • ![1, 1] ∧
      alRadialBlock γ *ᵥ ![1, -1] = (1 + γ / 2) • ![1, -1] ∧
      alRadialBlock γ * alRadialBlockInv γ = 1 ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, 1] =
        ((1 - γ) / (1 - γ / 2)) • ![1, 1] ∧
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - alRadialBlockInv γ) *ᵥ ![1, -1] =
        ((1 + γ) / (1 + γ / 2)) • ![1, -1] ∧
      0 ≤ (1 - γ) / (1 - γ / 2) ∧ 0 ≤ (1 + γ) / (1 + γ / 2) ∧
      2 * ((m0 / Real.sqrt X) ^ 2 + (m1 / Real.sqrt Z) ^ 2) = 2 * (m0 ^ 2 / X + m1 ^ 2 / Z))) ∧
    -- 3. Replay-front weak IBP (with kink) & variational force cancellation
    ((∫ x in a..c, f'_L x * ψ x) + (∫ x in c..b, f'_R x * ψ x) = -(∫ x in a..b, f x * ψ' x) ∧
      ∀ v : V, B_cof v = -B_known v) ∧
    -- 4. Retarded-metric Ric_rr derivation, large-radius collar positivity, early schedule & clearance
    (((opticalJac2D N C_c)ᵀ * retardedMetric2D N C_c * opticalJac2D N C_c =
        (N ^ 2 * C_c) • Matrix.diagonal ![-1, 1] ∧
      retardedMetric2D N C_c * retardedMetric2DInv N C_c = 1 ∧
      r * (1 - retardedMetric2DInv N (1 - 2 * m / r) 1 1) / 2 = m ∧
      retardedGammaRRR N N_r C_c C_r = N_r / N ∧
      warpedRicRR r R_base N N_r C_c C_r = 2 * N_r / (r * N) ∧
      2 * (N_r / M) / ((M * r) * N) = warpedRicRR r R_base N N_r C_c C_r / M ^ 2) ∧
    (0 < a_s * r ^ (-2 - k_exp) - C_rem * r ^ (-2 - β_exp) ∧
      0 < N_r / N ∧
      0 < warpedRicRR r R_base N N_r C_c C_r ∧
      0 < warpedRicRR r R_base N N_r C_c C_r / M ^ 2) ∧
    ((∀ u_1 ≤ u, (∫ t in u_1..u, ε / t ^ 2) = ε / (-u) - ε / (-u_1)) ∧
      Filter.Tendsto (fun u_1 : ℝ => ∫ t in u_1..u, ε / t ^ 2)
        Filter.atBot (nhds (ε / (-u)))) ∧
    (0 < ε / (2 * U + δ_u) ^ 2 ∧
      ε / (2 * U + δ_u) ^ 2 ≤ ε / (4 * U ^ 2) ∧
      ε / (4 * U ^ 2) < ε / U ^ 2 ∧
      ε / U ^ 2 < ε / (U / 4) ^ 2 ∧
      (785 / 100 : ℝ) + 997 / 1000 * (11 - 505 / 100) = 1378215 / 100000 ∧
      (1304 / 100 : ℝ) < 1378215 / 100000)) ∧
    -- 5. Penrose hypothesis-negation disjunction & 3 independence truth-table controls
    ((¬NoncompactCauchy ∨ ¬NullConvergence) ∧
      (∃ (NC CT NV FC : Prop), ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ ¬NC ∧ NV) ∧
      (∃ (NC CT NV FC : Prop), ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ NC ∧ ¬NV) ∧
      (∃ (NC CT NV FC : Prop), ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ ¬NC ∧ ¬NV)) := by
  exact ⟨matched_conformal_wave_and_symplectic_cocycle
      Q S ρ φ R box_φ box_Q grad_cross grad_Q2 dQ dS hQ hS a_tr c_ε ha hc,
    matched_ward_connection_divergence_and_trace_reversal
      T A δ G T_known hTsym hδsym k_vec P κ hκ γ X Z m0 m1 hγ0 hγ1 hX hZ,
    matched_weak_replay_front_ibp_and_force_cancellation
      a c b hac hcb f f'_L f'_R ψ ψ' hf_cont hf_L hf_R hf'_L_cont hf'_R_cont
      hψ hψ'_cont hψa hψb B_G B_known B_cof κ hκ hWeakEin hWeakBianchi,
    matched_stock_collar_positive_ricci_and_early_schedule
      r M R_base N N_r C_c C_r m hr hM hN a_s C_rem k_exp β_exp has hC hkβ hr_large hslope
      ε u U δ_u hε hu hU hδu,
    matched_penrose_hypothesis_negation_disjunction
      NoncompactCauchy ClosedFutureTrapped NullConvergence FutureNullComplete
      hPenrose hTrapped hComplete⟩

#print axioms matched_conformal_wave_and_symplectic_cocycle
#print axioms matched_ward_connection_divergence_and_trace_reversal
#print axioms matched_weak_replay_front_ibp_and_force_cancellation
#print axioms matched_stock_collar_positive_ricci_and_early_schedule
#print axioms matched_penrose_hypothesis_negation_disjunction
#print axioms matched_history_assembly_master_return

end SixBirdsBH.Singularity.MatchedHistory
