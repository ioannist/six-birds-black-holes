import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SixBirdsBH.Access.TerminalDecoderOperator
import SixBirdsBH.Access.ThermalHeatAlignedBranch

/-!
# Preservation of the Cut-Indexed Reader, Five Operational Witnesses, Compensated-Idle Control,
Guarded Pullback, Detached Private-Copy Commutation, and Sharp `d`-Dimensional Floors
(`prop:terminal-field` (i)–(iii))

This module complements `TerminalDecoderFloor.lean` and `TerminalDecoderOperator.lean` by
mechanizing the remaining algebraic, quantum-information, and C*-algebraic theorems of
`prop:terminal-field` (`paper/manuscript/appendices/app_o.tex:1835-1865`,
`paper/manuscript/appendices/app_e.tex:262-323`):

1. **Part (i) — Gentle spectator vacuum projection (`≤ √(k δ) + k δ / 2`) & full-catalogue CQ
   ledger** (`terminal_gentle_spectator_projection_cq_bound`,
   `terminal_full_catalogue_cq_ledger_and_spectator_cap`):
   On any finite CQ block direct sum `ρ : C → Matrix (B × Spec) (B × Spec) ℂ` (`ρ c` PSD,
   `∑ c, Tr(ρ c) = 1`) with spectator vacuum probability defect `1 - ∑ c, Tr((I_B ⊗ |s0⟩⟨s0|) ρ c) ≤ η`,
   proves the exact Winter-type gentle projection inequality
   `(1/2) * ∑ c, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ |s0⟩⟨s0|) ≤ √η + η / 2`
   and composes it with supplied exact block equality of the compared CQ states and the baseline
   ledger `e_B + e_FD + e_stages`, proving `a_{k,δ} < 1/1024` from the concrete spectator
   occupation bound `k δ ≤ (1/1025)²`.

2. **Part (i) — CQ effect duality, `1/2` GHZ separable ceiling, and all five operational witnesses**
   (`terminal_cq_effect_expectation_bound`, `terminal_ghz_separable_ceiling`,
   `terminal_five_operational_witnesses_return`):
   Proves the exact trace-distance duality bound on CQ block direct sums, establishes that the
   3-qubit GHZ state on `F | Bf` (`ℂ² ⊗ ℂ⁴`) has ideal overlap `1` while every separable product
   state and finite separable mixture has overlap `≤ 1/2`, proves finite density-matrix purity
   stability `|Tr(ρ²) - Tr(σ²)| ≤ ‖ρ - σ‖_1`, and transfers all five operational witnesses
   of `sections/s04.tex:477-484` from actual density/CQ states and the `e_tot` ledger given the
   explicit ideal-protocol margins (`hPage_early`, `hPage_late`, `hXB_gap`, `hGHZ_ideal`,
   `hBell_bare`, `hBell_ins`) and per-witness CQ trace-distance inputs:
   (1) scalar clock-0 spectator entropy `k ((1+δ)log(1+δ) - δ log δ) ≥ 0` tending to `0` as `δ → 0⁺`
       for fixed `k`,
   (2) bare Page purities `> 2/3` and `< 15/32`,
   (3) `j = 2` `X_B` Rényi-2 entropy jump `> 3/4` bit (given `hXB_gap`),
   (4) `j = 3` `CX_{BF}` GHZ witness `≥ 1 - e_tot > 1/2` beating every separable mixture, and
   (5) `j = 6` bare-vs-inserted `X_D` terminal Bell separation (`≥ 1 - e_tot` vs `≤ 1/2 + e_tot`).

3. **Compensated-idle control (`≥ 1 - 2 e_tot`)**
   (`terminal_compensated_idle_joint_bell_control`):
   Proves the commuting-projection operator union bound `1 - P_F * P_D ≤ (1 - P_F) + (1 - P_D)`,
   yielding joint two-reference Bell overlap `≥ 1 - 2 e_tot` when the noncommuting clock-6
   measurement `ℳ_X` is replaced by its compensated idle.

4. **Parts (ii)–(iii) — Guarded pullback invariance, detached 4-outcome private-copy commutation,
   operator union bound (`1/64 → 2/64`) into the exact surd floors, and exact `d`-dimensional
   sharpness** (`terminal_guarded_pullback_invariance`,
   `terminal_detached_private_copy_commutation`,
   `terminal_union_bound_and_joint_decoder_floors`,
   `terminal_private_copy_bound_sharp`,
   `terminal_field_master_return`).

Explicit scope boundary: the continuum QFT Hadamard representation, infinite-dimensional Fock
spectator construction `(g_{q,k}, g_{p,k})`, and geometric causal-hull verification `(A1)-(A4)` on
the three spacetime families remain external written-analysis inputs.
-/

noncomputable section
open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator
open Finset SixBirdsQGGR SixBirdsBH.Access SixBirdsBH.Access.ThermalHeatAlignedBranch
open SixBirdsBH.Replica.Gravitational SixBirdsBH.Replica.Scrambling

namespace SixBirdsBH.Access.TerminalField

/-! ### Section 1: Gentle Spectator Vacuum Projection (`≤ √(k δ) + k δ / 2`) & Full-Catalogue CQ Ledger -/

/-- Partial trace over the spectator factor `Spec` of a block on `B × Spec`. -/
def partialTraceSpec {B Spec : Type*} [Fintype Spec]
    (M : Matrix (B × Spec) (B × Spec) ℂ) : Matrix B B ℂ :=
  Matrix.of fun b1 b2 => ∑ s : Spec, M (b1, s) (b2, s)

/-- Rank-one spectator vacuum projector `|s0⟩⟨s0|` on `Spec`. -/
def vacProj {Spec : Type*} [DecidableEq Spec] (s0 : Spec) : Matrix Spec Spec ℂ :=
  Matrix.of fun s1 s2 => if s1 = s0 ∧ s2 = s0 then 1 else 0

/-- Frobenius-sum Cauchy–Schwarz helper: `Re Tr(A * Bᴴ) ≤ √(∑ |A|²) * √(∑ |B|²)`. -/
private theorem re_trace_mul_conjTranspose_le_frob {I : Type*} [Fintype I]
    (A B : Matrix I I ℂ) :
    (Matrix.trace (A * Bᴴ)).re ≤
      Real.sqrt (∑ j : I, ∑ i : I, ‖A i j‖ ^ 2) *
      Real.sqrt (∑ j : I, ∑ i : I, ‖B i j‖ ^ 2) := by
  have htr : (Matrix.trace (A * Bᴴ)).re = ∑ j : I, ∑ i : I, (A i j * star (B i j)).re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
  have hre : (Matrix.trace (A * Bᴴ)).re ≤ ∑ j : I, ∑ i : I, ‖A i j‖ * ‖B i j‖ := by
    rw [htr]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    calc (A i j * star (B i j)).re
        ≤ ‖A i j * star (B i j)‖ := Complex.re_le_norm _
      _ = ‖A i j‖ * ‖B i j‖ := by rw [norm_mul, norm_star]
  have hcs : (∑ j : I, ∑ i : I, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
      (∑ j : I, ∑ i : I, ‖A i j‖ ^ 2) * (∑ j : I, ∑ i : I, ‖B i j‖ ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
      (fun q => ‖A q.2 q.1‖) (fun q => ‖B q.2 q.1‖)
    simpa only [Fintype.sum_prod_type] using h1
  have hsum_nn : 0 ≤ ∑ j : I, ∑ i : I, ‖A i j‖ * ‖B i j‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hA_nn : 0 ≤ ∑ j : I, ∑ i : I, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ j : I, ∑ i : I, ‖B i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt : ∑ j : I, ∑ i : I, ‖A i j‖ * ‖B i j‖ ≤
      Real.sqrt (∑ j : I, ∑ i : I, ‖A i j‖ ^ 2) * Real.sqrt (∑ j : I, ∑ i : I, ‖B i j‖ ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le hcs
  exact hre.trans hsqrt

/-- Operator-norm contraction on Frobenius column sums: `‖T‖ ≤ 1 ⇒ ∑ ‖(T * M) i j‖² ≤ ∑ ‖M i j‖²`. -/
private theorem frob_sq_mul_left_le {I : Type*} [Fintype I] [DecidableEq I]
    (T M : Matrix I I ℂ) (hT : ‖T‖ ≤ 1) :
    (∑ j : I, ∑ i : I, ‖(T * M) i j‖ ^ 2) ≤ ∑ j : I, ∑ i : I, ‖M i j‖ ^ 2 := by
  refine Finset.sum_le_sum fun j _ => ?_
  let v : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => M i j)
  have hmv : ‖WithLp.toLp 2 (T *ᵥ v.ofLp)‖ ≤ ‖v‖ :=
    (Matrix.l2_opNorm_mulVec T v).trans (mul_le_of_le_one_left (norm_nonneg v) hT)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa [v, Matrix.mulVec, Matrix.mul_apply, dotProduct] using hsq

/-- Frobenius squared norm equals `Re Tr(M * Mᴴ)`. -/
private theorem frob_sq_eq_trace_mul_conjTranspose {I : Type*} [Fintype I]
    (M : Matrix I I ℂ) :
    (∑ j : I, ∑ i : I, ‖M i j‖ ^ 2) = (Matrix.trace (M * Mᴴ)).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Single-block gentle projection trace-norm inequality:
for any PSD matrix `ρ` and Hermitian projector `P` (`Pᴴ = P`, `P * P = P`),
`traceNorm (ρ - P * ρ * P) ≤ 2 * √(Tr(ρ).re * Tr((1 - P) * ρ * (1 - P)).re)`. -/
private theorem single_block_gentle_proj_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (ρ P : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hPh : Pᴴ = P) (hPp : P * P = P) :
    traceNorm (ρ - P * ρ * P) ≤
      2 * Real.sqrt (ρ.trace.re * ((1 - P) * ρ * (1 - P)).trace.re) := by
  obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (ρ - P * ρ * P)
  rw [← hT_att]
  set Q : Matrix I I ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hQp : Q * Q = Q := by
    dsimp [Q]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hPp]
    abel
  set S : Matrix I I ℂ := CFC.sqrt ρ
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hSS : S * Sᴴ = ρ := by
    rw [hSh]; exact CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  have hdecomp : ρ - P * ρ * P = (Q * S) * Sᴴ + (P * S) * (Q * S)ᴴ := by
    have h1 : Q * S * Sᴴ = ρ - P * ρ := by
      dsimp [Q]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc, hSS]
    have h2 : (P * S) * (Q * S)ᴴ = P * ρ - P * ρ * P := by
      rw [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc S, hSS]
      dsimp [Q]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_assoc]
    rw [h1, h2]; abel
  rw [hdecomp, Matrix.mul_add, Matrix.trace_add, Complex.add_re, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hterm1 := re_trace_mul_conjTranspose_le_frob (T * (Q * S)) S
  have hterm2 := re_trace_mul_conjTranspose_le_frob (T * (P * S)) (Q * S)
  have hTQS : (∑ j : I, ∑ i : I, ‖(T * (Q * S)) i j‖ ^ 2) ≤ (Q * ρ * Q).trace.re := by
    calc (∑ j : I, ∑ i : I, ‖(T * (Q * S)) i j‖ ^ 2)
        ≤ ∑ j : I, ∑ i : I, ‖(Q * S) i j‖ ^ 2 := frob_sq_mul_left_le T (Q * S) hT
      _ = (Matrix.trace ((Q * S) * (Q * S)ᴴ)).re := frob_sq_eq_trace_mul_conjTranspose (Q * S)
      _ = (Q * ρ * Q).trace.re := by
          rw [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc S, hSS, Matrix.mul_assoc]
  have hQS_eq : (∑ j : I, ∑ i : I, ‖(Q * S) i j‖ ^ 2) = (Q * ρ * Q).trace.re := by
    rw [frob_sq_eq_trace_mul_conjTranspose, Matrix.conjTranspose_mul, hQh,
      Matrix.mul_assoc, ← Matrix.mul_assoc S, hSS, Matrix.mul_assoc]
  have hS_eq : (∑ j : I, ∑ i : I, ‖S i j‖ ^ 2) = ρ.trace.re := by
    rw [frob_sq_eq_trace_mul_conjTranspose, hSS]
  have hTPS : (∑ j : I, ∑ i : I, ‖(T * (P * S)) i j‖ ^ 2) ≤ ρ.trace.re := by
    have hPnorm : ‖P‖ ≤ 1 := by
      -- Since P = Pᴴ and P * P = P, ‖P v‖² ≤ ‖v‖² via Pythagoras v = Pv + Qv
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      change ‖Matrix.toLpLin 2 2 P v‖ ≤ ‖v‖
      rw [Matrix.toLpLin_apply]
      have hsq : ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have hdot : (dotProduct (star (P *ᵥ v.ofLp)) (P *ᵥ v.ofLp)).re +
            (dotProduct (star (Q *ᵥ v.ofLp)) (Q *ᵥ v.ofLp)).re =
            (dotProduct (star v.ofLp) v.ofLp).re := by
          have hPdot : dotProduct (star (P *ᵥ v.ofLp)) (P *ᵥ v.ofLp) =
              dotProduct (star v.ofLp) (P *ᵥ v.ofLp) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hPh, hPp,
              ← Matrix.dotProduct_mulVec]
          have hQdot : dotProduct (star (Q *ᵥ v.ofLp)) (Q *ᵥ v.ofLp) =
              dotProduct (star v.ofLp) (Q *ᵥ v.ofLp) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hQh, hQp,
              ← Matrix.dotProduct_mulVec]
          rw [hPdot, hQdot, ← Complex.add_re, ← dotProduct_add, ← Matrix.add_mulVec]
          have hPQ : P + Q = 1 := by dsimp [Q]; abel
          rw [hPQ, Matrix.one_mulVec]
        have hnorm_dot : ∀ w : I → ℂ, ‖WithLp.toLp 2 w‖ ^ 2 = (dotProduct (star w) w).re := fun w => by
          rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        have hQnn : 0 ≤ (dotProduct (star (Q *ᵥ v.ofLp)) (Q *ᵥ v.ofLp)).re := by
          rw [← hnorm_dot]; exact sq_nonneg _
        have hv_eq : ‖v‖ ^ 2 = (dotProduct (star v.ofLp) v.ofLp).re := by
          have := hnorm_dot v.ofLp
          simpa using this
        rw [hnorm_dot, hv_eq]; linarith
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    calc (∑ j : I, ∑ i : I, ‖(T * (P * S)) i j‖ ^ 2)
        ≤ ∑ j : I, ∑ i : I, ‖(P * S) i j‖ ^ 2 := frob_sq_mul_left_le T (P * S) hT
      _ ≤ ∑ j : I, ∑ i : I, ‖S i j‖ ^ 2 := frob_sq_mul_left_le P S hPnorm
      _ = ρ.trace.re := hS_eq
  have h1_le : (Matrix.trace (T * (Q * S) * Sᴴ)).re ≤
      Real.sqrt ((Q * ρ * Q).trace.re) * Real.sqrt (ρ.trace.re) := by
    rw [hS_eq] at hterm1
    exact hterm1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hTQS) (Real.sqrt_nonneg _))
  have h2_le : (Matrix.trace (T * (P * S) * (Q * S)ᴴ)).re ≤
      Real.sqrt (ρ.trace.re) * Real.sqrt ((Q * ρ * Q).trace.re) := by
    rw [hQS_eq] at hterm2
    exact hterm2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hTPS) (Real.sqrt_nonneg _))
  have htr_nn : 0 ≤ ρ.trace.re := (RCLike.nonneg_iff.mp hρ.trace_nonneg).1
  rw [Real.sqrt_mul htr_nn]
  simp only [Matrix.mul_assoc] at h1_le h2_le ⊢
  linarith

/-- Trace norm of a PSD matrix equals its real trace (local copy for direct use). -/
private theorem psd_traceNorm_le_trace {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.PosSemidef) :
    traceNorm M ≤ M.trace.re := by
  obtain ⟨T, hT, hT_att⟩ := traceNorm_attained M
  rw [← hT_att]
  set S : Matrix I I ℂ := CFC.sqrt M
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hSS : S * Sᴴ = M := by
    rw [hSh]; exact CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM)
  have h1 := re_trace_mul_conjTranspose_le_frob (T * S) S
  have hTS := frob_sq_mul_left_le T S hT
  have hS_eq : (∑ j : I, ∑ i : I, ‖S i j‖ ^ 2) = M.trace.re := by
    rw [frob_sq_eq_trace_mul_conjTranspose, hSS]
  have hMnn : 0 ≤ M.trace.re := (RCLike.nonneg_iff.mp hM.trace_nonneg).1
  calc (Matrix.trace (T * M)).re
      = (Matrix.trace (T * S * Sᴴ)).re := by rw [← hSS, Matrix.mul_assoc]
    _ ≤ Real.sqrt (∑ j : I, ∑ i : I, ‖(T * S) i j‖ ^ 2) *
          Real.sqrt (∑ j : I, ∑ i : I, ‖S i j‖ ^ 2) := h1
    _ ≤ Real.sqrt (M.trace.re) * Real.sqrt (M.trace.re) := by
        rw [hS_eq] at hTS ⊢
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hTS) (Real.sqrt_nonneg _)
    _ = M.trace.re := Real.mul_self_sqrt hMnn

/-- Theorem 1 (`prop:terminal-field` (i), exact gentle spectator vacuum projection bound
`≤ √η + η / 2` on finite CQ block direct sums):
for ANY finite classical record alphabet `C`, ANY finite native-plus-reference space `B`,
ANY finite spectator space `Spec` with vacuum state `s0 : Spec`, and ANY PSD CQ block family
`ρ : C → Matrix (B × Spec) (B × Spec) ℂ` with total trace `∑ c, (ρ c).trace.re = 1` and
total non-vacuum spectator probability `1 - ∑ c, ∑ b, (ρ c (b, s0) (b, s0)).re ≤ η`:
`(1 / 2) * ∑ c, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0) ≤ Real.sqrt η + η / 2`. -/
theorem terminal_gentle_spectator_projection_cq_bound
    {C B Spec : Type*} [Fintype C] [Fintype B] [DecidableEq B] [Fintype Spec] [DecidableEq Spec]
    (s0 : Spec) (ρ : C → Matrix (B × Spec) (B × Spec) ℂ) (η : ℝ)
    (hρ_psd : ∀ c, (ρ c).PosSemidef)
    (hρ_tr : (∑ c : C, (ρ c).trace.re) = 1)
    (hvac_def : 1 - (∑ c : C, ∑ b : B, (ρ c (b, s0) (b, s0)).re) ≤ η) :
    (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0) ≤
      Real.sqrt η + η / 2 := by
  let P : Matrix (B × Spec) (B × Spec) ℂ := (1 : Matrix B B ℂ) ⊗ₖ vacProj s0
  let Q : Matrix (B × Spec) (B × Spec) ℂ := 1 - P
  have hPh : Pᴴ = P := by
    ext ⟨b1, s1⟩ ⟨b2, s2⟩
    by_cases hb : b1 = b2 <;> by_cases hs1 : s1 = s0 <;> by_cases hs2 : s2 = s0 <;>
      simp [P, vacProj, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hb, hs1, hs2,
        Ne.symm]
  have hPp : P * P = P := by
    dsimp [P]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext s1 s2
    simp only [Matrix.mul_apply, vacProj, Matrix.of_apply]
    by_cases hs1 : s1 = s0 <;> by_cases hs2 : s2 = s0
    · rw [hs1, hs2]
      rw [Finset.sum_eq_single s0]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hs1, hs2, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun s _ => by simp
    · simp only [hs1, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun s _ => by simp
    · simp only [hs1, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun s _ => by simp
  have hQh : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  -- Exact identity: P * ρ c * P = (of fun b1 b2 => ρ c (b1, s0) (b2, s0)) ⊗ₖ vacProj s0
  have hPρP : ∀ c, P * ρ c * P =
      (Matrix.of fun b1 b2 : B => ρ c (b1, s0) (b2, s0)) ⊗ₖ vacProj s0 := by
    intro c
    ext ⟨b1, s1⟩ ⟨b2, s2⟩
    simp only [Matrix.mul_apply, P, vacProj, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    have hinner : ∀ x : B × Spec,
        (∑ y : B × Spec, (if b1 = y.1 then (1 : ℂ) else 0) *
          (if s1 = s0 ∧ y.2 = s0 then 1 else 0) * ρ c y x) =
        if s1 = s0 then ρ c (b1, s0) x else 0 := by
      intro x
      rw [Finset.sum_eq_single (b1, s0)]
      · by_cases hs1 : s1 = s0 <;> simp [hs1]
      · intro y _ hy
        by_cases h1 : b1 = y.1
        · have h2 : y.2 ≠ s0 := fun hs => hy (Prod.ext h1.symm hs)
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_eq_single (b2, s0)]
    · by_cases hs1 : s1 = s0 <;> by_cases hs2 : s2 = s0 <;> simp [hs1, hs2]
    · intro x _ hx
      by_cases h1 : x.1 = b2
      · have h2 : x.2 ≠ s0 := fun hs => hx (Prod.ext h1 hs)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Exact identity for Q * ρ c * Q diagonal trace = (ρ c).trace.re - ∑ b, (ρ c (b, s0) (b, s0)).re
  have hQ_tr : ∀ c, ((Q * ρ c * Q).trace).re =
      (ρ c).trace.re - ∑ b : B, (ρ c (b, s0) (b, s0)).re := by
    intro c
    have htr1 : (Q * ρ c * Q).trace = (Q * ρ c).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      have hQp : Q * Q = Q := by
        dsimp [Q]; rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
          Matrix.mul_one, Matrix.one_mul, hPp]
        abel
      rw [hQp]
    have htr2 : (Q * ρ c).trace = (ρ c).trace - (P * ρ c * P).trace := by
      have hP2 : (P * ρ c * P).trace = (P * ρ c).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPp]
      rw [hP2]
      dsimp [Q]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    have hPtr : ((P * ρ c * P).trace).re = ∑ b : B, (ρ c (b, s0) (b, s0)).re := by
      rw [hPρP c, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single s0]
      · simp [Matrix.diag, vacProj, Matrix.kroneckerMap_apply]
      · intro s _ hs; simp [Matrix.diag, vacProj, Matrix.kroneckerMap_apply, hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr1, htr2, Complex.sub_re, hPtr]
  -- Exact block residual: partialTraceSpec (ρ c) - M_vac c = partialTraceSpec (Q * ρ c * Q)
  have hres_eq : ∀ c, ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0 =
      (ρ c - P * ρ c * P) - (partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0) := by
    intro c
    have hpt : partialTraceSpec (ρ c) =
        (Matrix.of fun b1 b2 : B => ρ c (b1, s0) (b2, s0)) + partialTraceSpec (Q * ρ c * Q) := by
      ext b1 b2
      simp only [partialTraceSpec, Matrix.add_apply, Matrix.of_apply]
      have hQentry : ∀ s : Spec, (Q * ρ c * Q) (b1, s) (b2, s) =
          if s = s0 then 0 else ρ c (b1, s) (b2, s) := by
        intro s
        have hQact : ∀ (u v : B × Spec), Q u v = if u = v ∧ u.2 ≠ s0 then 1 else 0 := by
          intro ⟨bu, su⟩ ⟨bv, sv⟩
          dsimp [Q, P, vacProj]
          simp only [Matrix.one_apply]
          by_cases hbuv : bu = bv <;> by_cases hsuv : su = sv <;> by_cases hs0 : su = s0
          · subst hbuv hsuv hs0; simp
          · subst hbuv hsuv; simp [hs0]
          · subst hbuv hs0; simp [hsuv, Ne.symm hsuv]
          · subst hbuv; simp [hsuv, hs0]
          · subst hsuv hs0; simp [hbuv]
          · subst hsuv; simp [hbuv]
          · subst hs0; simp [hbuv]
          · simp [hbuv]
        simp only [Matrix.mul_apply]
        have hleft : ∀ x : B × Spec, (∑ y : B × Spec, Q (b1, s) y * ρ c y x) =
            if s = s0 then 0 else ρ c (b1, s) x := by
          intro x
          rw [Finset.sum_eq_single (b1, s)]
          · rw [hQact]; by_cases hs : s = s0 <;> simp [hs]
          · intro y _ hy; rw [hQact]; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hleft]
        rw [Finset.sum_eq_single (b2, s)]
        · rw [hQact]; by_cases hs : s = s0 <;> simp [hs]
        · intro x _ hx; rw [hQact]; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hQentry]
      rw [← Finset.add_sum_erase Finset.univ (fun s => ρ c (b1, s) (b2, s)) (Finset.mem_univ s0)]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun s => if s = s0 then 0 else ρ c (b1, s) (b2, s))
        (Finset.mem_univ s0), if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [if_neg (Finset.ne_of_mem_erase hs)]
    rw [hpt, hPρP c]
    ext ⟨b1, s1⟩ ⟨b2, s2⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
    ring
  -- Bound the two pieces for each c
  have hQ_psd : ∀ c, (Q * ρ c * Q).PosSemidef := fun c => by
    have h1 := (hρ_psd c).conjTranspose_mul_mul_same Q
    rwa [hQh] at h1
  have hptQ_psd : ∀ c, (partialTraceSpec (Q * ρ c * Q)).PosSemidef := fun c => by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext b1 b2
      simp only [Matrix.conjTranspose_apply, partialTraceSpec, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hh := (hQ_psd c).isHermitian
      exact congrFun (congrFun hh.eq (b1, s)) (b2, s)
    · intro x
      have hsum : dotProduct (star x) (partialTraceSpec (Q * ρ c * Q) *ᵥ x) =
          ∑ s : Spec, dotProduct (star (fun p : B × Spec => if p.2 = s then x p.1 else 0))
            ((Q * ρ c * Q) *ᵥ (fun p : B × Spec => if p.2 = s then x p.1 else 0)) := by
        have hlhs : dotProduct (star x) (partialTraceSpec (Q * ρ c * Q) *ᵥ x) =
            ∑ s : Spec, ∑ b1 : B, ∑ b2 : B, star (x b1) * ((Q * ρ c * Q) (b1, s) (b2, s) * x b2) := by
          simp only [dotProduct, Matrix.mulVec, partialTraceSpec, Matrix.of_apply, Pi.star_apply,
            Finset.sum_mul, Finset.mul_sum]
          calc ∑ b1 : B, ∑ b2 : B, ∑ s : Spec, star (x b1) * ((Q * ρ c * Q) (b1, s) (b2, s) * x b2)
              = ∑ b1 : B, ∑ s : Spec, ∑ b2 : B, star (x b1) * ((Q * ρ c * Q) (b1, s) (b2, s) * x b2) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ s : Spec, ∑ b1 : B, ∑ b2 : B, star (x b1) * ((Q * ρ c * Q) (b1, s) (b2, s) * x b2) :=
                  Finset.sum_comm
        rw [hlhs]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hrhs : dotProduct (star (fun p : B × Spec => if p.2 = s then x p.1 else 0))
            ((Q * ρ c * Q) *ᵥ (fun p : B × Spec => if p.2 = s then x p.1 else 0)) =
            ∑ b1 : B, ∑ b2 : B, star (x b1) * ((Q * ρ c * Q) (b1, s) (b2, s) * x b2) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          rw [Finset.sum_eq_single s]
          · rw [if_pos rfl, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b2 _ => ?_
            rw [Finset.sum_eq_single s]
            · simp
            · intro s' _ hs'; simp [hs']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro s' _ hs'; exact Finset.sum_eq_zero fun _ _ => by simp [hs']
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hrhs.symm
      rw [hsum]
      exact Finset.sum_nonneg fun s _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hQ_psd c)).2 _
  have hvac_tn : traceNorm (vacProj s0) ≤ 1 := by
    have hpsd : (vacProj s0).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · ext i j; by_cases hi : i = s0 <;> by_cases hj : j = s0 <;> simp [vacProj, hi, hj]
      · intro x
        have h : dotProduct (star x) (vacProj s0 *ᵥ x) = star (x s0) * x s0 := by
          simp only [dotProduct, Matrix.mulVec, vacProj, Matrix.of_apply]
          rw [Finset.sum_eq_single s0]
          · rw [Finset.sum_eq_single s0]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi
            have h0 : (∑ j : Spec, (if i = s0 ∧ j = s0 then (1 : ℂ) else 0) * x j) = 0 :=
              Finset.sum_eq_zero fun _ _ => by simp [hi]
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h, mul_comm, Complex.star_def, Complex.mul_conj]
        exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    have htr : (vacProj s0).trace.re = 1 := by
      simp only [Matrix.trace, Matrix.diag, vacProj, Matrix.of_apply, Complex.re_sum]
      rw [Finset.sum_eq_single s0]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (psd_traceNorm_le_trace (vacProj s0) hpsd).trans_eq htr
  have hptQ_tr : ∀ c, (partialTraceSpec (Q * ρ c * Q)).trace.re = ((Q * ρ c * Q).trace).re := by
    intro c
    simp only [Matrix.trace, Matrix.diag, partialTraceSpec, Matrix.of_apply, Complex.re_sum]
    rw [Fintype.sum_prod_type]
  have hblock : ∀ c, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0) ≤
      2 * Real.sqrt ((ρ c).trace.re * ((Q * ρ c * Q).trace).re) + ((Q * ρ c * Q).trace).re := by
    intro c
    rw [hres_eq c, sub_eq_add_neg]
    refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact single_block_gentle_proj_traceNorm (ρ c) P (hρ_psd c) hPh hPp
    · have hneg : traceNorm (-(partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0)) =
          traceNorm (partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0) := by
        apply le_antisymm
        · obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (-(partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0))
          rw [← hT_att, Matrix.mul_neg, ← Matrix.neg_mul]
          exact (trace_pair_le_traceNorm (-T) _).trans
            (mul_le_of_le_one_left (traceNorm_nonneg_all _) (by simpa [norm_neg] using hT))
        · obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0)
          rw [← hT_att]
          have h1 : T * (partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0) =
              (-T) * (-(partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0)) := by simp
          rw [h1]
          exact (trace_pair_le_traceNorm (-T) _).trans
            (mul_le_of_le_one_left (traceNorm_nonneg_all _) (by simpa [norm_neg] using hT))
      rw [hneg]
      calc traceNorm (partialTraceSpec (Q * ρ c * Q) ⊗ₖ vacProj s0)
          ≤ traceNorm (partialTraceSpec (Q * ρ c * Q)) * traceNorm (vacProj s0) :=
            thermal_traceNorm_kronecker_le _ _
        _ ≤ traceNorm (partialTraceSpec (Q * ρ c * Q)) * 1 :=
            mul_le_mul_of_nonneg_left hvac_tn (traceNorm_nonneg_all _)
        _ ≤ ((partialTraceSpec (Q * ρ c * Q)).trace).re := by
            rw [mul_one]; exact psd_traceNorm_le_trace _ (hptQ_psd c)
        _ = ((Q * ρ c * Q).trace).re := hptQ_tr c
  -- Sum over c and apply Cauchy–Schwarz: ∑_c √(p_c * η_c) ≤ √(∑ p_c) * √(∑ η_c) = √η_0 ≤ √η
  set η0 : ℝ := ∑ c : C, ((Q * ρ c * Q).trace).re
  have hη0_le : η0 ≤ η := by
    have heq : η0 = 1 - ∑ c : C, ∑ b : B, (ρ c (b, s0) (b, s0)).re := by
      dsimp [η0]
      simp_rw [hQ_tr]
      rw [Finset.sum_sub_distrib, hρ_tr]
    linarith
  have hcs_c : (∑ c : C, Real.sqrt ((ρ c).trace.re * ((Q * ρ c * Q).trace).re)) ≤ Real.sqrt η0 := by
    have hp_nn : ∀ c, 0 ≤ (ρ c).trace.re := fun c => (RCLike.nonneg_iff.mp (hρ_psd c).trace_nonneg).1
    have hq_nn : ∀ c, 0 ≤ ((Q * ρ c * Q).trace).re := fun c => (RCLike.nonneg_iff.mp (hQ_psd c).trace_nonneg).1
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun c : C => Real.sqrt ((ρ c).trace.re)) (fun c : C => Real.sqrt (((Q * ρ c * Q).trace).re))
    have hlhs : (∑ c : C, Real.sqrt ((ρ c).trace.re * ((Q * ρ c * Q).trace).re)) =
        ∑ c : C, Real.sqrt ((ρ c).trace.re) * Real.sqrt (((Q * ρ c * Q).trace).re) :=
      Finset.sum_congr rfl fun c _ => Real.sqrt_mul (hp_nn c) _
    have hr1 : (∑ c : C, Real.sqrt ((ρ c).trace.re) ^ 2) = 1 := by
      rw [← hρ_tr]; exact Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hp_nn c)
    have hr2 : (∑ c : C, Real.sqrt (((Q * ρ c * Q).trace).re) ^ 2) = η0 := by
      dsimp [η0]; exact Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hq_nn c)
    rw [hlhs]
    rw [hr1, hr2, one_mul] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_bound : ∑ c : C, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0) ≤
      2 * Real.sqrt η + η := by
    calc ∑ c : C, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0)
        ≤ ∑ c : C, (2 * Real.sqrt ((ρ c).trace.re * ((Q * ρ c * Q).trace).re) +
            ((Q * ρ c * Q).trace).re) := Finset.sum_le_sum fun c _ => hblock c
      _ = 2 * (∑ c : C, Real.sqrt ((ρ c).trace.re * ((Q * ρ c * Q).trace).re)) + η0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * Real.sqrt η0 + η0 := by linarith
      _ ≤ 2 * Real.sqrt η + η := by linarith [Real.sqrt_le_sqrt hη0_le]
  linarith

/-- Theorem 2 (`prop:terminal-field` (i), full-catalogue CQ comparison with derived spectator cap
`< 1/1024`):
composes guarded history invariance (`ρ_1 = ρ_0`), the baseline CQ ledger
`(1/2) ∑_c ‖partialTraceSpec (ρ_0 c) - X c‖_1 ≤ e_base`, and the gentle spectator projection bound
`a_{k,δ} = √(k δ) + k δ / 2`, **proving** `a_{k,δ} < 1/1024` from the concrete spectator occupation
budget `0 ≤ k δ ≤ (1/1025)²` and deriving the joint CQ half-trace bound `≤ e_base + a_{k,δ}`. -/
theorem terminal_full_catalogue_cq_ledger_and_spectator_cap
    {C B Spec : Type*} [Fintype C] [Fintype B] [DecidableEq B] [Fintype Spec] [DecidableEq Spec]
    (s0 : Spec) (ρ1 ρ0 : C → Matrix (B × Spec) (B × Spec) ℂ) (X : C → Matrix B B ℂ)
    (k : ℕ) (δ e_base : ℝ)
    (hguard : ∀ c, ρ1 c = ρ0 c)
    (hρ0_psd : ∀ c, (ρ0 c).PosSemidef)
    (hρ0_tr : (∑ c : C, (ρ0 c).trace.re) = 1)
    (hvac_def : 1 - (∑ c : C, ∑ b : B, (ρ0 c (b, s0) (b, s0)).re) ≤ (k : ℝ) * δ)
    (hbase : (1 / 2 : ℝ) * ∑ c : C, traceNorm (partialTraceSpec (ρ0 c) - X c) ≤ e_base)
    (hocc_le : (k : ℝ) * δ ≤ (1 / 1025 : ℝ) ^ 2) :
    let a_kd := Real.sqrt ((k : ℝ) * δ) + ((k : ℝ) * δ) / 2
    a_kd < 1 / 1024 ∧
    (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ1 c - X c ⊗ₖ vacProj s0) ≤ e_base + a_kd := by
  have hcap : Real.sqrt ((k : ℝ) * δ) + ((k : ℝ) * δ) / 2 < 1 / 1024 := by
    have hsq : Real.sqrt ((k : ℝ) * δ) ≤ 1 / 1025 := by
      calc Real.sqrt ((k : ℝ) * δ)
          ≤ Real.sqrt ((1 / 1025 : ℝ) ^ 2) := Real.sqrt_le_sqrt hocc_le
        _ = 1 / 1025 := Real.sqrt_sq (by norm_num)
    have hhalf : ((k : ℝ) * δ) / 2 ≤ ((1 / 1025 : ℝ) ^ 2) / 2 := by linarith
    have hnum : (1 / 1025 : ℝ) + ((1 / 1025 : ℝ) ^ 2) / 2 < 1 / 1024 := by norm_num
    linarith
  refine ⟨hcap, ?_⟩
  have hspec := terminal_gentle_spectator_projection_cq_bound s0 ρ0 ((k : ℝ) * δ)
    hρ0_psd hρ0_tr hvac_def
  have hvac_tn : traceNorm (vacProj s0) ≤ 1 := by
    have hpsd : (vacProj s0).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · ext i j; by_cases hi : i = s0 <;> by_cases hj : j = s0 <;> simp [vacProj, hi, hj]
      · intro x
        have h : dotProduct (star x) (vacProj s0 *ᵥ x) = star (x s0) * x s0 := by
          simp only [dotProduct, Matrix.mulVec, vacProj, Matrix.of_apply]
          rw [Finset.sum_eq_single s0]
          · rw [Finset.sum_eq_single s0]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi
            have h0 : (∑ j : Spec, (if i = s0 ∧ j = s0 then (1 : ℂ) else 0) * x j) = 0 :=
              Finset.sum_eq_zero fun _ _ => by simp [hi]
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h, mul_comm, Complex.star_def, Complex.mul_conj]
        exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
    have htr : (vacProj s0).trace.re = 1 := by
      simp only [Matrix.trace, Matrix.diag, vacProj, Matrix.of_apply, Complex.re_sum]
      rw [Finset.sum_eq_single s0]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (psd_traceNorm_le_trace (vacProj s0) hpsd).trans_eq htr
  have htri : ∀ c, traceNorm (ρ1 c - X c ⊗ₖ vacProj s0) ≤
      traceNorm (ρ0 c - partialTraceSpec (ρ0 c) ⊗ₖ vacProj s0) +
        traceNorm (partialTraceSpec (ρ0 c) - X c) := by
    intro c
    rw [hguard c]
    have hsplit : ρ0 c - X c ⊗ₖ vacProj s0 =
        (ρ0 c - partialTraceSpec (ρ0 c) ⊗ₖ vacProj s0) +
        ((partialTraceSpec (ρ0 c) - X c) ⊗ₖ vacProj s0) := by
      ext ⟨b1, s1⟩ ⟨b2, s2⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
      ring
    rw [hsplit]
    refine (traceNorm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (thermal_traceNorm_kronecker_le _ _).trans
      ((mul_le_mul_of_nonneg_left hvac_tn (traceNorm_nonneg_all _)).trans (by simp))
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => htri c
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-! ### Section 2: CQ Effect Duality, `1/2` GHZ Separable Ceiling, Five Witnesses, & Compensated Idle -/

/-- Theorem 3 (`prop:terminal-field` (i), exact trace-distance duality on CQ block direct sums):
if `∑ c, (ρ c).trace.re = ∑ c, (σ c).trace.re` and every `E c` is a Hermitian effect
(`E c` PSD and `1 - E c` PSD), then
`|∑ c, (Matrix.trace (E c * (ρ c - σ c))).re| ≤ (1 / 2) * ∑ c, traceNorm (ρ c - σ c)`. -/
theorem terminal_cq_effect_expectation_bound
    {C I : Type*} [Fintype C] [Fintype I] [DecidableEq I]
    (E ρ σ : C → Matrix I I ℂ)
    (hE0 : ∀ c, (E c).PosSemidef)
    (hE1 : ∀ c, (1 - E c).PosSemidef)
    (htr : (∑ c : C, (ρ c).trace.re) = ∑ c : C, (σ c).trace.re) :
    |∑ c : C, (Matrix.trace (E c * (ρ c - σ c))).re| ≤
      (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ c - σ c) := by
  have hS_norm : ∀ c, ‖(2 : ℂ) • E c - 1‖ ≤ 1 := by
    intro c
    -- Let S = 2 E - 1; Sᴴ = S and 1 - S² = 4 E (1 - E) ≥ 0, or directly |⟨v, S v⟩| ≤ ‖v‖²
    -- Even cleaner: on any vector v, ‖S v‖² = ⟨v, (2E - 1)² v⟩ = ⟨v, v⟩ - 4 ⟨v, E(1-E)v⟩ ≤ ‖v‖²
    -- Wait: E and 1-E commute and are PSD, so (1 - S^2) = 4 (E^{1/2} (1-E) E^{1/2}) is PSD!
    set S := (2 : ℂ) • E c - 1
    have hSh : Sᴴ = S := by
      dsimp [S]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        (hE0 c).isHermitian.eq]
      simp
    have h1S2 : (1 - S * S).PosSemidef := by
      set A := CFC.sqrt (E c)
      have hAh : Aᴴ = A := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E c))).isHermitian.eq
      have hAA : A * A = E c := CFC.sqrt_mul_sqrt_self (E c) (Matrix.nonneg_iff_posSemidef.mpr (hE0 c))
      have hcomm : Commute A (1 - E c) := by
        have h1 : Commute A (E c) := by
          unfold Commute SemiconjBy; rw [← hAA, Matrix.mul_assoc]
        exact (Commute.one_right A).sub_right h1
      have hid : 1 - S * S = (4 : ℂ) • (Aᴴ * (1 - E c) * A) := by
        have h2 : Aᴴ * (1 - E c) * A = E c - E c * E c := by
          rw [hAh, Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, hAA, Matrix.mul_sub, Matrix.mul_one]
        rw [h2]
        dsimp [S]
        ext i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hsum : (∑ k, ((2 : ℂ) * E c i k - if i = k then 1 else 0) *
            ((2 : ℂ) * E c k j - if k = j then 1 else 0)) =
            4 * (∑ k, E c i k * E c k j) - 4 * E c i j + (if i = j then 1 else 0) := by
          have hpt : ∀ k, ((2 : ℂ) * E c i k - if i = k then 1 else 0) *
              ((2 : ℂ) * E c k j - if k = j then 1 else 0) =
              4 * (E c i k * E c k j) - 2 * ((if i = k then (1 : ℂ) else 0) * E c k j) -
                2 * (E c i k * (if k = j then (1 : ℂ) else 0)) +
                (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0) := fun k => by ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hs1 : (∑ k, (if i = k then (1 : ℂ) else 0) * E c k j) = E c i j := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs2 : (∑ k, E c i k * (if k = j then (1 : ℂ) else 0)) = E c i j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hs3 : (∑ k, (if i = k then (1 : ℂ) else 0) * (if k = j then (1 : ℂ) else 0)) =
              if i = j then 1 else 0 := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs1, hs2, hs3]; ring
        rw [hsum]; ring
      rw [hid]
      exact ((hE1 c).conjTranspose_mul_mul_same A).smul (by norm_num : (0 : ℂ) ≤ 4)
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖Matrix.toLpLin 2 2 S v‖ ≤ ‖v‖
    rw [Matrix.toLpLin_apply]
    have hsq : ‖WithLp.toLp 2 (S *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hnorm_dot : ∀ w : I → ℂ, ‖WithLp.toLp 2 w‖ ^ 2 = (dotProduct (star w) w).re := fun w => by
        rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      have hdiff_nn : 0 ≤ (dotProduct (star v.ofLp) ((1 - S * S) *ᵥ v.ofLp)).re :=
        (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h1S2).2 v.ofLp)).1
      have hSv : dotProduct (star (S *ᵥ v.ofLp)) (S *ᵥ v.ofLp) =
          dotProduct (star v.ofLp) ((S * S) *ᵥ v.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hSh,
          ← Matrix.dotProduct_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hdiff_nn
      have hv_eq : ‖v‖ ^ 2 = (dotProduct (star v.ofLp) v.ofLp).re := by
        simpa using hnorm_dot v.ofLp
      rw [hnorm_dot, hSv, hv_eq]; linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsum_eq : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (∑ c : C, (Matrix.trace (E c * (ρ c - σ c))).re) ≤
        (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ c - σ c) := by
    intro s hs
    have hzero : ∑ c : C, (Matrix.trace (ρ c - σ c)).re = 0 := by
      simp_rw [Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]; linarith
    have hrew : 2 * (s * ∑ c : C, (Matrix.trace (E c * (ρ c - σ c))).re) =
        ∑ c : C, (Matrix.trace (((s : ℂ) • ((2 : ℂ) • E c - 1)) * (ρ c - σ c))).re := by
      have hpt : ∀ c, (Matrix.trace (((s : ℂ) • ((2 : ℂ) • E c - 1)) * (ρ c - σ c))).re =
          2 * s * (Matrix.trace (E c * (ρ c - σ c))).re - s * (Matrix.trace (ρ c - σ c)).re := by
        intro c
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re]
        have h2 : ((2 : ℂ) * Matrix.trace (E c * (ρ c - σ c))).re =
            2 * (Matrix.trace (E c * (ρ c - σ c))).re := by
          simp
        rw [h2]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, mul_zero, sub_zero]
      ring
    have hbound : ∑ c : C, (Matrix.trace (((s : ℂ) • ((2 : ℂ) • E c - 1)) * (ρ c - σ c))).re ≤
        ∑ c : C, traceNorm (ρ c - σ c) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hnorm : ‖(s : ℂ) • ((2 : ℂ) • E c - 1)‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real]
        have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
        rw [hs1, one_mul]; exact hS_norm c
      exact (trace_pair_le_traceNorm _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg_all _) hnorm)
    linarith
  rw [abs_le]
  exact ⟨by linarith [hsum_eq (-1) (Or.inr rfl)], by linarith [hsum_eq 1 (Or.inl rfl)]⟩

/-- Normalized 3-qubit GHZ vector `|GHZ_{x,z}⟩ = (|0, z, 0⟩ + (-1)^x |1, !z, 1⟩) / √2`
across bipartition `F : Bool` vs `Bf : Bool × Bool`. -/
def ghzVec (x z : Bool) : Bool × (Bool × Bool) → ℂ := fun p =>
  if p = (false, (z, false)) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
  else if p = (true, (!z, true)) then (((if x then (-1 : ℝ) else 1) / Real.sqrt 2 : ℝ) : ℂ)
  else 0

/-- Theorem 4 (`prop:terminal-field` (i), exact GHZ witness & `1/2` separable ceiling across `F | Bf`):
for every parity setting `(x, z) : Bool × Bool`:
1. `|GHZ_{x,z}⟩` is a unit vector (`‖|GHZ_{x,z}⟩‖² = 1`) and achieves overlap `1` with its own
   projector `P_{GHZ,x,z} = |GHZ_{x,z}⟩⟨GHZ_{x,z}|`.
2. For EVERY normalized product state `u ⊗ v` across `F | Bf` (`∑ a, ‖u a‖² = 1`, `∑ b, ‖v b‖² = 1`),
   the squared overlap `|⟨u ⊗ v, GHZ_{x,z}⟩|² ≤ 1 / 2`.
3. Consequently, EVERY separable mixture `∑ i, w i * |⟨u i ⊗ v i, GHZ_{x,z}⟩|²` (`w i ≥ 0, ∑ w i = 1`)
   has overlap `≤ 1 / 2`. -/
theorem terminal_ghz_separable_ceiling (x z : Bool) :
    (∑ p : Bool × (Bool × Bool), ‖ghzVec x z p‖ ^ 2) = 1 ∧
    (∀ (u : Bool → ℂ) (v : Bool × Bool → ℂ),
      (∑ a : Bool, ‖u a‖ ^ 2) = 1 →
      (∑ b : Bool × Bool, ‖v b‖ ^ 2) = 1 →
      ‖∑ p : Bool × (Bool × Bool), star (u p.1 * v p.2) * ghzVec x z p‖ ^ 2 ≤ 1 / 2) ∧
    (∀ {K : Type*} [Fintype K] (w : K → ℝ) (u : K → Bool → ℂ) (v : K → Bool × Bool → ℂ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, (∑ a : Bool, ‖u i a‖ ^ 2) = 1) →
      (∀ i, (∑ b : Bool × Bool, ‖v i b‖ ^ 2) = 1) →
      (∑ i : K, w i * ‖∑ p : Bool × (Bool × Bool), star (u i p.1 * v i p.2) * ghzVec x z p‖ ^ 2) ≤
        1 / 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm_ghz : (∑ p : Bool × (Bool × Bool), ‖ghzVec x z p‖ ^ 2) = 1 := by
    cases x <;> cases z <;>
      simp [ghzVec, Fintype.sum_prod_type, hsq2] <;>
      norm_num
  have hprod : ∀ (u : Bool → ℂ) (v : Bool × Bool → ℂ),
      (∑ a : Bool, ‖u a‖ ^ 2) = 1 →
      (∑ b : Bool × Bool, ‖v b‖ ^ 2) = 1 →
      ‖∑ p : Bool × (Bool × Bool), star (u p.1 * v p.2) * ghzVec x z p‖ ^ 2 ≤ 1 / 2 := by
    intro u v hu hv
    set sgn : ℝ := if x then (-1 : ℝ) else 1
    have hsgn : ‖(sgn : ℂ)‖ = 1 := by
      cases x <;> simp [sgn]
    have hsum_eq : (∑ p : Bool × (Bool × Bool), star (u p.1 * v p.2) * ghzVec x z p) =
        star (u false * v (z, false)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
        star (u true * v (!z, true)) * ((sgn / Real.sqrt 2 : ℝ) : ℂ) := by
      cases x <;> cases z <;>
        simp [ghzVec, sgn, Fintype.sum_prod_type] <;> ring
    rw [hsum_eq]
    have htri : ‖star (u false * v (z, false)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
        star (u true * v (!z, true)) * ((sgn / Real.sqrt 2 : ℝ) : ℂ)‖ ≤
        (‖u false‖ * ‖v (z, false)‖ + ‖u true‖ * ‖v (!z, true)‖) / Real.sqrt 2 := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖star (u false * v (z, false)) * ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ =
          ‖u false‖ * ‖v (z, false)‖ / Real.sqrt 2 := by
        rw [norm_mul, norm_star, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        ring
      have h2 : ‖star (u true * v (!z, true)) * ((sgn / Real.sqrt 2 : ℝ) : ℂ)‖ =
          ‖u true‖ * ‖v (!z, true)‖ / Real.sqrt 2 := by
        rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg 2)]
        have habs : |sgn| = 1 := by cases x <;> simp [sgn]
        rw [habs]; ring
      rw [h1, h2]; ring_nf; exact le_rfl
    have hsq_le : ‖star (u false * v (z, false)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
        star (u true * v (!z, true)) * ((sgn / Real.sqrt 2 : ℝ) : ℂ)‖ ^ 2 ≤
        (‖u false‖ * ‖v (z, false)‖ + ‖u true‖ * ‖v (!z, true)‖) ^ 2 / 2 := by
      calc _ ≤ ((‖u false‖ * ‖v (z, false)‖ + ‖u true‖ * ‖v (!z, true)‖) / Real.sqrt 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = (‖u false‖ * ‖v (z, false)‖ + ‖u true‖ * ‖v (!z, true)‖) ^ 2 / 2 := by
            rw [div_pow, hsq2]
    have hcs_uv : (‖u false‖ * ‖v (z, false)‖ + ‖u true‖ * ‖v (!z, true)‖) ^ 2 ≤
        (‖u false‖ ^ 2 + ‖u true‖ ^ 2) * (‖v (z, false)‖ ^ 2 + ‖v (!z, true)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u false‖ * ‖v (!z, true)‖ - ‖u true‖ * ‖v (z, false)‖)]
    have hu_sum : ‖u false‖ ^ 2 + ‖u true‖ ^ 2 = 1 := by
      simpa [Fintype.sum_bool, add_comm] using hu
    have hv_sub : ‖v (z, false)‖ ^ 2 + ‖v (!z, true)‖ ^ 2 ≤ 1 := by
      rw [← hv]
      have hne : (z, false) ≠ (!z, true) := by simp
      have hpair : ({(z, false), (!z, true)} : Finset (Bool × Bool)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b : Bool × Bool => ‖v b‖ ^ 2) hpair
        (fun b _ _ => sq_nonneg ‖v b‖)
      simpa [Finset.sum_pair hne] using hle
    have hprod_le1 : (‖u false‖ ^ 2 + ‖u true‖ ^ 2) * (‖v (z, false)‖ ^ 2 + ‖v (!z, true)‖ ^ 2) ≤ 1 := by
      rw [hu_sum, one_mul]; exact hv_sub
    linarith
  refine ⟨hnorm_ghz, hprod, ?_⟩
  intro K _ w u v hw hwsum hu hv
  calc ∑ i : K, w i * ‖∑ p : Bool × (Bool × Bool), star (u i p.1 * v i p.2) * ghzVec x z p‖ ^ 2
      ≤ ∑ i : K, w i * (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hprod (u i) (v i) (hu i) (hv i)) (hw i)
    _ = (∑ i : K, w i) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 1 / 2 := by rw [hwsum, one_mul]

/-- Bosonic single-mode Gaussian/thermal spectator entropy `g(δ) = (1 + δ) log (1 + δ) - δ log δ`. -/
def bosonicModeEntropy (δ : ℝ) : ℝ :=
  (1 + δ) * Real.log (1 + δ) - δ * Real.log δ

/-- Rank-one 3-qubit GHZ projector `|ghzVec x z⟩⟨ghzVec x z|` on `Bool × (Bool × Bool)`. -/
def ghzProj (x z : Bool) : Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ :=
  Matrix.of fun p q => ghzVec x z p * star (ghzVec x z q)

/-- Every finite density matrix satisfies `ρ ≤ 1` in Loewner order (`(1 - ρ).PosSemidef`). -/
private theorem one_sub_density_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hρ_tr : ρ.trace = 1) :
    (1 - ρ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hρ.isHermitian.eq]
  · intro x
    set S : Matrix I I ℂ := CFC.sqrt ρ
    have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have hSS : S * Sᴴ = ρ := by
      rw [hSh]; exact CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
    have hquad_eq : dotProduct (star x) (ρ *ᵥ x) =
        ((∑ i : I, ‖(S *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
      have hLHS : dotProduct (star x) (ρ *ᵥ x) =
          ∑ a : I, ∑ i : I, ∑ b : I, star (x a) * S a i * star (S b i) * x b := by
        rw [← hSS]
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        ring
      have hRHS : ((∑ i : I, ‖(S *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) =
          ∑ i : I, ∑ a : I, ∑ b : I, star (x a) * S a i * star (S b i) * x b := by
        simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
          Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hS1 : (starRingEnd ℂ) (S i a) = S a i := by
          have := congrFun (congrFun hSh a) i
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
        have hS2 : S i b = star (S b i) := by
          have := congrFun (congrFun hSh i) b
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hS1, hS2, Complex.star_def]
        ring
      rw [hLHS, hRHS, Finset.sum_comm]
    have hcs_i : ∀ i : I, ‖(S *ᵥ x) i‖ ^ 2 ≤ (∑ j : I, ‖S i j‖ ^ 2) * (∑ j : I, ‖x j‖ ^ 2) := by
      intro i
      have htri : ‖(S *ᵥ x) i‖ ≤ ∑ j : I, ‖S i j‖ * ‖x j‖ := by
        simpa [Matrix.mulVec, dotProduct, norm_mul] using
          norm_sum_le (Finset.univ : Finset I) (fun j => S i j * x j)
      have hsq : ‖(S *ᵥ x) i‖ ^ 2 ≤ (∑ j : I, ‖S i j‖ * ‖x j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖S i j‖) (fun j => ‖x j‖))
    have hfrob : (∑ i : I, ∑ j : I, ‖S i j‖ ^ 2) = 1 := by
      rw [Finset.sum_comm, frob_sq_eq_trace_mul_conjTranspose S, hSS, hρ_tr, Complex.one_re]
    have hbound : (∑ i : I, ‖(S *ᵥ x) i‖ ^ 2) ≤ ∑ j : I, ‖x j‖ ^ 2 := by
      calc ∑ i : I, ‖(S *ᵥ x) i‖ ^ 2
          ≤ ∑ i : I, (∑ j : I, ‖S i j‖ ^ 2) * (∑ j : I, ‖x j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hcs_i i
        _ = (∑ i : I, ∑ j : I, ‖S i j‖ ^ 2) * (∑ j : I, ‖x j‖ ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = ∑ j : I, ‖x j‖ ^ 2 := by rw [hfrob, one_mul]
    have hx_eq : dotProduct (star x) ((1 : Matrix I I ℂ) *ᵥ x) =
        ((∑ j : I, ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.ofReal_sum,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    rw [Matrix.sub_mulVec, dotProduct_sub, hx_eq, hquad_eq, ← Complex.ofReal_sub]
    exact RCLike.nonneg_iff.mpr
      ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using sub_nonneg.mpr hbound,
       by simp only [RCLike.im_to_complex, Complex.ofReal_im]⟩

/-- Genuine finite density-matrix purity stability lemma:
for ANY two finite density matrices `ρ, σ` (`ρ, σ ≥ 0`, `Tr ρ = Tr σ = 1`),
`|Tr(ρ²) - Tr(σ²)| ≤ ‖ρ - σ‖_1` (i.e. `≤ 2 * ((1/2) ‖ρ - σ‖_1)`).
Proved directly from `terminal_cq_effect_expectation_bound` with the Hermitian effect
`E = (1/2) (ρ + σ)` (`0 ≤ E ≤ 1`). -/
private theorem purity_diff_le_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hρ_tr : ρ.trace = 1) (hσ_tr : σ.trace = 1) :
    |(ρ * ρ).trace.re - (σ * σ).trace.re| ≤ traceNorm (ρ - σ) := by
  let E : Matrix I I ℂ := ((1 / 2 : ℝ) : ℂ) • (ρ + σ)
  have hhalf_nn : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := RCLike.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  have hE_psd : E.PosSemidef := (hρ.add hσ).smul hhalf_nn
  have h1E_psd : (1 - E).PosSemidef := by
    have h1ρ := one_sub_density_posSemidef ρ hρ hρ_tr
    have h1σ := one_sub_density_posSemidef σ hσ hσ_tr
    have heq : 1 - E = ((1 / 2 : ℝ) : ℂ) • ((1 - ρ) + (1 - σ)) := by
      ext i j; simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]
    exact (h1ρ.add h1σ).smul hhalf_nn
  have hcq := terminal_cq_effect_expectation_bound (C := Unit) (I := I)
    (fun _ => E) (fun _ => ρ) (fun _ => σ)
    (fun _ => hE_psd) (fun _ => h1E_psd) (by simp [hρ_tr, hσ_tr])
  have htr_eq : (Matrix.trace (E * (ρ - σ))).re =
      (1 / 2 : ℝ) * ((ρ * ρ).trace.re - (σ * σ).trace.re) := by
    have hmat : Matrix.trace (E * (ρ - σ)) =
        ((1 / 2 : ℝ) : ℂ) * ((ρ * ρ).trace - (σ * σ).trace) := by
      dsimp [E]
      rw [Matrix.smul_mul, Matrix.trace_smul]
      change ((1 / 2 : ℝ) : ℂ) * ((ρ + σ) * (ρ - σ)).trace =
        ((1 / 2 : ℝ) : ℂ) * ((ρ * ρ).trace - (σ * σ).trace)
      congr 1
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_sub, Matrix.trace_mul_comm σ ρ]
      ring
    rw [hmat, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re]
  simp only [Finset.univ_unique, Finset.sum_singleton] at hcq
  rw [htr_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hcq
  linarith

/-- Theorem 5 (`prop:terminal-field` (i), simultaneous survival of all five operational witnesses
of `sections/s04.tex:477-484` derived from actual density/CQ states and the `e_tot` CQ ledger):
1. **Clock-0 spectator entropy:** `bosonicModeEntropy δ = (1+δ) log(1+δ) - δ log δ ≥ 0` for all
   `δ > 0`, and `k * bosonicModeEntropy δ → 0` as `δ → 0⁺`.
2. **Bare Page purities:** for actual density matrices `ρ_early, ρ_D` within half-trace distance
   `e_tot` of ideal densities clearing `2/3 + 2 e_tot` and `15/32 - 2 e_tot`, `purity_diff_le_traceNorm`
   derives `2/3 < Tr(ρ_early²)` and `Tr(ρ_D²) < 15/32`.
3. **Clock-2 `X_B` chronological jump (`> 3/4` bit):** for actual bare/inserted density matrices
   `ρ_bare2, ρ_ins2` within half-trace distance `e_tot` of ideal densities whose shifted purities
   satisfy `P_ins_ideal + 2 e_tot < 2^(-3/4) * (P_bare_ideal - 2 e_tot)`, `purity_diff_le_traceNorm`
   derives the genuine Rényi-2 entropy jump `3/4 < S_2(ρ_ins2) - S_2(ρ_bare2)` in bits.
4. **Clock-3 `CX_{BF}` coherent GHZ witness:** for actual CQ state `ρ_ghz` within CQ half-trace
   distance `e_tot < 1/4` of an ideal CQ state with overlap `1` against the concrete GHZ projector
   `ghzProj x z`, `terminal_cq_effect_expectation_bound` derives `1 - e_tot ≤ E_actual(ghzProj x z)`
   and `1/2 < E_actual(ghzProj x z)`, strictly exceeding the `1/2` separable ceiling of
   `terminal_ghz_separable_ceiling` for every finite separable mixture.
5. **Clock-6 bare-vs-inserted `X_D` terminal Bell separation:** for actual CQ states `ρ_bare6, ρ_ins6`
   within CQ half-trace distance `e_tot < 1/4` of ideal CQ states with Bell expectations `1` and `1/2`
   against a Hermitian effect `0 ≤ E_bell ≤ 1`, `terminal_cq_effect_expectation_bound` derives
   `1 - e_tot ≤ E_actual(bare)`, `E_actual(ins) ≤ 1/2 + e_tot`, and `E_actual(ins) < E_actual(bare)`. -/
theorem terminal_five_operational_witnesses_return
    {I_early I_D I_XB C_ghz C_bell B_bell : Type*}
    [Fintype I_early] [DecidableEq I_early]
    [Fintype I_D] [DecidableEq I_D]
    [Fintype I_XB] [DecidableEq I_XB]
    [Fintype C_ghz] [Fintype C_bell] [Fintype B_bell] [DecidableEq B_bell]
    (k : ℕ) (e_tot : ℝ) (he_lt : e_tot < 1 / 4)
    -- Witness 2: actual & ideal bare Page densities
    (ρ_early σ_early : Matrix I_early I_early ℂ)
    (hρe_psd : ρ_early.PosSemidef) (hσe_psd : σ_early.PosSemidef)
    (hρe_tr : ρ_early.trace = 1) (hσe_tr : σ_early.trace = 1)
    (he_dist : (1 / 2 : ℝ) * traceNorm (ρ_early - σ_early) ≤ e_tot)
    (hσe_pur : 2 / 3 + 2 * e_tot < (σ_early * σ_early).trace.re)
    (ρ_D σ_D : Matrix I_D I_D ℂ)
    (hρD_psd : ρ_D.PosSemidef) (hσD_psd : σ_D.PosSemidef)
    (hρD_tr : ρ_D.trace = 1) (hσD_tr : σ_D.trace = 1)
    (hD_dist : (1 / 2 : ℝ) * traceNorm (ρ_D - σ_D) ≤ e_tot)
    (hσD_pur : (σ_D * σ_D).trace.re < 15 / 32 - 2 * e_tot)
    -- Witness 3: actual & ideal clock-2 X_B bare/inserted densities
    (ρ_bare2 σ_bare2 ρ_ins2 σ_ins2 : Matrix I_XB I_XB ℂ)
    (hρb2_psd : ρ_bare2.PosSemidef) (hσb2_psd : σ_bare2.PosSemidef)
    (hρb2_tr : ρ_bare2.trace = 1) (hσb2_tr : σ_bare2.trace = 1)
    (hb2_dist : (1 / 2 : ℝ) * traceNorm (ρ_bare2 - σ_bare2) ≤ e_tot)
    (hρi2_psd : ρ_ins2.PosSemidef) (hσi2_psd : σ_ins2.PosSemidef)
    (hρi2_tr : ρ_ins2.trace = 1) (hσi2_tr : σ_ins2.trace = 1)
    (hi2_dist : (1 / 2 : ℝ) * traceNorm (ρ_ins2 - σ_ins2) ≤ e_tot)
    (hρi2_pos : 0 < (ρ_ins2 * ρ_ins2).trace.re)
    (hρb2_pos : 0 < (ρ_bare2 * ρ_bare2).trace.re)
    (hXB_gap : (σ_ins2 * σ_ins2).trace.re + 2 * e_tot <
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) * ((σ_bare2 * σ_bare2).trace.re - 2 * e_tot))
    -- Witness 4: actual & ideal clock-3 GHZ CQ states against concrete ghzProj x z
    (x z : Bool)
    (ρ_ghz σ_ghz : C_ghz → Matrix (Bool × (Bool × Bool)) (Bool × (Bool × Bool)) ℂ)
    (hghz_tr : (∑ c : C_ghz, (ρ_ghz c).trace.re) = ∑ c : C_ghz, (σ_ghz c).trace.re)
    (hghz_dist : (1 / 2 : ℝ) * ∑ c : C_ghz, traceNorm (ρ_ghz c - σ_ghz c) ≤ e_tot)
    (hghz_ideal : (∑ c : C_ghz, (Matrix.trace (ghzProj x z * σ_ghz c)).re) = 1)
    -- Witness 5: actual & ideal clock-6 bare/inserted X_D Bell CQ states
    (E_bell : C_bell → Matrix B_bell B_bell ℂ)
    (hEbell_psd : ∀ c, (E_bell c).PosSemidef)
    (hEbell_le : ∀ c, (1 - E_bell c).PosSemidef)
    (ρ_bare6 σ_bare6 ρ_ins6 σ_ins6 : C_bell → Matrix B_bell B_bell ℂ)
    (hb6_tr : (∑ c : C_bell, (ρ_bare6 c).trace.re) = ∑ c : C_bell, (σ_bare6 c).trace.re)
    (hb6_dist : (1 / 2 : ℝ) * ∑ c : C_bell, traceNorm (ρ_bare6 c - σ_bare6 c) ≤ e_tot)
    (hb6_ideal : (∑ c : C_bell, (Matrix.trace (E_bell c * σ_bare6 c)).re) = 1)
    (hi6_tr : (∑ c : C_bell, (ρ_ins6 c).trace.re) = ∑ c : C_bell, (σ_ins6 c).trace.re)
    (hi6_dist : (1 / 2 : ℝ) * ∑ c : C_bell, traceNorm (ρ_ins6 c - σ_ins6 c) ≤ e_tot)
    (hi6_ideal : (∑ c : C_bell, (Matrix.trace (E_bell c * σ_ins6 c)).re) = 1 / 2) :
    -- 1. Clock-0 spectator entropy nonnegativity and vanishing limit as δ → 0⁺
    ((∀ δ : ℝ, 0 < δ → 0 ≤ (k : ℝ) * bosonicModeEntropy δ) ∧
     Filter.Tendsto (fun δ : ℝ => (k : ℝ) * bosonicModeEntropy δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    -- 2. Bare Page purities
    (2 / 3 < (ρ_early * ρ_early).trace.re ∧ (ρ_D * ρ_D).trace.re < 15 / 32) ∧
    -- 3. Clock-2 X_B Rényi-2 entropy jump > 3/4 bit
    (3 / 4 < (-Real.log (ρ_ins2 * ρ_ins2).trace.re / Real.log 2) -
             (-Real.log (ρ_bare2 * ρ_bare2).trace.re / Real.log 2)) ∧
    -- 4. Clock-3 CX_{BF} GHZ witness strictly beating every finite separable mixture (≤ 1/2)
    (1 - e_tot ≤ (∑ c : C_ghz, (Matrix.trace (ghzProj x z * ρ_ghz c)).re) ∧
     ∀ {K : Type} [Fintype K] (w : K → ℝ) (u : K → Bool → ℂ) (v : K → Bool × Bool → ℂ),
       (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
       (∀ i, (∑ a : Bool, ‖u i a‖ ^ 2) = 1) →
       (∀ i, (∑ b : Bool × Bool, ‖v i b‖ ^ 2) = 1) →
       (∑ i : K, w i * ‖∑ p : Bool × (Bool × Bool), star (u i p.1 * v i p.2) * ghzVec x z p‖ ^ 2) <
         (∑ c : C_ghz, (Matrix.trace (ghzProj x z * ρ_ghz c)).re)) ∧
    -- 5. Clock-6 bare-vs-inserted X_D terminal Bell separation
    (1 - e_tot ≤ (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_bare6 c)).re) ∧
     (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_ins6 c)).re) ≤ 1 / 2 + e_tot ∧
     (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_ins6 c)).re) <
       (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_bare6 c)).re)) := by
  -- 1. Clock-0 spectator entropy
  have hW1_nn : ∀ δ : ℝ, 0 < δ → 0 ≤ (k : ℝ) * bosonicModeEntropy δ := by
    intro δ hδ
    have hg : 0 ≤ bosonicModeEntropy δ := by
      unfold bosonicModeEntropy
      have h1 : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
      have h2 : 0 < Real.log ((1 + δ) / δ) := Real.log_pos (by rw [one_lt_div hδ]; linarith)
      have hrew : (1 + δ) * Real.log (1 + δ) - δ * Real.log δ =
          Real.log (1 + δ) + δ * Real.log ((1 + δ) / δ) := by
        rw [Real.log_div (by linarith) hδ.ne']; ring
      rw [hrew]; positivity
    exact mul_nonneg (Nat.cast_nonneg k) hg
  have hW1_lim : Filter.Tendsto (fun δ : ℝ => (k : ℝ) * bosonicModeEntropy δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hterm1 : Filter.Tendsto (fun δ : ℝ => (1 + δ) * Real.log (1 + δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : ContinuousAt (fun δ : ℝ => (1 + δ) * Real.log (1 + δ)) 0 :=
        (continuousAt_const.add continuousAt_id).mul
          ((continuousAt_const.add continuousAt_id).log (by norm_num))
      have hval : ((1 : ℝ) + 0) * Real.log ((1 : ℝ) + 0) = 0 := by simp
      exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    have hterm2 : Filter.Tendsto (fun δ : ℝ => δ * Real.log δ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun δ : ℝ => δ * Real.log δ) (nhds 0) (nhds 0) := by
        simpa using Real.continuous_mul_log.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hdiff : Filter.Tendsto bosonicModeEntropy (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [bosonicModeEntropy] using hterm1.sub hterm2
    simpa using hdiff.const_mul (k : ℝ)
  -- 2. Bare Page purities via purity_diff_le_traceNorm
  have hpe_diff := purity_diff_le_traceNorm ρ_early σ_early hρe_psd hσe_psd hρe_tr hσe_tr
  have hpD_diff := purity_diff_le_traceNorm ρ_D σ_D hρD_psd hσD_psd hρD_tr hσD_tr
  have hW2_early : 2 / 3 < (ρ_early * ρ_early).trace.re := by
    have := (abs_le.mp hpe_diff).1; linarith
  have hW2_D : (ρ_D * ρ_D).trace.re < 15 / 32 := by
    have := (abs_le.mp hpD_diff).2; linarith
  -- 3. Clock-2 X_B Rényi-2 jump via purity_diff_le_traceNorm
  have hb2_diff := purity_diff_le_traceNorm ρ_bare2 σ_bare2 hρb2_psd hσb2_psd hρb2_tr hσb2_tr
  have hi2_diff := purity_diff_le_traceNorm ρ_ins2 σ_ins2 hρi2_psd hσi2_psd hρi2_tr hσi2_tr
  have hW3 : 3 / 4 < (-Real.log (ρ_ins2 * ρ_ins2).trace.re / Real.log 2) -
      (-Real.log (ρ_bare2 * ρ_bare2).trace.re / Real.log 2) := by
    have hins_le : (ρ_ins2 * ρ_ins2).trace.re ≤ (σ_ins2 * σ_ins2).trace.re + 2 * e_tot := by
      have := (abs_le.mp hi2_diff).2; linarith
    have hbare_ge : (σ_bare2 * σ_bare2).trace.re - 2 * e_tot ≤ (ρ_bare2 * ρ_bare2).trace.re := by
      have := (abs_le.mp hb2_diff).1; linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hratio : (ρ_ins2 * ρ_ins2).trace.re <
        (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (ρ_bare2 * ρ_bare2).trace.re := by
      have hstep := mul_le_mul_of_nonneg_left hbare_ge h2pos.le
      linarith
    have hlog := Real.log_lt_log hρi2_pos hratio
    rw [Real.log_mul h2pos.ne' hρb2_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← sub_div, lt_div_iff₀ hlog2_pos]
    linarith
  -- 4. Clock-3 GHZ witness via terminal_cq_effect_expectation_bound + terminal_ghz_separable_ceiling
  have hghz_norm : (∑ p : Bool × (Bool × Bool), ‖ghzVec x z p‖ ^ 2) = 1 :=
    (terminal_ghz_separable_ceiling.{0} x z).1
  have hghz_psd : (ghzProj x z).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext p q; simp [ghzProj, mul_comm]
    · intro v
      have heq : dotProduct (star v) (ghzProj x z *ᵥ v) =
          star (∑ p, star (ghzVec x z p) * v p) * (∑ p, star (ghzVec x z p) * v p) := by
        rw [star_sum, Finset.sum_mul_sum]
        simp only [dotProduct, Matrix.mulVec, ghzProj, Matrix.of_apply, Pi.star_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [star_mul, star_star]
        ring
      rw [heq]
      exact star_mul_self_nonneg (∑ p, star (ghzVec x z p) * v p)
  have hghz_proj_tr : (ghzProj x z).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, ghzProj, Matrix.of_apply]
    have hterm : ∀ p, ghzVec x z p * star (ghzVec x z p) = ((‖ghzVec x z p‖ ^ 2 : ℝ) : ℂ) := fun p => by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
    simp_rw [hterm, ← Complex.ofReal_sum, hghz_norm, Complex.ofReal_one]
  have h1ghz_psd : (1 - ghzProj x z).PosSemidef :=
    one_sub_density_posSemidef (ghzProj x z) hghz_psd hghz_proj_tr
  have hghz_bound := terminal_cq_effect_expectation_bound (fun _ => ghzProj x z) ρ_ghz σ_ghz
    (fun _ => hghz_psd) (fun _ => h1ghz_psd) hghz_tr
  have hghz_diff : |(∑ c : C_ghz, (Matrix.trace (ghzProj x z * ρ_ghz c)).re) - 1| ≤ e_tot := by
    have hsplit : (∑ c : C_ghz, (Matrix.trace (ghzProj x z * (ρ_ghz c - σ_ghz c))).re) =
        (∑ c : C_ghz, (Matrix.trace (ghzProj x z * ρ_ghz c)).re) - 1 := by
      rw [← hghz_ideal, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsplit] at hghz_bound
    exact hghz_bound.trans hghz_dist
  have hW4_lb : 1 - e_tot ≤ ∑ c : C_ghz, (Matrix.trace (ghzProj x z * ρ_ghz c)).re := by
    have := (abs_le.mp hghz_diff).1; linarith
  have hW4_sep : ∀ {K : Type} [Fintype K] (w : K → ℝ) (u : K → Bool → ℂ) (v : K → Bool × Bool → ℂ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, (∑ a : Bool, ‖u i a‖ ^ 2) = 1) →
      (∀ i, (∑ b : Bool × Bool, ‖v i b‖ ^ 2) = 1) →
      (∑ i : K, w i * ‖∑ p : Bool × (Bool × Bool), star (u i p.1 * v i p.2) * ghzVec x z p‖ ^ 2) <
        (∑ c : C_ghz, (Matrix.trace (ghzProj x z * ρ_ghz c)).re) := by
    intro K _ w u v hw hwsum hu hv
    have hceil := (terminal_ghz_separable_ceiling.{0} x z).2.2 w u v hw hwsum hu hv
    linarith
  -- 5. Clock-6 bare-vs-inserted X_D Bell witness via terminal_cq_effect_expectation_bound
  have hb6_bound := terminal_cq_effect_expectation_bound E_bell ρ_bare6 σ_bare6
    hEbell_psd hEbell_le hb6_tr
  have hi6_bound := terminal_cq_effect_expectation_bound E_bell ρ_ins6 σ_ins6
    hEbell_psd hEbell_le hi6_tr
  have hb6_diff : |(∑ c : C_bell, (Matrix.trace (E_bell c * ρ_bare6 c)).re) - 1| ≤ e_tot := by
    have hsplit : (∑ c : C_bell, (Matrix.trace (E_bell c * (ρ_bare6 c - σ_bare6 c))).re) =
        (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_bare6 c)).re) - 1 := by
      rw [← hb6_ideal, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsplit] at hb6_bound
    exact hb6_bound.trans hb6_dist
  have hi6_diff : |(∑ c : C_bell, (Matrix.trace (E_bell c * ρ_ins6 c)).re) - 1 / 2| ≤ e_tot := by
    have hsplit : (∑ c : C_bell, (Matrix.trace (E_bell c * (ρ_ins6 c - σ_ins6 c))).re) =
        (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_ins6 c)).re) - 1 / 2 := by
      rw [← hi6_ideal, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hsplit] at hi6_bound
    exact hi6_bound.trans hi6_dist
  have hb6_lb : 1 - e_tot ≤ ∑ c : C_bell, (Matrix.trace (E_bell c * ρ_bare6 c)).re := by
    have := (abs_le.mp hb6_diff).1; linarith
  have hi6_ub : (∑ c : C_bell, (Matrix.trace (E_bell c * ρ_ins6 c)).re) ≤ 1 / 2 + e_tot := by
    have := (abs_le.mp hi6_diff).2; linarith
  exact ⟨⟨hW1_nn, hW1_lim⟩, ⟨hW2_early, hW2_D⟩, hW3, ⟨hW4_lb, hW4_sep⟩, ⟨hb6_lb, hi6_ub, by linarith⟩⟩

/-- Theorem 6 (`prop:terminal-field` compensated-idle control, `app_o.tex:1857-1865`, `app_e.tex:321-323`):
in ANY C*-algebra `A` with normalized positive state `ω` (`ω 1 = 1`), if `P_F` and `P_D` are
commuting self-adjoint projections (`P_Fᴴ = P_F`, `P_F² = P_F`, `P_Dᴴ = P_D`, `P_D² = P_D`,
`Commute P_F P_D`) representing the two future-null-infinity Bell projectors on the compensated-idle
word (no clock-6 measurement `ℳ_X`), then:
1. Operator union bound: `1 - P_F * P_D ≤ (1 - P_F) + (1 - P_D)`.
2. If each single-pair overlap satisfies `1 - e_tot ≤ (ω P_F).re` and `1 - e_tot ≤ (ω P_D).re`,
   then the joint two-reference Bell overlap satisfies `1 - 2 * e_tot ≤ (ω (P_F * P_D)).re`. -/
theorem terminal_compensated_idle_joint_bell_control
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (P_F P_D : A)
    (hFs : star P_F = P_F) (hFp : P_F * P_F = P_F)
    (hDs : star P_D = P_D) (hDp : P_D * P_D = P_D)
    (hcomm : Commute P_F P_D)
    (e_tot : ℝ)
    (hF : 1 - e_tot ≤ (ω P_F).re) (hD : 1 - e_tot ≤ (ω P_D).re) :
    (1 - P_F * P_D) ≤ (1 - P_F) + (1 - P_D) ∧
    1 - 2 * e_tot ≤ (ω (P_F * P_D)).re := by
  have h1F_star : star (1 - P_F) = 1 - P_F := by rw [star_sub, star_one, hFs]
  have h1D_star : star (1 - P_D) = 1 - P_D := by rw [star_sub, star_one, hDs]
  have h1F_proj : (1 - P_F) * (1 - P_F) = 1 - P_F := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hFp]; abel
  have h1D_proj : (1 - P_D) * (1 - P_D) = 1 - P_D := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hDp]; abel
  have hcomm1 : Commute (1 - P_F) (1 - P_D) :=
    (Commute.one_right (1 - P_F)).sub_right ((Commute.one_left P_D).sub_left hcomm)
  -- Difference ((1 - P_F) + (1 - P_D)) - (1 - P_F * P_D) = (1 - P_F) * (1 - P_D) = ((1-P_F)(1-P_D))^* ((1-P_F)(1-P_D)) ≥ 0!
  have hdiff : ((1 - P_F) + (1 - P_D)) - (1 - P_F * P_D) = (1 - P_F) * (1 - P_D) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]; abel
  have hnn : 0 ≤ (1 - P_F) * (1 - P_D) := by
    have hsq : star ((1 - P_F) * (1 - P_D)) * ((1 - P_F) * (1 - P_D)) = (1 - P_F) * (1 - P_D) := by
      rw [star_mul, h1F_star, h1D_star]
      calc (1 - P_D) * (1 - P_F) * ((1 - P_F) * (1 - P_D))
          = (1 - P_D) * ((1 - P_F) * (1 - P_F)) * (1 - P_D) := by simp only [mul_assoc]
        _ = (1 - P_D) * (1 - P_F) * (1 - P_D) := by rw [h1F_proj]
        _ = (1 - P_F) * (1 - P_D) * (1 - P_D) := by rw [hcomm1.eq]
        _ = (1 - P_F) * ((1 - P_D) * (1 - P_D)) := by simp only [mul_assoc]
        _ = (1 - P_F) * (1 - P_D) := by rw [h1D_proj]
    rw [← hsq]
    exact star_mul_self_nonneg ((1 - P_F) * (1 - P_D))
  have hle : (1 - P_F * P_D) ≤ (1 - P_F) + (1 - P_D) := sub_nonneg.mp (hdiff ▸ hnn)
  refine ⟨hle, ?_⟩
  have hω_nn : 0 ≤ (ω (((1 - P_F) + (1 - P_D)) - (1 - P_F * P_D))).re :=
    (RCLike.nonneg_iff.mp (ω.map_nonneg (sub_nonneg.mpr hle))).1
  rw [map_sub, map_add, map_sub, map_sub, map_sub, hω] at hω_nn
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at hω_nn
  linarith

/-! ### Section 3: Guarded Pullback, Detached Private-Copy Commutation, Union Bound → Exact Floors, & Sharpness -/

/-- Chronological multi-step Heisenberg pullback `step_n ∘ ... ∘ step_1` along a list of clock
step maps `steps : List (A →ₗ[ℂ] A)` (applying the head step first). -/
def chronPullback {A : Type*} [AddCommMonoid A] [Module ℂ A] :
    List (A →ₗ[ℂ] A) → (A →ₗ[ℂ] A)
  | [] => LinearMap.id
  | s :: rest => (chronPullback rest).comp s

/-- Theorem 7 (`prop:terminal-field` (ii)–(iii), chronological multi-step guarded pullback invariance
across histories):
given two chronological sequences of Heisenberg clock steps `steps1, steps0 : List (A →ₗ[ℂ] A)` of
equal length and a nested sequence of guarded subalgebras `G : ℕ → Set A` such that at each clock
step `j`, `steps1[j]` and `steps0[j]` agree on `G j` and preserve the guarded subalgebra into
`G (j + 1)`:
1. By induction over the chronological step list, `chronPullback steps1 X = chronPullback steps0 X`
   for EVERY guarded observable `X ∈ G 0`.
2. Every initial linear state `ω_in` assigns identical expectations `ω_in (chronPullback steps1 X) =
   ω_in (chronPullback steps0 X)` for every `X ∈ G 0`.
3. Consequently, for any guarded early-Bell projector family and guarded private-copy agreement
   projections `(P_s, R_a)` whose products lie in `G 0`, the early Bell overlaps AND the
   `privateCopyMismatch` mass are identically equal between History 1 and History 0. -/
theorem terminal_guarded_pullback_invariance
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω_in : A →ₚ[ℂ] ℂ)
    (steps1 steps0 : List (A →ₗ[ℂ] A))
    (G : ℕ → Set A)
    (hlen : steps1.length = steps0.length)
    (hstep : ∀ (j : ℕ) (hj1 : j < steps1.length) (hj0 : j < steps0.length) (X : A),
      X ∈ G j →
      (steps1[j]'hj1) X = (steps0[j]'hj0) X ∧ (steps0[j]'hj0) X ∈ G (j + 1)) :
    (∀ X ∈ G 0, chronPullback steps1 X = chronPullback steps0 X) ∧
    (∀ X ∈ G 0, ω_in (chronPullback steps1 X) = ω_in (chronPullback steps0 X)) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I]
       (P R : I → A), (∀ s a, P s * R a ∈ G 0) →
       let ω1 : A →ₗ[ℂ] ℂ := ω_in.toLinearMap.comp (chronPullback steps1)
       let ω0 : A →ₗ[ℂ] ℂ := ω_in.toLinearMap.comp (chronPullback steps0)
       privateCopyMismatch (fun s a => (ω1 (P s * R a)).re) =
         privateCopyMismatch (fun s a => (ω0 (P s * R a)).re)) := by
  have hind : ∀ (l1 l0 : List (A →ₗ[ℂ] A)) (G' : ℕ → Set A),
      l1.length = l0.length →
      (∀ (j : ℕ) (hj1 : j < l1.length) (hj0 : j < l0.length) (X : A),
        X ∈ G' j → (l1[j]'hj1) X = (l0[j]'hj0) X ∧ (l0[j]'hj0) X ∈ G' (j + 1)) →
      ∀ X ∈ G' 0, chronPullback l1 X = chronPullback l0 X := by
    intro l1
    induction l1 with
    | nil =>
      intro l0 G' hl _ X _
      cases l0 with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons s1 r1 ih =>
      intro l0 G' hl hst X hX
      cases l0 with
      | nil => simp at hl
      | cons s0 r0 =>
        have hrlen : r1.length = r0.length := by simpa using hl
        have h0 : s1 X = s0 X ∧ s0 X ∈ G' (0 + 1) := hst 0 (by simp) (by simp) X hX
        have hrest : ∀ (j : ℕ) (hj1 : j < r1.length) (hj0 : j < r0.length) (Y : A),
            Y ∈ G' (j + 1) → (r1[j]'hj1) Y = (r0[j]'hj0) Y ∧ (r0[j]'hj0) Y ∈ G' (j + 1 + 1) := by
          intro j hj1 hj0 Y hY
          exact hst (j + 1) (Nat.succ_lt_succ hj1) (Nat.succ_lt_succ hj0) Y hY
        simp only [chronPullback, LinearMap.comp_apply]
        rw [h0.1]
        exact ih r0 (fun k => G' (k + 1)) hrlen hrest (s0 X) h0.2
  have hpull : ∀ X ∈ G 0, chronPullback steps1 X = chronPullback steps0 X :=
    hind steps1 steps0 G hlen hstep
  refine ⟨hpull, fun X hX => by rw [hpull X hX], ?_⟩
  intro I _ _ P R hPR
  unfold privateCopyMismatch
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [LinearMap.comp_apply, hpull (P s * R a) (hPR s a)]

/-- Detached private-copy projection `P_s = e_s ⊗ 1_down` inside the C*-algebra `ℓ^∞(I) ⊗ A_down`
realized concretely as `I → A_down`, where `I` indexes the classical detached private-copy outcomes
and `A_down` is the complete terminal algebra. -/
def detachedPrivateProj {I A_down : Type*} [DecidableEq I] [CStarAlgebra A_down]
    (s : I) : I → A_down :=
  fun i => if i = s then 1 else 0

/-- Downstream observable `1_priv ⊗ X` embedded diagonally into `I → A_down`, acting on the
complete terminal outgoing field, diagonal public records, and retained references while leaving
the detached private copies untouched. -/
def downstreamLift {I A_down : Type*} [CStarAlgebra A_down]
    (X : A_down) : I → A_down :=
  fun _ => X

/-- Theorem 8 (`prop:terminal-field` (ii)–(iii), detached private-copy commutation with the
complete terminal outgoing field, public records, and retained references):
for ANY finite private-copy outcome set `I` (including `I = Fin 2` for `F` or `D` alone and
`I = Fin 2 × Fin 2` for the 4-outcome `(X_F, X_D)` round with failure completion) and ANY
downstream C*-algebra `A_down` carrying the complete terminal outgoing field, diagonal public
records, and retained references, the detached private-copy projections `detachedPrivateProj s`
in `I → A_down` (`ℓ^∞(I) ⊗ A_down`) form a complete family of orthogonal self-adjoint projections
summing to `1` and commuting identically with EVERY downstream observable `downstreamLift X`. -/
theorem terminal_detached_private_copy_commutation
    {I A_down : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra A_down] :
    (∀ s : I, star (detachedPrivateProj (A_down := A_down) s) = detachedPrivateProj s) ∧
    (∀ s : I, detachedPrivateProj (A_down := A_down) s * detachedPrivateProj s =
      detachedPrivateProj s) ∧
    (∀ s t : I, s ≠ t →
      detachedPrivateProj (A_down := A_down) s * detachedPrivateProj t = 0) ∧
    (∑ s : I, detachedPrivateProj (A_down := A_down) s) = 1 ∧
    (∀ (s : I) (X : A_down),
      Commute (detachedPrivateProj s) (downstreamLift X)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s; funext i
    by_cases h : i = s <;> simp [detachedPrivateProj, h]
  · intro s; funext i
    by_cases h : i = s <;> simp [detachedPrivateProj, h]
  · intro s t hst; funext i
    by_cases h1 : i = s
    · subst h1; simp [detachedPrivateProj, hst]
    · simp [detachedPrivateProj, h1]
  · funext i
    simp only [Finset.sum_apply, detachedPrivateProj, Pi.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s X
    unfold Commute SemiconjBy
    funext i
    by_cases h : i = s <;> simp [detachedPrivateProj, downstreamLift, h]

/-- Single-pair early Bell projector `Φ⁺_{F,Ref_F} ⊗ 1_{D,Ref_D}` on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`. -/
def earlyBellProjF :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩ =>
    if f1 = f2 ∧ f1' = f2' ∧ d1 = d1' ∧ d2 = d2' then (2 : ℂ)⁻¹ else 0

/-- Single-pair early Bell projector `1_{F,Ref_F} ⊗ Φ⁺_{D,Ref_D}` on `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)`. -/
def earlyBellProjD :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  Matrix.of fun ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩ =>
    if d1 = d2 ∧ d1' = d2' ∧ f1 = f1' ∧ f2 = f2' then (2 : ℂ)⁻¹ else 0

private theorem earlyBellProj_props :
    earlyBellProjFᴴ = earlyBellProjF ∧
    earlyBellProjF * earlyBellProjF = earlyBellProjF ∧
    earlyBellProjDᴴ = earlyBellProjD ∧
    earlyBellProjD * earlyBellProjD = earlyBellProjD ∧
    earlyBellProjF * earlyBellProjD = (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix ∧
    earlyBellProjD * earlyBellProjF = (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix := by
  have hFs : earlyBellProjFᴴ = earlyBellProjF := by
    ext ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩
    simp only [Matrix.conjTranspose_apply, earlyBellProjF, Matrix.of_apply]
    by_cases h : f1' = f2' ∧ f1 = f2 ∧ d1' = d1 ∧ d2' = d2
    · rcases h with ⟨h1, h2, h3, h4⟩
      simp [h1, h2, h3, h4]
    · have h' : ¬ (f1 = f2 ∧ f1' = f2' ∧ d1 = d1' ∧ d2 = d2') := fun ⟨a, b, c, d⟩ =>
        h ⟨b, a, c.symm, d.symm⟩
      simp [h, h']
  have hDs : earlyBellProjDᴴ = earlyBellProjD := by
    ext ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩
    simp only [Matrix.conjTranspose_apply, earlyBellProjD, Matrix.of_apply]
    by_cases h : d1' = d2' ∧ d1 = d2 ∧ f1' = f1 ∧ f2' = f2
    · rcases h with ⟨h1, h2, h3, h4⟩
      simp [h1, h2, h3, h4]
    · have h' : ¬ (d1 = d2 ∧ d1' = d2' ∧ f1 = f1' ∧ f2 = f2') := fun ⟨a, b, c, d⟩ =>
        h ⟨b, a, c.symm, d.symm⟩
      simp [h, h']
  have hFp : earlyBellProjF * earlyBellProjF = earlyBellProjF := by
    ext ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩
    simp only [Matrix.mul_apply, earlyBellProjF, Matrix.of_apply]
    by_cases hc : f1 = f2 ∧ f1' = f2' ∧ d1 = d1' ∧ d2 = d2'
    · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : Fin 2 × Fin 2,
          (∑ y : Fin 2 × Fin 2,
            (if f1 = f1 ∧ x.1 = y.1 ∧ d1 = x.2 ∧ d2 = y.2 then (2 : ℂ)⁻¹ else 0) *
            (if x.1 = y.1 ∧ f1' = f1' ∧ x.2 = d1 ∧ y.2 = d2 then (2 : ℂ)⁻¹ else 0)) =
          if x.2 = d1 then (4 : ℂ)⁻¹ else 0 := by
        intro ⟨fx, dx⟩
        rw [Finset.sum_eq_single (fx, d2)]
        · by_cases hdx : dx = d1
          · subst hdx; simp; norm_num
          · simp [hdx, Ne.symm hdx]
        · intro ⟨fy, dy⟩ _ hne
          by_cases h1 : fx = fy ∧ d2 = dy
          · exfalso; apply hne; exact Prod.ext h1.1.symm h1.2.symm
          · have hnot : ¬ (f1 = f1 ∧ fx = fy ∧ d1 = dx ∧ d2 = dy) := fun ⟨_, a, _, b⟩ => h1 ⟨a, b⟩
            rw [if_neg hnot, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      trans (∑ x : Fin 2 × Fin 2, if x.2 = d1 then (4 : ℂ)⁻¹ else 0)
      · exact Finset.sum_congr rfl fun ⟨fx, dx⟩ _ => hterm (fx, dx)
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two]
      norm_num
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ⟨⟨fx, dx⟩, ⟨fy, dy⟩⟩ _ => ?_
      by_cases hL : f1 = f2 ∧ fx = fy ∧ d1 = dx ∧ d2 = dy
      · have hR : ¬ (fx = fy ∧ f1' = f2' ∧ dx = d1' ∧ dy = d2') := fun ⟨_, b, c, d⟩ =>
          hc ⟨hL.1, b, hL.2.2.1.trans c, hL.2.2.2.trans d⟩
        rw [if_neg hR, mul_zero]
      · rw [if_neg hL, zero_mul]
  have hDp : earlyBellProjD * earlyBellProjD = earlyBellProjD := by
    ext ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩
    simp only [Matrix.mul_apply, earlyBellProjD, Matrix.of_apply]
    by_cases hc : d1 = d2 ∧ d1' = d2' ∧ f1 = f1' ∧ f2 = f2'
    · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : Fin 2 × Fin 2,
          (∑ y : Fin 2 × Fin 2,
            (if d1 = d1 ∧ x.2 = y.2 ∧ f1 = x.1 ∧ f2 = y.1 then (2 : ℂ)⁻¹ else 0) *
            (if x.2 = y.2 ∧ d1' = d1' ∧ x.1 = f1 ∧ y.1 = f2 then (2 : ℂ)⁻¹ else 0)) =
          if x.1 = f1 then (4 : ℂ)⁻¹ else 0 := by
        intro ⟨fx, dx⟩
        rw [Finset.sum_eq_single (f2, dx)]
        · by_cases hfx : fx = f1
          · subst hfx; simp; norm_num
          · simp [hfx, Ne.symm hfx]
        · intro ⟨fy, dy⟩ _ hne
          by_cases h1 : dx = dy ∧ f2 = fy
          · exfalso; apply hne; exact Prod.ext h1.2.symm h1.1.symm
          · have hnot : ¬ (d1 = d1 ∧ dx = dy ∧ f1 = fx ∧ f2 = fy) := fun ⟨_, a, _, b⟩ => h1 ⟨a, b⟩
            rw [if_neg hnot, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      trans (∑ x : Fin 2 × Fin 2, if x.1 = f1 then (4 : ℂ)⁻¹ else 0)
      · exact Finset.sum_congr rfl fun ⟨fx, dx⟩ _ => hterm (fx, dx)
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two]
      norm_num
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ⟨⟨fx, dx⟩, ⟨fy, dy⟩⟩ _ => ?_
      by_cases hL : d1 = d2 ∧ dx = dy ∧ f1 = fx ∧ f2 = fy
      · have hR : ¬ (dx = dy ∧ d1' = d2' ∧ fx = f1' ∧ fy = f2') := fun ⟨_, b, c, d⟩ =>
          hc ⟨hL.1, b, hL.2.2.1.trans c, hL.2.2.2.trans d⟩
        rw [if_neg hR, mul_zero]
      · rw [if_neg hL, zero_mul]
  have hbell : ∀ p q : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix p q =
        if p.1 = p.2 ∧ q.1 = q.2 then (4 : ℂ)⁻¹ else 0 := by
    intro p q
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp [Evaporation.bellDensity, Density.pure, Matrix.vecMulVec_apply,
        Evaporation.bellKet, Evaporation.bellCoefficient_sq, hp, hq]
  have hFD : earlyBellProjF * earlyBellProjD = (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix := by
    ext ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩
    rw [hbell]
    simp only [Matrix.mul_apply, earlyBellProjF, earlyBellProjD, Matrix.of_apply]
    by_cases hc : (f1, d1) = (f2, d2) ∧ (f1', d1') = (f2', d2')
    · rcases hc with ⟨h1, h2⟩
      cases h1; cases h2
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single ((f1', d1), (f1', d1))]
      · simp; norm_num
      · intro ⟨⟨fx, dx⟩, ⟨fy, dy⟩⟩ _ hne
        by_cases hL : f1 = f1 ∧ fx = fy ∧ d1 = dx ∧ d1 = dy
        · have hR : ¬ (dx = dy ∧ d1' = d1' ∧ fx = f1' ∧ fy = f1') := fun ⟨_, _, c, _⟩ =>
            hne (by rcases hL with ⟨_, hxy, h1x, h1y⟩; subst hxy h1x h1y c; rfl)
          rw [if_neg hR, mul_zero]
        · rw [if_neg hL, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ⟨⟨fx, dx⟩, ⟨fy, dy⟩⟩ _ => ?_
      by_cases hL : f1 = f2 ∧ fx = fy ∧ d1 = dx ∧ d2 = dy
      · have hR : ¬ (dx = dy ∧ d1' = d2' ∧ fx = f1' ∧ fy = f2') := fun ⟨hdxy, hd', hfx, hfy⟩ =>
          hc ⟨Prod.ext hL.1 (hL.2.2.1.trans (hdxy.trans hL.2.2.2.symm)),
              Prod.ext (hfx.symm.trans (hL.2.1.trans hfy)) hd'⟩
        rw [if_neg hR, mul_zero]
      · rw [if_neg hL, zero_mul]
  have hDF : earlyBellProjD * earlyBellProjF = (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix := by
    ext ⟨⟨f1, d1⟩, ⟨f2, d2⟩⟩ ⟨⟨f1', d1'⟩, ⟨f2', d2'⟩⟩
    rw [hbell]
    simp only [Matrix.mul_apply, earlyBellProjF, earlyBellProjD, Matrix.of_apply]
    by_cases hc : (f1, d1) = (f2, d2) ∧ (f1', d1') = (f2', d2')
    · rcases hc with ⟨h1, h2⟩
      cases h1; cases h2
      rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single ((f1, d1'), (f1, d1'))]
      · simp; norm_num
      · intro ⟨⟨fx, dx⟩, ⟨fy, dy⟩⟩ _ hne
        by_cases hL : d1 = d1 ∧ dx = dy ∧ f1 = fx ∧ f1 = fy
        · have hR : ¬ (fx = fy ∧ f1' = f1' ∧ dx = d1' ∧ dy = d1') := fun ⟨_, _, c, _⟩ =>
            hne (by rcases hL with ⟨_, hxy, h1x, h1y⟩; subst hxy h1x h1y c; rfl)
          rw [if_neg hR, mul_zero]
        · rw [if_neg hL, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun ⟨⟨fx, dx⟩, ⟨fy, dy⟩⟩ _ => ?_
      by_cases hL : d1 = d2 ∧ dx = dy ∧ f1 = fx ∧ f2 = fy
      · have hR : ¬ (fx = fy ∧ f1' = f2' ∧ dx = d1' ∧ dy = d2') := fun ⟨hfxy, hf', hdx, hdy⟩ =>
          hc ⟨Prod.ext (hL.2.2.1.trans (hfxy.trans hL.2.2.2.symm)) hL.1,
              Prod.ext hf' (hdx.symm.trans (hL.2.1.trans hdy))⟩
        rw [if_neg hR, mul_zero]
      · rw [if_neg hL, zero_mul]
  exact ⟨hFs, hFp, hDs, hDp, hFD, hDF⟩

/-- Theorem 9 (`prop:terminal-field` (ii)–(iii), genuine operator union bound from individual `1/64`
calibrations to the joint `2/64` calibration AND BOTH exact surd decoder floors):
given a normalized state `ω` on `A`, commuting private-copy agreement projections `Q_F, Q_D`
(`Q_F * Q_D = ∑_{(s1, s2)} P_{(s1, s2)} * R_{(s1, s2)}`) with individual disagreement masses
`1 - (ω Q_F).re ≤ 1/64` and `1 - (ω Q_D).re ≤ 1/64`, and individual cut-4 early Bell overlaps
`63/64 ≤ Tr(earlyBellProjF * early4).re` and `63/64 ≤ Tr(earlyBellProjD * early4).re` against
the two concrete commuting single-pair Bell projectors (`earlyBellProjF * earlyBellProjD = Φ⁺_4`):
1. The operator union bound derives BOTH `m_{FD} ≤ 2/64` AND `62/64 ≤ terminalBellOverlap early4.matrix`
   (zero disguised hypotheses).
2. For EVERY reference-preserving normal decoder `D2` on `d = 2` (cut 3 `F` or cut 4 `D`) with
   `63/64 ≤ terminalBellOverlap early2.matrix` and `m_2 ≤ 1/64`, the half-trace error is at least
   `(31 - √63) / 64 > 1 / 3`.
3. For EVERY reference-preserving normal decoder `D4` on `d = 4` (cut 4 joint `(F, D)`) fed the
   derived union-bound calibration `62/64 ≤ f_4^{FD}` and `m_{FD} ≤ 2/64`, the half-trace error is
   at least `(45 - √93) / 64 > 1 / 2`. -/
theorem terminal_union_bound_and_joint_decoder_floors
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : A →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    -- Joint d = 4 commuting agreement projections Q_F, Q_D
    (Q_F Q_D : A)
    (hQFs : star Q_F = Q_F) (hQFp : Q_F * Q_F = Q_F)
    (hQDs : star Q_D = Q_D) (hQDp : Q_D * Q_D = Q_D)
    (hQcomm : Commute Q_F Q_D)
    (hmF : 1 - (ω Q_F).re ≤ 1 / 64) (hmD : 1 - (ω Q_D).re ≤ 1 / 64)
    -- Single-copy d = 2 decoder & early state
    (P2 R2 : Fin 2 → A)
    (hP2s : ∀ s, star (P2 s) = P2 s) (hP2p : ∀ s, P2 s * P2 s = P2 s)
    (hP2sum : ∑ s, P2 s = 1)
    (D2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₚ[ℂ] A)
    (hD2 : D2 1 = 1)
    (hD2comm : ∀ s X, Commute (P2 s) (D2 X))
    (hD2ref : ∀ a, D2 (terminalRefEffect a) = R2 a)
    (early2 : Density (Fin 2 × Fin 2))
    (hf2 : 63 / 64 ≤ terminalBellOverlap early2.matrix)
    (hm2 : privateCopyMismatch (terminalPrivateReferenceMass ω R2 P2) ≤ 1 / 64)
    -- Joint d = 4 private-copy family P4, R4 with ∑ P4_s R4_s = Q_F * Q_D
    (P4 R4 : (Fin 2 × Fin 2) → A)
    (hP4s : ∀ s, star (P4 s) = P4 s) (hP4p : ∀ s, P4 s * P4 s = P4 s)
    (hP4sum : ∑ s, P4 s = 1)
    (hQ_eq : (∑ s : Fin 2 × Fin 2, P4 s * R4 s) = Q_F * Q_D)
    (D4 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ →ₚ[ℂ] A)
    (hD4 : D4 1 = 1)
    (hD4comm : ∀ s X, Commute (P4 s) (D4 X))
    (hD4ref : ∀ a, D4 (terminalRefEffect a) = R4 a)
    (early4 : Density ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)))
    -- Genuine individual single-pair early Bell overlaps on early4
    (hEarly4_F : 63 / 64 ≤ (Matrix.trace (earlyBellProjF * early4.matrix)).re)
    (hEarly4_D : 63 / 64 ≤ (Matrix.trace (earlyBellProjD * early4.matrix)).re) :
    -- 1. Derived union bounds on joint mismatch and joint early Bell overlap
    (privateCopyMismatch (terminalPrivateReferenceMass ω R4 P4) ≤ 2 / 64 ∧
     62 / 64 ≤ terminalBellOverlap early4.matrix) ∧
    -- 2. Exact d = 2 surd decoder floor > 1/3
    ((31 - Real.sqrt 63) / 64 ≤
      traceNorm (early2.matrix - (terminalDecodedState ω hω D2 hD2).matrix) / 2 ∧
     1 / 3 < traceNorm (early2.matrix - (terminalDecodedState ω hω D2 hD2).matrix) / 2) ∧
    -- 3. Exact d = 4 surd decoder floor > 1/2
    ((45 - Real.sqrt 93) / 64 ≤
      traceNorm (early4.matrix - (terminalDecodedState ω hω D4 hD4).matrix) / 2 ∧
     1 / 2 < traceNorm (early4.matrix - (terminalDecodedState ω hω D4 hD4).matrix) / 2) := by
  -- Joint mismatch union bound via Theorem 6
  have hQ_union := (terminal_compensated_idle_joint_bell_control ω hω Q_F Q_D
    hQFs hQFp hQDs hQDp hQcomm (1 / 64) (by linarith) (by linarith)).2
  have hm4_eq : privateCopyMismatch (terminalPrivateReferenceMass ω R4 P4) =
      1 - (ω (Q_F * Q_D)).re := by
    unfold privateCopyMismatch terminalPrivateReferenceMass
    have hdiag : (∑ s : Fin 2 × Fin 2, (ω (P4 s * R4 s)).re) = (ω (Q_F * Q_D)).re := by
      rw [← Complex.re_sum, ← map_sum, hQ_eq]
    have hR4 : ∑ a : Fin 2 × Fin 2, R4 a = 1 := by
      simp_rw [← hD4ref]
      rw [← map_sum]
      have htot : (∑ a : Fin 2 × Fin 2, terminalRefEffect a) = 1 := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        simp only [Matrix.sum_apply, terminalRefEffect, Matrix.single_apply, Matrix.one_apply]
        by_cases h : (i1, i2) = (j1, j2)
        · rw [if_pos h]
          cases h
          rw [Finset.sum_eq_single i2]
          · rw [Finset.sum_eq_single i1]
            · simp
            · intro b _ hb; simp [hb]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ => by simp [ha]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [if_neg h]
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
            rw [if_neg]
            intro h'
            exact h (h'.1.symm.trans h'.2)
      rw [htot, hD4]
    have htot1 : (∑ s : Fin 2 × Fin 2, ∑ a : Fin 2 × Fin 2, (ω (P4 s * R4 a)).re) = 1 := by
      simp_rw [← Complex.re_sum, ← map_sum, ← Finset.mul_sum, hR4, mul_one, hP4sum, hω, Complex.one_re]
    have hsplit : ∀ s : Fin 2 × Fin 2,
        (∑ a ∈ Finset.univ.erase s, (ω (P4 s * R4 a)).re) + (ω (P4 s * R4 s)).re =
          ∑ a : Fin 2 × Fin 2, (ω (P4 s * R4 a)).re := fun s =>
      Finset.sum_erase_add Finset.univ (fun a => (ω (P4 s * R4 a)).re) (Finset.mem_univ s)
    have hsum_all := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hsplit s
    rw [Finset.sum_add_distrib, hdiag, htot1] at hsum_all
    linarith
  have hm4_le : privateCopyMismatch (terminalPrivateReferenceMass ω R4 P4) ≤ 2 / 64 := by
    rw [hm4_eq]; linarith
  -- Joint early Bell union bound derived genuinely from earlyBellProjF and earlyBellProjD!
  have hf4 : 62 / 64 ≤ terminalBellOverlap early4.matrix := by
    obtain ⟨hFs, hFp, hDs, hDp, hFD, hDF⟩ := earlyBellProj_props
    set M := (1 - earlyBellProjF) * (1 - earlyBellProjD)
    have hM_psd : M.PosSemidef := by
      have hcomm1 : (1 - earlyBellProjF) * (1 - earlyBellProjD) =
          (1 - earlyBellProjD) * (1 - earlyBellProjF) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hFD, hDF]
        abel
      have h1F_h : (1 - earlyBellProjF)ᴴ = 1 - earlyBellProjF := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hFs]
      have h1D_h : (1 - earlyBellProjD)ᴴ = 1 - earlyBellProjD := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hDs]
      have h1F_p : (1 - earlyBellProjF) * (1 - earlyBellProjF) = 1 - earlyBellProjF := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hFp]; abel
      have h1D_p : (1 - earlyBellProjD) * (1 - earlyBellProjD) = 1 - earlyBellProjD := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hDp]; abel
      have hM_sq : Mᴴ * M = M := by
        dsimp [M]
        rw [Matrix.conjTranspose_mul, h1F_h, h1D_h]
        calc (1 - earlyBellProjD) * (1 - earlyBellProjF) * ((1 - earlyBellProjF) * (1 - earlyBellProjD))
            = (1 - earlyBellProjD) * ((1 - earlyBellProjF) * (1 - earlyBellProjF)) * (1 - earlyBellProjD) := by
                simp only [Matrix.mul_assoc]
          _ = (1 - earlyBellProjD) * (1 - earlyBellProjF) * (1 - earlyBellProjD) := by rw [h1F_p]
          _ = (1 - earlyBellProjF) * (1 - earlyBellProjD) * (1 - earlyBellProjD) := by rw [hcomm1]
          _ = (1 - earlyBellProjF) * ((1 - earlyBellProjD) * (1 - earlyBellProjD)) := by
                simp only [Matrix.mul_assoc]
          _ = (1 - earlyBellProjF) * (1 - earlyBellProjD) := by rw [h1D_p]
      rw [← hM_sq]
      exact Matrix.posSemidef_conjTranspose_mul_self M
    have htr_nn : 0 ≤ (Matrix.trace (M * early4.matrix)).re := by
      set S := CFC.sqrt early4.matrix
      have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg early4.matrix)).isHermitian.eq
      have hSS : S * Sᴴ = early4.matrix := by
        rw [hSh]; exact CFC.sqrt_mul_sqrt_self early4.matrix (Matrix.nonneg_iff_posSemidef.mpr early4.positive)
      rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm (M * S) Sᴴ, ← Matrix.mul_assoc]
      have hconj_psd : (Sᴴ * M * S).PosSemidef := hM_psd.conjTranspose_mul_mul_same S
      exact (RCLike.nonneg_iff.mp hconj_psd.trace_nonneg).1
    have hM_expand : M = 1 - earlyBellProjF - earlyBellProjD + (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix := by
      dsimp [M]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hFD]
      abel
    rw [hM_expand] at htr_nn
    have htr_rew : (Matrix.trace ((1 - earlyBellProjF - earlyBellProjD +
        (Evaporation.bellDensity (Fin 2 × Fin 2)).matrix) * early4.matrix)).re =
        1 - (Matrix.trace (earlyBellProjF * early4.matrix)).re -
          (Matrix.trace (earlyBellProjD * early4.matrix)).re + terminalBellOverlap early4.matrix := by
      rw [Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Complex.add_re, Complex.sub_re, Complex.sub_re, early4.trace_one, Complex.one_re]
      rfl
    rw [htr_rew] at htr_nn
    linarith
  have hfloors2 := (terminal_reference_preserving_decoder_floors ω hω D2 hD2 P2 R2
    hP2s hP2p hP2sum hD2comm hD2ref early2).1 (by decide) hf2 hm2
  have hfloors4 := (terminal_reference_preserving_decoder_floors ω hω D4 hD4 P4 R4
    hP4s hP4p hP4sum hD4comm hD4ref early4).2 (by decide) hf4 hm4_le
  exact ⟨⟨hm4_le, hf4⟩, hfloors2, hfloors4⟩

/-- Theorem 10 (`prop:terminal-field`, exact sharpness of the `d`-dimensional private-copy Bell bound
`app_e.tex:275`):
for EVERY dimension `d ≥ 2` (`I = Fin d`) and EVERY disagreement mass `m ∈ [0, 1]`, the explicit
equal-weight pure-block witness
`σ^(s) = (1/d) |ψ_s⟩⟨ψ_s|` with `|ψ_s⟩ = √(1 - m)|s, s⟩ + √(m / (d - 1)) ∑_{a ≠ s} |a, a⟩`
is positive semidefinite with reference marginals `q(s, s) = (1 - m)/d`, `q(s, a) = m/(d(d - 1))`
(`a ≠ s`), total disagreement mass `m`, and attains the `d`-dimensional bound
`(1 / d) * (1 + (d - 2) * m + 2 * √((d - 1) * m * (1 - m)))` with EXACT EQUALITY. -/
theorem terminal_private_copy_bound_sharp {d : ℕ} [NeZero d] (hd : 2 ≤ d) (m : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    let ψ (s : Fin d) : (Fin d × Fin d) → ℂ := fun p =>
      if p.1 = p.2 then
        if p.1 = s then ((Real.sqrt (1 - m) : ℝ) : ℂ)
        else ((Real.sqrt (m / ((d : ℝ) - 1)) : ℝ) : ℂ)
      else 0
    let σ (s : Fin d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
      ((1 / (d : ℝ) : ℝ) : ℂ) • Matrix.vecMulVec (ψ s) (star (ψ s))
    (∀ s : Fin d, (σ s).PosSemidef) ∧
    (∑ s : Fin d, ∑ a : Fin d, (∑ b : Fin d, σ s (b, a) (b, a)).re) = 1 ∧
    (∑ s : Fin d, ∑ a : Fin d, if a ≠ s then (∑ b : Fin d, σ s (b, a) (b, a)).re else 0) = m ∧
    terminalBellOverlap (∑ s : Fin d, σ s) =
      (1 + ((d : ℝ) - 2) * m + 2 * Real.sqrt (((d : ℝ) - 1) * m * (1 - m))) / (d : ℝ) := by
  intro ψ σ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1m_nn : 0 ≤ 1 - m := sub_nonneg.mpr hm1
  have hmd1_nn : 0 ≤ m / ((d : ℝ) - 1) := div_nonneg hm0 hd1_pos.le
  have hpsd : ∀ s : Fin d, (σ s).PosSemidef := fun s =>
    (Matrix.posSemidef_vecMulVec_self_star (ψ s)).smul
      (Complex.nonneg_iff.mpr ⟨div_nonneg zero_le_one hd_pos.le, rfl⟩ : (0 : ℂ) ≤ ((1 / (d : ℝ) : ℝ) : ℂ))
  have hdiag : ∀ s a : Fin d,
      (∑ b : Fin d, σ s (b, a) (b, a)).re =
        if a = s then (1 - m) / (d : ℝ) else m / ((d : ℝ) * ((d : ℝ) - 1)) := by
    intro s a
    rw [Finset.sum_eq_single a]
    · dsimp [σ, ψ, Matrix.vecMulVec_apply]
      by_cases has : a = s
      · simp only [has, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im]
        rw [Real.mul_self_sqrt h1m_nn]; ring
      · simp only [has, ↓reduceIte, Complex.ofReal_re, Complex.ofReal_im]
        rw [Real.mul_self_sqrt hmd1_nn]
        field_simp [hd_pos.ne', hd1_pos.ne']; ring
    · intro b _ hb
      dsimp [σ, ψ, Matrix.vecMulVec_apply]
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcard_ne : ∀ s : Fin d,
      ((Finset.univ.filter (fun a : Fin d => a ≠ s)).card : ℝ) = (d : ℝ) - 1 := by
    intro s
    have hfilt : Finset.univ.filter (fun a : Fin d => a ≠ s) = Finset.univ.erase s := by
      ext a; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ d := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  have htot_s : ∀ s : Fin d,
      (∑ a : Fin d, (∑ b : Fin d, σ s (b, a) (b, a)).re) = 1 / (d : ℝ) := by
    intro s
    simp_rw [hdiag s]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), if_pos rfl]
    have hrest : (∑ a ∈ Finset.univ.erase s,
        if a = s then (1 - m) / (d : ℝ) else m / ((d : ℝ) * ((d : ℝ) - 1))) =
        m / (d : ℝ) := by
      have hpt : ∀ a ∈ Finset.univ.erase s,
          (if a = s then (1 - m) / (d : ℝ) else m / ((d : ℝ) * ((d : ℝ) - 1))) =
            m / ((d : ℝ) * ((d : ℝ) - 1)) := fun a ha => if_neg (Finset.ne_of_mem_erase ha)
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [h1]
      field_simp [hd_pos.ne', hd1_pos.ne']
    rw [hrest]; ring
  have htot : (∑ s : Fin d, ∑ a : Fin d, (∑ b : Fin d, σ s (b, a) (b, a)).re) = 1 := by
    simp_rw [htot_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  have hm_eq : (∑ s : Fin d, ∑ a : Fin d,
      if a ≠ s then (∑ b : Fin d, σ s (b, a) (b, a)).re else 0) = m := by
    have hs_eq : ∀ s : Fin d,
        (∑ a : Fin d, if a ≠ s then (∑ b : Fin d, σ s (b, a) (b, a)).re else 0) = m / (d : ℝ) := by
      intro s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), if_neg (not_not.mpr rfl), zero_add]
      have hpt : ∀ a ∈ Finset.univ.erase s,
          (if a ≠ s then (∑ b : Fin d, σ s (b, a) (b, a)).re else 0) =
            m / ((d : ℝ) * ((d : ℝ) - 1)) := fun a ha => by
        have hne := Finset.ne_of_mem_erase ha
        rw [if_pos hne, hdiag s a, if_neg hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [h1]
      field_simp [hd_pos.ne', hd1_pos.ne']
    simp_rw [hs_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  have hov : terminalBellOverlap (∑ s : Fin d, σ s) =
      (1 + ((d : ℝ) - 2) * m + 2 * Real.sqrt (((d : ℝ) - 1) * m * (1 - m))) / (d : ℝ) := by
    have hbell_eq : ∀ S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        terminalBellOverlap S = (∑ a : Fin d, ∑ b : Fin d, (S (a, a) (b, b)).re) / (d : ℝ) := by
      intro S
      have hb (i j : Fin d × Fin d) : (Evaporation.bellDensity (Fin d)).matrix i j =
          if i.1 = i.2 ∧ j.1 = j.2 then (d : ℂ)⁻¹ else 0 := by
        by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
          simp [Evaporation.bellDensity, Density.pure, Matrix.vecMulVec_apply,
            Evaporation.bellKet, Evaporation.bellCoefficient_sq, hi, hj]
      unfold terminalBellOverlap
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, hb, Fintype.sum_prod_type]
      simp [ite_mul, apply_ite, ite_and, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
        ← Finset.mul_sum, div_eq_inv_mul, Finset.sum_comm (f := fun i j : Fin d => (S (i, i) (j, j)).re)]
    rw [hbell_eq]
    have hsum_aa : (∑ a : Fin d, ∑ b : Fin d, ((∑ s : Fin d, σ s) (a, a) (b, b)).re) =
        (Real.sqrt (1 - m) + ((d : ℝ) - 1) * Real.sqrt (m / ((d : ℝ) - 1))) ^ 2 := by
      simp only [Matrix.sum_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ s : Fin d,
          (∑ a : Fin d, ∑ b : Fin d, (σ s (a, a) (b, b)).re) =
            (1 / (d : ℝ)) * (Real.sqrt (1 - m) + ((d : ℝ) - 1) * Real.sqrt (m / ((d : ℝ) - 1))) ^ 2 := by
        intro s
        let c (a : Fin d) : ℝ := if a = s then Real.sqrt (1 - m) else Real.sqrt (m / ((d : ℝ) - 1))
        have hpt : ∀ a b : Fin d, (σ s (a, a) (b, b)).re = (1 / (d : ℝ)) * (c a * c b) := by
          intro a b
          dsimp [σ, ψ, c, Matrix.vecMulVec_apply]
          by_cases ha : a = s <;> by_cases hb : b = s <;>
            simp [ha, hb]
        simp_rw [hpt, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_mul, ← sq]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        dsimp [c]
        rw [if_pos rfl]
        congr 1
        have hrest : ∀ a ∈ Finset.univ.erase s,
            (if a = s then Real.sqrt (1 - m) else Real.sqrt (m / ((d : ℝ) - 1))) =
              Real.sqrt (m / ((d : ℝ) - 1)) := fun a ha => if_neg (Finset.ne_of_mem_erase ha)
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
        have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [h1]
      have hswap2 : (∑ a : Fin d, ∑ b : Fin d, ∑ s : Fin d, (σ s (a, a) (b, b)).re) =
          ∑ s : Fin d, ∑ a : Fin d, ∑ b : Fin d, (σ s (a, a) (b, b)).re := by
        calc (∑ a : Fin d, ∑ b : Fin d, ∑ s : Fin d, (σ s (a, a) (b, b)).re)
            = ∑ a : Fin d, ∑ s : Fin d, ∑ b : Fin d, (σ s (a, a) (b, b)).re :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ s : Fin d, ∑ a : Fin d, ∑ b : Fin d, (σ s (a, a) (b, b)).re := Finset.sum_comm
      rw [← Finset.sum_comm, hswap2]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']
    rw [hsum_aa]
    have hexpand : (Real.sqrt (1 - m) + ((d : ℝ) - 1) * Real.sqrt (m / ((d : ℝ) - 1))) ^ 2 =
        1 + ((d : ℝ) - 2) * m + 2 * Real.sqrt (((d : ℝ) - 1) * m * (1 - m)) := by
      have h1 : Real.sqrt (1 - m) ^ 2 = 1 - m := Real.sq_sqrt h1m_nn
      have h2 : (((d : ℝ) - 1) * Real.sqrt (m / ((d : ℝ) - 1))) ^ 2 = ((d : ℝ) - 1) * m := by
        rw [mul_pow, Real.sq_sqrt hmd1_nn]
        field_simp [hd1_pos.ne']
      have h3 : ((d : ℝ) - 1) * Real.sqrt (m / ((d : ℝ) - 1)) * Real.sqrt (1 - m) =
          Real.sqrt (((d : ℝ) - 1) * m * (1 - m)) := by
        have hsqrt_d1 : ((d : ℝ) - 1) = Real.sqrt (((d : ℝ) - 1) ^ 2) :=
          (Real.sqrt_sq hd1_pos.le).symm
        calc ((d : ℝ) - 1) * Real.sqrt (m / ((d : ℝ) - 1)) * Real.sqrt (1 - m)
            = Real.sqrt (((d : ℝ) - 1) ^ 2) * Real.sqrt (m / ((d : ℝ) - 1)) * Real.sqrt (1 - m) := by
                rw [← hsqrt_d1]
          _ = Real.sqrt (((d : ℝ) - 1) ^ 2 * (m / ((d : ℝ) - 1))) * Real.sqrt (1 - m) := by
                rw [← Real.sqrt_mul (sq_nonneg _)]
          _ = Real.sqrt (((d : ℝ) - 1) ^ 2 * (m / ((d : ℝ) - 1)) * (1 - m)) := by
                rw [← Real.sqrt_mul (mul_nonneg (sq_nonneg _) hmd1_nn)]
          _ = Real.sqrt (((d : ℝ) - 1) * m * (1 - m)) := by
                congr 1; field_simp [hd1_pos.ne']
      rw [add_sq, h1, h2]
      linarith [h3]
    rw [hexpand]
  exact ⟨hpsd, htot, hm_eq, hov⟩

/-- Theorem 11 (`prop:terminal-field` (i)–(iii) master bundle):
genuinely bundles all five documented components of `prop:terminal-field` (i)–(iii) in one public
declaration, matching its docstring 1-to-1:
1. Gentle spectator vacuum projection bound `(1/2) ∑_c ‖ρ_c - Tr_Spec(ρ_c) ⊗ |s_0⟩⟨s_0|‖_1 ≤ √η + η/2`;
2. Exact `1/2` GHZ separable ceiling for ALL finite separable mixtures across `F | Bf` and all `(x, z)`;
3. Compensated-idle `1 - 2 e_tot` C*-algebraic joint Bell control for commuting projections;
4. Detached private-copy completeness and commutation in `I → A_down` (`ℓ^∞(I) ⊗ A_down`);
5. Exact normalized sharpness witnesses at `d = 2` (unit total trace `1`, exact disagreement mass
   `m = 1/64`, overlap `(32 + √63)/64`) AND `d = 4` (unit total trace `1`, exact disagreement mass
   `m = 2/64`, overlap `(17 + √93)/64`). -/
theorem terminal_field_master_return :
    -- 1. Gentle spectator vacuum projection bound
    (∀ {C B Spec : Type} [Fintype C] [Fintype B] [DecidableEq B] [Fintype Spec] [DecidableEq Spec]
       (s0 : Spec) (ρ : C → Matrix (B × Spec) (B × Spec) ℂ) (η : ℝ),
       (∀ c, (ρ c).PosSemidef) → (∑ c : C, (ρ c).trace.re) = 1 →
       1 - (∑ c : C, ∑ b : B, (ρ c (b, s0) (b, s0)).re) ≤ η →
       (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ c - partialTraceSpec (ρ c) ⊗ₖ vacProj s0) ≤
         Real.sqrt η + η / 2) ∧
    -- 2. Exact GHZ separable ceiling 1/2 for all (x, z) and all finite separable mixtures
    (∀ x z : Bool, ∀ {K : Type} [Fintype K] (w : K → ℝ) (u : K → Bool → ℂ) (v : K → Bool × Bool → ℂ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ i, (∑ a : Bool, ‖u i a‖ ^ 2) = 1) →
      (∀ i, (∑ b : Bool × Bool, ‖v i b‖ ^ 2) = 1) →
      (∑ i : K, w i * ‖∑ p : Bool × (Bool × Bool), star (u i p.1 * v i p.2) * ghzVec x z p‖ ^ 2) ≤ 1 / 2) ∧
    -- 3. Compensated-idle 1 - 2 e_tot C*-algebraic control
    (∀ {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
       (ω : A →ₚ[ℂ] ℂ) (_hω : ω 1 = 1) (P_F P_D : A),
       star P_F = P_F → P_F * P_F = P_F → star P_D = P_D → P_D * P_D = P_D →
       Commute P_F P_D → ∀ e_tot : ℝ,
       1 - e_tot ≤ (ω P_F).re → 1 - e_tot ≤ (ω P_D).re →
       1 - 2 * e_tot ≤ (ω (P_F * P_D)).re) ∧
    -- 4. Detached private-copy completeness & commutation in I → A_down
    (∀ {I A_down : Type} [Fintype I] [DecidableEq I] [CStarAlgebra A_down],
       (∑ s : I, detachedPrivateProj (A_down := A_down) s) = 1 ∧
       ∀ (s : I) (X : A_down),
         Commute (detachedPrivateProj (A_down := A_down) s) (downstreamLift (I := I) X)) ∧
    -- 5. Exact normalized sharpness at d = 2 (m = 1/64) and d = 4 (m = 2/64) with unit trace & exact mismatch
    (∃ (σ2 : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (∀ s, (σ2 s).PosSemidef) ∧
      (∑ s : Fin 2, ∑ a : Fin 2, (∑ b : Fin 2, σ2 s (b, a) (b, a)).re) = 1 ∧
      (∑ s : Fin 2, ∑ a : Fin 2, if a ≠ s then (∑ b : Fin 2, σ2 s (b, a) (b, a)).re else 0) = 1 / 64 ∧
      terminalBellOverlap (∑ s, σ2 s) = (32 + Real.sqrt 63) / 64) ∧
    (∃ (σ4 : Fin 4 → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ),
      (∀ s, (σ4 s).PosSemidef) ∧
      (∑ s : Fin 4, ∑ a : Fin 4, (∑ b : Fin 4, σ4 s (b, a) (b, a)).re) = 1 ∧
      (∑ s : Fin 4, ∑ a : Fin 4, if a ≠ s then (∑ b : Fin 4, σ4 s (b, a) (b, a)).re else 0) = 2 / 64 ∧
      terminalBellOverlap (∑ s, σ4 s) = (17 + Real.sqrt 93) / 64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C B Spec _ _ _ _ _ s0 ρ η hpsd htr hvac
    exact terminal_gentle_spectator_projection_cq_bound s0 ρ η hpsd htr hvac
  · intro x z K _ w u v hw hwsum hu hv
    exact (terminal_ghz_separable_ceiling.{0} x z).2.2 w u v hw hwsum hu hv
  · intro A _ _ _ ω hω P_F P_D hFs hFp hDs hDp hcomm e_tot hF hD
    exact (terminal_compensated_idle_joint_bell_control ω hω P_F P_D
      hFs hFp hDs hDp hcomm e_tot hF hD).2
  · intro I A_down _ _ _
    have hdet := terminal_detached_private_copy_commutation (I := I) (A_down := A_down)
    exact ⟨hdet.2.2.2.1, hdet.2.2.2.2⟩
  · have h2 := terminal_private_copy_bound_sharp (d := 2) (by omega) (1 / 64) (by norm_num) (by norm_num)
    refine ⟨_, h2.1, h2.2.1, h2.2.2.1, ?_⟩
    rw [h2.2.2.2]
    norm_num only
    have hsq : Real.sqrt (63 / 4096) = Real.sqrt 63 / 64 := by
      rw [show (63 / 4096 : ℝ) = 63 / 64 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring
  · have h4 := terminal_private_copy_bound_sharp (d := 4) (by omega) (2 / 64) (by norm_num) (by norm_num)
    refine ⟨_, h4.1, h4.2.1, h4.2.2.1, ?_⟩
    rw [h4.2.2.2]
    norm_num only
    have hsq : Real.sqrt (93 / 1024) = Real.sqrt 93 / 32 := by
      rw [show (93 / 1024 : ℝ) = 93 / 32 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring

#print axioms terminal_gentle_spectator_projection_cq_bound
#print axioms terminal_full_catalogue_cq_ledger_and_spectator_cap
#print axioms terminal_cq_effect_expectation_bound
#print axioms terminal_ghz_separable_ceiling
#print axioms terminal_five_operational_witnesses_return
#print axioms terminal_compensated_idle_joint_bell_control
#print axioms terminal_guarded_pullback_invariance
#print axioms terminal_detached_private_copy_commutation
#print axioms terminal_union_bound_and_joint_decoder_floors
#print axioms terminal_private_copy_bound_sharp
#print axioms terminal_field_master_return

end SixBirdsBH.Access.TerminalField
