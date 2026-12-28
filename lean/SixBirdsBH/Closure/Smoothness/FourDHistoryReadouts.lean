import SixBirdsBH.Access.TerminalFieldPreservation
import SixBirdsBH.Access.MonogamyMarginals
import SixBirdsBH.Closure.Smoothness.FilteredPortSource
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Logic.Relation

/-!
# Four-Dimensional History Readouts, Prior-Measurement Control, Ordered Prefixes,
Compact-Reader / Umegaki Entropies, Tied Exponents, and 11-Stage Choice DAG
(`thm:bell`, `prop:priorread`, `prop:prefix`, `thm:entropy`, `K10`–`K14`, Appendix C)

Public Lean mechanization of the algebraic, operator-theoretic, spectral-entropy,
asymptotic, and dependency-order core of Section 4 (`paper/manuscript/sections/s04.tex:359-539`),
Appendix C (`paper/manuscript/appendices/app_c.tex:35-98, 122-137`), and constants
`K10`, `K11`, `K12`, `K13`, `K14` (`app_k_table.tex:106, 118-124`).

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **`thm:bell` (`K10`) — Completed early Bell rational floor, `0.21M` proper-time scaling, and
   non-entanglement-witness scope control (`fourD_early_bell_k10_and_proper_time`):**
   - Exact rational margin `1199/1620 - 7/250 - 33/64000 = 147559/207360`, exceeding `7/10` by
     `2407/207360 > 0`;
   - Given any normalized density `ρ : Density I`, any effect `0 ≤ E_yes ≤ 1`, and the supplied
     all-trial comparison inequality `1199/1620 - e_cap - e_impl < Tr(E_yes ρ)` with
     `e_cap ≤ 7/250` and `e_impl ≤ 33/64000`, returns `7/10 < 147559/207360 < Tr(E_yes ρ) ≤ 1`;
   - Proper-time dilation `M * τ_norm < (21/100) * M` for every `M > 0` and `τ_norm < 21/100`;
   - Non-entanglement-witness control (`s04.tex:373-377`): for a general YES effect, the separable
     product state `|00⟩` with `E = I` gives YES `1 > 7/10` while its literal ideal `Φ⁺` overlap
     is `1/2`, certifying that a raw YES rate `> 7/10` of an unconstrained instrument does not by
     itself witness entanglement (making no assertion about separable inputs to the designated
     apparatus).
2. **`prop:priorread` (`K12`) — Exact `16×16` ideal prior-measurement projection & arbitrary-reference
   `≤ 1/2` ceiling (`fourD_ideal_prior_z_read_projection_k12`):**
   - Explicitly constructs the `16×16` flag-plus-capture Bell effect `bellYesEffect16`
     (`|11⟩⟨11| ⊗ |Φ⁺⟩⟨Φ⁺|`) and its outer-`Z` registered pullback `priorZYesEffect16`;
   - Proves `I_16 - 2 • priorZYesEffect16` is Hermitian and idempotent (an orthogonal projection),
     hence PSD, yielding `0 ≤ Tr((I_R ⊗ priorZYesEffect16) ρ) ≤ 1/2` for EVERY finite untouched
     reference `R` and EVERY normalized state `ρ : Density (R × Fin 16)`;
   - Proves sharpness on `|11⟩ ⊗ |Φ⁺⟩`: YES probability is `1` before the prior `Z` read and `1/2`
     after it.
3. **Appendix C.5 finite-dimensional rectangular Kraus instance (`app_c.tex:122-137`) — General
   Kraus CPTP trace-norm contraction & imperfect serial Bell ceiling `≤ 1/2 + ε_Z + ε_B` wired
   directly to Theorem 2 (`fourD_imperfect_serial_bell_comparison`):**
   - Proves `traceNorm (∑_k K_k X K_kᴴ) ≤ traceNorm X` for EVERY finite (possibly rectangular)
     Kraus family `∑_k K_kᴴ K_k = 1`;
   - Instantiates directly on ANY normalized input `ρ : Density (R × Fin 16)` with two registered
     outer-`Z` blocks (`idealPriorZBlocks ρ`) and a common finite rectangular Kraus channel with
     Heisenberg YES pullback `I_R ⊗ bellYesEffect16`, discharging the ideal serial ceiling
     `YES_ii ≤ 1/2` directly from `fourD_ideal_prior_z_read_projection_k12` (zero unpaid ideal
     ceiling assumption) and proving `YES_phys_serial ≤ 1/2 + ε_Z + ε_B`. (General
     infinite-dimensional / arbitrary complete outcome-family representation of Appendix C.5
     remains in the written analysis.)
4. **`prop:prefix` (1) (`K11`) — Exact bare prefix purity margins & floored base-2 Rényi-2
   ordering (`fourD_ordered_prefix_purities_and_floored_entropy_k11`):**
   - Proves `(8/9 - 13/200)² - (1/128 + 2/1024) = 17341187/25920000 > 2/3` (`+61187/25920000`) and
     `((8/9 + 13/200)² + (1 - 8/9 - 13/200)²)/2 + (1/128 + 2/1024) = 12073037/25920000 < 15/32`
     (`-76963/25920000`);
   - For ANY densities `ρ_early, ρ_late` meeting those margins, proves exact floored base-2 Rényi-2
     ordering `⌊-log_2 P_early⌋ = 0 < 1 ≤ ⌊-log_2 P_late⌋`.
5. **`prop:prefix` (2) (`thm:history` item 7) — Isometric protected retrieval keeping references
   and complements intact (`fourD_protected_isometric_retrieval_with_refs`):**
   - For any finite protected-path isometry `V` (`Vᴴ V = 1`) tensored with `I_{Ref×Comp}`, proves
     exact inversion `(I ⊗ Vᴴ)((I ⊗ V) ρ (I ⊗ V)ᴴ)(I ⊗ V) = ρ`, exact trace-norm isometry, exact
     preservation of the reduced `(Ref × Comp)` marginal, and exact preservation of every readout.
6. **`thm:entropy` (1)–(3) — Symplectic Weyl generator pullback, natural-log `S_vN ≥ S_2`
   compact-reader lower bound, and finite-dimensional Umegaki relative entropy on its supported
   domain (`fourD_compact_reader_entropy_and_umegaki_relative_entropy`):**
   - Symplectic additive equivalence `W` (`σ_2(W u, W v) = σ_1(u, v)`) induces a Weyl CCR generator
     pullback with equal generator ranges `Set.range U_1 = Set.range U_2`;
   - Proves natural-log `renyi2EntropyNat ρ ≤ vnEntropyNat ρ` unconditionally and derives
     `c_* a_tr^{4γ - β} ≤ S_2(ρ_rd) ≤ S_vN(ρ_rd)` from the supplied purity ceiling
     `purity ρ_rd ≤ exp(-c_* a_tr^{4γ - β})`;
   - Defines finite-dimensional Umegaki relative entropy `umegakiRelEntropy ρ σ` via the doubly
     stochastic eigenbasis overlap matrix (scoped to its supported / positive-definite `σ` domain,
     since totalized `Real.log` returns `0` on orthogonal rank-one states where true relative
     entropy is `+∞`), proving exact self-vanishing `D(ρ_early ‖ ρ_early) = 0` (early restriction
     equality `ρ_train_early = ρ_comp_early` is a separate duty) and Klein's inequality
     `0 ≤ D(ρ_train ‖ ρ_comp)` for every faithful (positive-definite) `ρ_comp`. (Late Araki /
     Umegaki lower bounds are NOT echoed as a tautological hypothesis and remain open physical
     obligations.)
7. **`thm:entropy` (4) (`K13`, `app_c.tex:66-77`) — Tied exponents & `a_tr → 0^+` scalar
   asymptotics with wrong-sign control (`fourD_tied_exponents_k13_and_asymptotics`):**
   - Verifies `(β_tr, γ_tr) = (1/100, 9/4000)` obeys `0 < β_tr < 8/141`, `2β_tr/9 < γ_tr < β_tr/4`,
     `8/3 - 47 β_tr = 659/300 > 0`, and `4γ_tr - β_tr = -1/1000 < 0`;
   - Proves `a_tr^{659/300} → 0`, `M(a_tr) = √(8π / c_ε) a_tr^{-4/3} → +∞`,
     `c_* a_tr^{-1/1000} → +∞`, and `(1/2) c_4 a_tr^{-1/1000} → +∞` as `a_tr → 0^+`, plus the
     wrong-sign control `4γ - β > 0 ⇒ c a_tr^{4γ - β} → 0`.
8. **`app_c.tex:35-60, 97-98`, `thm:entropy` (5) (`K14`) — Exact 11-stage choice DAG (31 forward
   edges, 4 backward-edge cycle controls) & protected-reader `< 1/1024` spectator cap
   (`fourD_eleven_stage_choice_dag_and_spectator_k14`):**
   - Formalizes the exact 11 stages (`1, 2, 3, 4, 5, 6, 7a, 7b, 7c, 8, 9`) and 31 forward edges,
     proving strict topological rank monotonicity and acyclicity (`¬ TransGen stageEdge i i`),
     plus an explicit directed cycle witness for each of the 4 backward edges
     (`9→5, 7b→7a, 7c→7b, 8→7c`);
   - Composes with `TerminalFieldPreservation.terminal_full_catalogue_cq_ledger_and_spectator_cap`
     for the `K14` `< 1/1024` spectator allowance on the protected reader (given guarded block
     equality and the spectator occupation bound as distinct inputs).
9. **Master return (`four_d_history_readouts_master_return`):** bundles the separate finite readout,
   projection, finite-Kraus serial comparison, prefix-purity, protected retrieval, compact-reader /
   Umegaki entropy, scalar tied-exponent limits (which do not identify a common 4D physical family),
   11-stage DAG, and `K14` spectator returns (with the Weyl CCR generator pullback exported
   separately in Theorem 6).

**Remaining written-analysis inputs (external to this Lean module, matching `s04.tex`, `app_c.tex`):**
constructing the actual 4D matched-smooth spacetime metric and Hadamard forming state, deriving
the physical instrument error (`≤ 33/64000`), capture error (`≤ 7/250`), normalized handler clock
`< 21/100`, paired-cut bare prefix purity bounds (`K11`), compact type-I reader purity ceiling
`exp(-c_* a_tr^{4γ-β})`, infinite-dimensional von Neumann algebra Araki relative entropy lower
bound `(1/2) c_4 a_tr^{4γ-β}` on the late exterior / outgoing algebras, and non-vacuum spectator
occupation bound `k δ ≤ (1/1025)²` on the protected reader remain in the written analysis.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Access.TerminalField
open SixBirdsBH.Replica.Scrambling

namespace SixBirdsBH.Closure.Smoothness.FourDReadouts

attribute [local instance] Classical.propDecidable

/-! ### Shared spectral, norm, and trace helpers -/

/-- Helper: `((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2`. -/
private theorem inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_mul]
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hne]; linarith
  rw [h]; norm_num

/-- Helper: conjugate transpose of `I_R ⊗ M`. -/
private theorem one_kronecker_conjTranspose {R A B : Type*} [DecidableEq R]
    (M : Matrix A B ℂ) :
    ((1 : Matrix R R ℂ) ⊗ₖ M)ᴴ = (1 : Matrix R R ℂ) ⊗ₖ Mᴴ := by
  ext ⟨r1, b⟩ ⟨r2, a⟩
  by_cases h : r1 = r2
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [h, Ne.symm h, Matrix.conjTranspose_apply]

/-- Helper: Euclidean squared norm equals real part of `star u ⬝ᵥ u`. -/
private theorem euclid_norm_sq_eq_dot {A : Type*} [Fintype A] (u : A → ℂ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = (dotProduct (star u) u).re := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Helper: adjoint identity `star (M *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Mᴴ *ᵥ w)`. -/
private theorem dotProduct_star_mulVec_left {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B ℂ) (u : B → ℂ) (w : A → ℂ) :
    dotProduct (star (M *ᵥ u)) w = dotProduct (star u) (Mᴴ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- Helper: trace of a product of two PSD matrices has nonnegative real part. -/
private theorem posSemidef_trace_mul_re_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  let Q : Matrix.unitaryGroup I ℂ := hB.1.eigenvectorUnitary
  let ev : I → ℝ := hB.1.eigenvalues
  have hspec : B = Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ :=
    hB.1.spectral_theorem
  have htr : Matrix.trace (A * B) =
      ∑ i : I, (ev i : ℂ) * dotProduct (star (fun k => Q.val k i)) (A *ᵥ (fun k => Q.val k i)) := by
    rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rw [mul_comm]
    · intro x _ hx; rw [if_neg hx, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hev : 0 ≤ ev i := hB.eigenvalues_nonneg i
  have hq := hA.dotProduct_mulVec_nonneg (fun k => Q.val k i)
  have hq_re : 0 ≤ (dotProduct (star (fun k => Q.val k i)) (A *ᵥ (fun k => Q.val k i))).re :=
    (Complex.le_def.mp hq).1
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    mul_nonneg hev hq_re

/-- Helper: trace of `ρ²` equals `∑_i (ev i)²`. -/
private theorem density_purity_eq_sum_sq_eigenvalues {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) :
    purity ρ = ∑ i : I, (ρ.positive.1.eigenvalues i) ^ 2 := by
  have hρ := ρ.positive.1
  let Q : Matrix.unitaryGroup I ℂ := hρ.eigenvectorUnitary
  have hQhQ : Q.valᴴ * Q.val = 1 := Q.property.1
  let ev : I → ℝ := hρ.eigenvalues
  have hspec : ρ.matrix = Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ :=
    hρ.spectral_theorem
  have hsq : ρ.matrix * ρ.matrix =
      Q.val * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Q.valᴴ := by
    calc ρ.matrix * ρ.matrix
        = (Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ) *
          (Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ) := by rw [hspec]
      _ = Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) *
          ((Q.valᴴ * Q.val) * Matrix.diagonal (fun i => (ev i : ℂ))) * Q.valᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Q.val * (Matrix.diagonal (fun i => (ev i : ℂ)) *
          Matrix.diagonal (fun i => (ev i : ℂ))) * Q.valᴴ := by
            rw [hQhQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = Q.val * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Q.valᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [sq, Complex.ofReal_mul]
            · simp [h]
  unfold purity
  rw [hsq, Matrix.trace_mul_cycle, hQhQ, Matrix.one_mul, Matrix.trace_diagonal,
    Complex.re_sum]
  simp only [Complex.ofReal_re]
  rfl

/-- Helper: sum of eigenvalues of any `Density I` equals `1`. -/
private theorem density_sum_eigenvalues_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) :
    ∑ i : I, ρ.positive.1.eigenvalues i = 1 := by
  have ht := congrArg Complex.re ρ.positive.1.trace_eq_sum_eigenvalues
  rw [ρ.trace_one, Complex.one_re] at ht
  simpa only [Complex.re_sum, Complex.ofReal_re] using ht.symm

/-- Helper: every density matrix satisfies `0 < purity ρ` and `purity ρ ≤ 1`. -/
private theorem density_purity_bounds {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) :
    0 < purity ρ ∧ purity ρ ≤ 1 := by
  rw [density_purity_eq_sum_sq_eigenvalues]
  have hsum1 := density_sum_eigenvalues_eq_one ρ
  have hev_nn : ∀ i : I, 0 ≤ ρ.positive.1.eigenvalues i := ρ.positive.eigenvalues_nonneg
  have hev_le1 : ∀ i : I, ρ.positive.1.eigenvalues i ≤ 1 := fun i => by
    have hle : ρ.positive.1.eigenvalues i ≤ ∑ j : I, ρ.positive.1.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hev_nn j) (Finset.mem_univ i)
    linarith
  have hpos : 0 < ∑ i : I, (ρ.positive.1.eigenvalues i) ^ 2 := by
    by_contra hle
    push_neg at hle
    have h0 : ∀ i : I, (ρ.positive.1.eigenvalues i) ^ 2 = 0 := fun i =>
      le_antisymm
        ((Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hle)
        (sq_nonneg _)
    have hsum0 : ∑ i : I, ρ.positive.1.eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i _ => sq_eq_zero_iff.mp (h0 i)
    linarith
  have hle1 : ∑ i : I, (ρ.positive.1.eigenvalues i) ^ 2 ≤ 1 := by
    calc ∑ i : I, (ρ.positive.1.eigenvalues i) ^ 2
        ≤ ∑ i : I, ρ.positive.1.eigenvalues i := by
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [hev_nn i, hev_le1 i]
      _ = 1 := hsum1
  exact ⟨hpos, hle1⟩

/-! ### Section 1: `thm:bell` (`K10`) — Completed Early Bell Floor, `0.21M` Clock, & Scope Control -/

/-- Exact `K10` completed early Bell YES floor: `1199/1620 - 7/250 - 33/64000 = 147559/207360`. -/
def k10BellYesFloor : ℝ := 147559 / 207360

/-- Theorem 1 (`thm:bell`, `K10`, `s04.tex:359-377`):
1. Exact rational margin identity `1199/1620 - 7/250 - 33/64000 = 147559/207360` and excess
   `147559/207360 - 7/10 = 2407/207360 > 0`;
2. Given any normalized density `ρ : Density I`, any positive all-trial effect `0 ≤ E_yes ≤ 1`,
   and the supplied all-trial source-comparison inequality
   `1199/1620 - e_cap - e_impl < (E_yes * ρ.matrix).trace.re` with `e_cap ≤ 7/250` and
   `e_impl ≤ 33/64000`, establishes `7/10 < 147559/207360 < (E_yes * ρ.matrix).trace.re ≤ 1`;
3. Proper-time dilation: for any `M > 0` and normalized handler time `τ_norm < 21/100`,
   `M * τ_norm < (21/100) * M`;
4. Non-entanglement-witness control (`s04.tex:373-377`): on the separable product state
   `ρ_A.tensor ρ_B` (`|0⟩⟨0| ⊗ |0⟩⟨0|` on `Qubit × Qubit`), the trivial effect `E = 1` gives
   `Tr(E (ρ_A.tensor ρ_B)) = 1 > 7/10` while the literal ideal `|Φ⁺⟩⟨Φ⁺|` overlap
   `bellOverlap (ρ_A.tensor ρ_B) = 1/2`, certifying that a raw YES rate `> 7/10` of a general
   instrument is not by itself an entanglement witness. -/
theorem fourD_early_bell_k10_and_proper_time
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (E_yes : Matrix I I ℂ)
    (hE0 : E_yes.PosSemidef) (hE1 : (1 - E_yes).PosSemidef)
    (e_cap e_impl : ℝ)
    (hcap : e_cap ≤ 7 / 250) (himpl : e_impl ≤ 33 / 64000)
    (hp_yes : 1199 / 1620 - e_cap - e_impl < (Matrix.trace (E_yes * ρ.matrix)).re)
    (M τ_norm : ℝ) (hM : 0 < M) (hτ : τ_norm < 21 / 100) :
    ((1199 / 1620 : ℝ) - 7 / 250 - 33 / 64000 = k10BellYesFloor ∧
      k10BellYesFloor - 7 / 10 = 2407 / 207360 ∧
      (7 / 10 : ℝ) < k10BellYesFloor) ∧
    (k10BellYesFloor < (Matrix.trace (E_yes * ρ.matrix)).re ∧
      (7 / 10 : ℝ) < (Matrix.trace (E_yes * ρ.matrix)).re ∧
      0 ≤ (Matrix.trace (E_yes * ρ.matrix)).re ∧
      (Matrix.trace (E_yes * ρ.matrix)).re ≤ 1) ∧
    (M * τ_norm < (21 / 100 : ℝ) * M) ∧
    (∃ (ρ_A ρ_B : Density Qubit) (E_triv : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ),
      E_triv.PosSemidef ∧ (1 - E_triv).PosSemidef ∧
      (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re = 1 ∧
      (7 / 10 : ℝ) < (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re ∧
      bellOverlap (ρ_A.tensor ρ_B) = 1 / 2) := by
  have hrats : (1199 / 1620 : ℝ) - 7 / 250 - 33 / 64000 = k10BellYesFloor ∧
      k10BellYesFloor - 7 / 10 = 2407 / 207360 ∧ (7 / 10 : ℝ) < k10BellYesFloor := by
    unfold k10BellYesFloor; constructor <;> [norm_num; constructor <;> norm_num]
  have hge0 : 0 ≤ (Matrix.trace (E_yes * ρ.matrix)).re :=
    posSemidef_trace_mul_re_nonneg hE0 ρ.positive
  have hle1 : (Matrix.trace (E_yes * ρ.matrix)).re ≤ 1 := by
    have hdiff := posSemidef_trace_mul_re_nonneg hE1 ρ.positive
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
      ρ.trace_one, Complex.one_re] at hdiff
    linarith
  have hk10_lt : k10BellYesFloor < (Matrix.trace (E_yes * ρ.matrix)).re := by
    unfold k10BellYesFloor; linarith
  have h710_lt : (7 / 10 : ℝ) < (Matrix.trace (E_yes * ρ.matrix)).re := by
    linarith [hrats.2.2, hk10_lt]
  have htime : M * τ_norm < (21 / 100 : ℝ) * M := by nlinarith
  -- Separable product state |0⟩⟨0| ⊗ |0⟩⟨0| on Qubit × Qubit with E_triv = 1 and literal bellOverlap
  have hctrl : ∃ (ρ_A ρ_B : Density Qubit) (E_triv : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ),
      E_triv.PosSemidef ∧ (1 - E_triv).PosSemidef ∧
      (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re = 1 ∧
      (7 / 10 : ℝ) < (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re ∧
      bellOverlap (ρ_A.tensor ρ_B) = 1 / 2 := by
    let ρ_A : Density Qubit := basisState (0 : Qubit)
    let ρ_B : Density Qubit := basisState (0 : Qubit)
    let E_triv : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := 1
    have hE0' : E_triv.PosSemidef := Matrix.PosSemidef.one
    have hE1' : (1 - E_triv).PosSemidef := by
      simp only [E_triv, sub_self]; exact Matrix.PosSemidef.zero
    have htr1 : (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re = 1 := by
      simp only [E_triv, Matrix.one_mul, (ρ_A.tensor ρ_B).trace_one, Complex.one_re]
    have hbell : bellOverlap (ρ_A.tensor ρ_B) = 1 / 2 := by
      have hsq : bellCoefficient Qubit * star (bellCoefficient Qubit) = (2 : ℂ)⁻¹ := by
        simpa [Qubit, Complex.star_def] using bellCoefficient_sq Qubit
      dsimp only [ρ_A, ρ_B]
      unfold bellOverlap bellDensity Density.tensor basisState
      simp only [Density.pure, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.kronecker_apply, bellKet, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Qubit, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero,
        zero_add, star_one, star_zero]
      rw [hsq]; norm_num
    exact ⟨ρ_A, ρ_B, E_triv, hE0', hE1', htr1, by linarith, hbell⟩
  exact ⟨hrats, ⟨hk10_lt, h710_lt, hge0, hle1⟩, htime, hctrl⟩

/-! ### Section 2: `prop:priorread` (`K12`) — Exact `16×16` Ideal Prior-`Z` Projection & Ceiling -/

/-- Accepted both-success Bell effect `|11⟩⟨11| ⊗ |Φ⁺⟩⟨Φ⁺|` on `(FlagA, FlagB, CapA, CapB) ≃ Fin 16`.
Index bits `(FlagA, FlagB, CapA, CapB)` put `|11, 00⟩` at index `12` and `|11, 11⟩` at index `15`. -/
def bellYesEffect16 : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j =>
    if (i.val = 12 ∨ i.val = 15) ∧ (j.val = 12 ∨ j.val = 15) then (1 / 2 : ℂ) else 0

/-- Outer-qubit `Z = 0` projector (`CapB = 0`, even indices on `Fin 16`). -/
def outerZProj0 : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j => if i = j ∧ i.val % 2 = 0 then (1 : ℂ) else 0

/-- Outer-qubit `Z = 1` projector (`CapB = 1`, odd indices on `Fin 16`). -/
def outerZProj1 : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j => if i = j ∧ i.val % 2 = 1 then (1 : ℂ) else 0

/-- Pullback of `bellYesEffect16` through the ideal registered outer-`Z` measurement. -/
def priorZYesEffect16 : Matrix (Fin 16) (Fin 16) ℂ :=
  outerZProj0 * bellYesEffect16 * outerZProj0 + outerZProj1 * bellYesEffect16 * outerZProj1

/-- Difference `I_16 - 2 • priorZYesEffect16`: proved below to be an exact orthogonal projection. -/
def priorZGapProj16 : Matrix (Fin 16) (Fin 16) ℂ :=
  (1 : Matrix (Fin 16) (Fin 16) ℂ) - (2 : ℂ) • priorZYesEffect16

private theorem priorZYesEffect16_entry (i j : Fin 16) :
    priorZYesEffect16 i j =
      if i = j ∧ (i.val = 12 ∨ i.val = 15) then (1 / 2 : ℂ) else 0 := by
  have hdiag : ∀ (p : ℕ) (M : Matrix (Fin 16) (Fin 16) ℂ),
      ((Matrix.of fun a b : Fin 16 => if a = b ∧ a.val % 2 = p then (1 : ℂ) else 0) * M *
        (Matrix.of fun a b : Fin 16 => if a = b ∧ a.val % 2 = p then (1 : ℂ) else 0)) i j =
      if i.val % 2 = p ∧ j.val % 2 = p then M i j else 0 := by
    intro p M
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∀ k : Fin 16,
        (∑ l : Fin 16, (if i = l ∧ i.val % 2 = p then (1 : ℂ) else 0) * M l k) =
        if i.val % 2 = p then M i k else 0 := fun k => by
      rw [Finset.sum_eq_single i]
      · by_cases hp : i.val % 2 = p <;> simp [hp]
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_eq_single j]
    · by_cases hpi : i.val % 2 = p <;> by_cases hpj : j.val % 2 = p <;> simp [hpi, hpj]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  change (outerZProj0 * bellYesEffect16 * outerZProj0) i j +
      (outerZProj1 * bellYesEffect16 * outerZProj1) i j = _
  rw [outerZProj0, outerZProj1, hdiag 0 bellYesEffect16, hdiag 1 bellYesEffect16]
  simp only [bellYesEffect16, Matrix.of_apply]
  by_cases hi12 : i.val = 12
  · by_cases hj12 : j.val = 12
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp [hi12]
    · by_cases hj15 : j.val = 15
      · have hij : i ≠ j := fun h => by subst h; omega
        simp [hi12, hj15, hij]
      · have hij : i ≠ j := fun h => by subst h; omega
        simp [hi12, hj12, hj15, hij]
  · by_cases hi15 : i.val = 15
    · by_cases hj15 : j.val = 15
      · have hij : i = j := Fin.ext (by omega)
        subst hij; simp [hi15]
      · by_cases hj12 : j.val = 12
        · have hij : i ≠ j := fun h => by subst h; omega
          simp [hi15, hj12, hij]
        · have hij : i ≠ j := fun h => by subst h; omega
          simp [hi15, hj12, hj15, hij]
    · simp [hi12, hi15]

/-- Theorem 2 (`prop:priorread`, `K12`, `s04.tex:379-390`):
1. `priorZGapProj16 = I_16 - 2 • priorZYesEffect16` is Hermitian (`Pᴴ = P`) and idempotent
   (`P * P = P`), hence PSD;
2. `priorZYesEffect16` is PSD;
3. For EVERY finite untouched reference `R` and EVERY normalized joint density
   `ρ : Density (R × Fin 16)`, `0 ≤ Tr((I_R ⊗ priorZYesEffect16) ρ) ≤ 1/2`;
4. Sharpness control: on the accepted Bell state `|11⟩ ⊗ |Φ⁺⟩` (`ρ_bell : Density (Fin 16)`),
   the unmeasured YES probability is `1` while the prior-`Z`-registered YES probability is `1/2`. -/
theorem fourD_ideal_prior_z_read_projection_k12 :
    (priorZGapProj16ᴴ = priorZGapProj16 ∧
      priorZGapProj16 * priorZGapProj16 = priorZGapProj16 ∧
      priorZGapProj16.PosSemidef ∧
      priorZYesEffect16.PosSemidef) ∧
    (∀ {R : Type*} [Fintype R] [DecidableEq R] (ρ : Density (R × Fin 16)),
      0 ≤ (Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16) * ρ.matrix)).re ∧
      (Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16) * ρ.matrix)).re ≤ 1 / 2) ∧
    (∃ ρ_bell : Density (Fin 16),
      (Matrix.trace (bellYesEffect16 * ρ_bell.matrix)).re = 1 ∧
      (Matrix.trace (priorZYesEffect16 * ρ_bell.matrix)).re = 1 / 2) := by
  have hgap_entry : ∀ i j : Fin 16,
      priorZGapProj16 i j = if i = j ∧ ¬(i.val = 12 ∨ i.val = 15) then (1 : ℂ) else 0 := by
    intro i j
    simp only [priorZGapProj16, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, priorZYesEffect16_entry]
    by_cases hij : i = j
    · subst hij
      by_cases h1215 : i.val = 12 ∨ i.val = 15
      · simp only [h1215, ↓reduceIte, not_true_eq_false, and_false]; norm_num
      · simp [h1215]
    · simp [hij]
  have hgap_herm : priorZGapProj16ᴴ = priorZGapProj16 := by
    ext i j
    rw [Matrix.conjTranspose_apply, hgap_entry j i, hgap_entry i j]
    by_cases hij : i = j
    · subst hij; by_cases h : i.val = 12 ∨ i.val = 15 <;> simp [h]
    · simp [hij, Ne.symm hij]
  have hgap_idem : priorZGapProj16 * priorZGapProj16 = priorZGapProj16 := by
    ext i j
    rw [Matrix.mul_apply, hgap_entry i j]
    rw [Finset.sum_eq_single i]
    · rw [hgap_entry i i, hgap_entry i j]
      by_cases hij : i = j
      · subst hij; by_cases h : i.val = 12 ∨ i.val = 15 <;> simp [h]
      · simp [hij]
    · intro k _ hk; rw [hgap_entry i k, if_neg (fun h => hk h.1.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgap_psd : priorZGapProj16.PosSemidef := by
    have hmul : priorZGapProj16ᴴ * priorZGapProj16 = priorZGapProj16 := by
      rw [hgap_herm, hgap_idem]
    rw [← hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self priorZGapProj16
  have hprior_sqrt : ∃ S : Matrix (Fin 16) (Fin 16) ℂ, Sᴴ * S = priorZYesEffect16 := by
    let S : Matrix (Fin 16) (Fin 16) ℂ :=
      Matrix.of fun i j => if i = j ∧ (i.val = 12 ∨ i.val = 15) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    refine ⟨S, ?_⟩
    ext i j
    rw [Matrix.mul_apply, priorZYesEffect16_entry]
    rw [Finset.sum_eq_single i]
    · simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        by_cases h : i.val = 12 ∨ i.val = 15
        · simp only [h, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          exact inv_sqrt_two_mul_self
        · simp [h]
      · simp [hij]
    · intro k _ hk
      simp only [S, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [if_neg (fun h => hk h.1), star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨S, hSS⟩ := hprior_sqrt
  have hprior_psd : priorZYesEffect16.PosSemidef := by
    rw [← hSS]; exact Matrix.posSemidef_conjTranspose_mul_self S
  refine ⟨⟨hgap_herm, hgap_idem, hgap_psd, hprior_psd⟩, ?_, ?_⟩
  · intro R _ _ ρ
    have hIG_psd : ((1 : Matrix R R ℂ) ⊗ₖ priorZGapProj16).PosSemidef := by
      have hsq : ((1 : Matrix R R ℂ) ⊗ₖ priorZGapProj16)ᴴ *
          ((1 : Matrix R R ℂ) ⊗ₖ priorZGapProj16) =
          (1 : Matrix R R ℂ) ⊗ₖ priorZGapProj16 := by
        rw [one_kronecker_conjTranspose, hgap_herm,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, hgap_idem]
      rw [← hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hIP_psd : ((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16).PosSemidef := by
      have hsq : ((1 : Matrix R R ℂ) ⊗ₖ S)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ S) =
          (1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16 := by
        rw [one_kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hSS]
      rw [← hsq]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnn := posSemidef_trace_mul_re_nonneg hIP_psd ρ.positive
    have hdiff := posSemidef_trace_mul_re_nonneg hIG_psd ρ.positive
    have hsplit : (1 : Matrix R R ℂ) ⊗ₖ priorZGapProj16 =
        (1 : Matrix (R × Fin 16) (R × Fin 16) ℂ) -
        (2 : ℂ) • ((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16) := by
      ext ⟨r1, i1⟩ ⟨r2, i2⟩
      simp only [priorZGapProj16, Matrix.kroneckerMap_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
      by_cases hr : r1 = r2 <;> by_cases hi : i1 = i2
      · simp [hr, hi]
      · simp [hr, hi]
      · simp [hr, hi]
      · simp [hr, hi]
    rw [hsplit, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, Complex.sub_re, ρ.trace_one, Complex.one_re,
      smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hdiff
    exact ⟨hnn, by linarith⟩
  · let v : Fin 16 → ℂ := fun i =>
      if i.val = 12 ∨ i.val = 15 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
    have hv_norm : ∑ i : Fin 16, v i * star (v i) = 1 := by
      simp only [v]
      have h12 : (⟨12, by omega⟩ : Fin 16) ≠ ⟨15, by omega⟩ := by decide
      rw [Finset.sum_eq_add (⟨12, by omega⟩ : Fin 16) (⟨15, by omega⟩ : Fin 16) h12]
      · simp only [Complex.star_def, Complex.conj_ofReal, true_or, or_true, ↓reduceIte]
        rw [inv_sqrt_two_mul_self]; norm_num
      · intro k _ hk
        have hnot : ¬(k.val = 12 ∨ k.val = 15) := by
          rintro (h | h)
          · exact hk.1 (Fin.ext h)
          · exact hk.2 (Fin.ext h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    let ρ_bell : Density (Fin 16) := Density.pure v hv_norm
    have hmat_eq : ρ_bell.matrix = bellYesEffect16 := by
      ext i j
      simp only [ρ_bell, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply, v,
        bellYesEffect16, Matrix.of_apply]
      by_cases hi : i.val = 12 ∨ i.val = 15 <;> by_cases hj : j.val = 12 ∨ j.val = 15
      · simp only [hi, hj, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        exact inv_sqrt_two_mul_self
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    have htr_unm : (Matrix.trace (bellYesEffect16 * ρ_bell.matrix)).re = 1 := by
      have hsq_b : bellYesEffect16 * bellYesEffect16 = bellYesEffect16 := by
        ext i j
        simp only [Matrix.mul_apply, bellYesEffect16, Matrix.of_apply]
        have h12 : (⟨12, by omega⟩ : Fin 16) ≠ ⟨15, by omega⟩ := by decide
        rw [Finset.sum_eq_add (⟨12, by omega⟩ : Fin 16) (⟨15, by omega⟩ : Fin 16) h12]
        · by_cases hi : i.val = 12 ∨ i.val = 15 <;> by_cases hj : j.val = 12 ∨ j.val = 15 <;>
            (simp [hi, hj]; try ring)
        · intro k _ hk
          have hnot : ¬(k.val = 12 ∨ k.val = 15) := by
            rintro (h | h)
            · exact hk.1 (Fin.ext h)
            · exact hk.2 (Fin.ext h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmat_eq, hsq_b, ← hmat_eq, ρ_bell.trace_one, Complex.one_re]
    have htr_prior : (Matrix.trace (priorZYesEffect16 * ρ_bell.matrix)).re = 1 / 2 := by
      rw [hmat_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      have h12 : (⟨12, by omega⟩ : Fin 16) ≠ ⟨15, by omega⟩ := by decide
      rw [Finset.sum_eq_add (⟨12, by omega⟩ : Fin 16) (⟨15, by omega⟩ : Fin 16) h12]
      · have hrow : ∀ a : Fin 16, (a.val = 12 ∨ a.val = 15) →
            (∑ k : Fin 16, (priorZYesEffect16 a k * bellYesEffect16 k a).re) = 1 / 4 := by
          intro a ha
          rw [Finset.sum_eq_single a]
          · rw [priorZYesEffect16_entry]
            simp only [bellYesEffect16, Matrix.of_apply, ha, and_self, ↓reduceIte]
            norm_num
          · intro k _ hk
            rw [priorZYesEffect16_entry, if_neg (fun h => hk h.1.symm), zero_mul, Complex.zero_re]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hrow ⟨12, by omega⟩ (Or.inl rfl), hrow ⟨15, by omega⟩ (Or.inr rfl)]
        norm_num
      · intro i _ hi
        have hnot : ¬(i.val = 12 ∨ i.val = 15) := by
          rintro (h | h)
          · exact hi.1 (Fin.ext h)
          · exact hi.2 (Fin.ext h)
        exact Finset.sum_eq_zero fun k _ => by
          rw [priorZYesEffect16_entry, if_neg (fun h => hnot h.2), zero_mul, Complex.zero_re]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    exact ⟨ρ_bell, htr_unm, htr_prior⟩

/-! ### Section 3: Appendix C.5 — Kraus CPTP Trace-Norm Contraction & Imperfect Serial Bell Bound -/

/-- General finite Kraus CPTP trace-norm contraction (for arbitrary possibly rectangular Kraus
operators `K : κ → Matrix Out In ℂ` obeying `∑ k, (K k)ᴴ * (K k) = 1`):
`traceNorm (∑ k, K k * X * (K k)ᴴ) ≤ traceNorm X`. -/
private theorem cptp_kraus_traceNorm_le
    {κ In Out : Type*} [Fintype κ] [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (K : κ → Matrix Out In ℂ)
    (hK : ∑ k : κ, (K k)ᴴ * K k = 1)
    (X : Matrix In In ℂ) :
    traceNorm (∑ k : κ, K k * X * (K k)ᴴ) ≤ traceNorm X := by
  obtain ⟨T, hT_norm, hT_att⟩ := traceNorm_attained (∑ k : κ, K k * X * (K k)ᴴ)
  let S : Matrix In In ℂ := ∑ k : κ, (K k)ᴴ * T * K k
  have htr_eq : Matrix.trace (T * ∑ k : κ, K k * X * (K k)ᴴ) = Matrix.trace (S * X) := by
    rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc Matrix.trace (T * (K k * X * (K k)ᴴ))
        = Matrix.trace ((T * K k * X) * (K k)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((K k)ᴴ * (T * K k * X)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((K k)ᴴ * T * K k) * X) := by simp only [Matrix.mul_assoc]
  have hS_norm : ‖S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖Matrix.toLpLin 2 2 S v‖ ≤ ‖v‖
    rw [Matrix.toLpLin_apply]
    set w : EuclideanSpace ℂ In := WithLp.toLp 2 (S *ᵥ v.ofLp)
    have hnorm_sumK : ∀ (u : EuclideanSpace ℂ In),
        ∑ k : κ, ‖WithLp.toLp 2 (K k *ᵥ u.ofLp)‖ ^ 2 = ‖u‖ ^ 2 := by
      intro u
      simp_rw [euclid_norm_sq_eq_dot]
      rw [← Complex.re_sum]
      have hdot : ∑ k : κ, dotProduct (star (K k *ᵥ u.ofLp)) (K k *ᵥ u.ofLp) =
          dotProduct (star u.ofLp) (u.ofLp) := by
        have hterm : ∀ k : κ,
            dotProduct (star (K k *ᵥ u.ofLp)) (K k *ᵥ u.ofLp) =
            dotProduct (star u.ofLp) (((K k)ᴴ * K k) *ᵥ u.ofLp) := fun k => by
          rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec]
        simp_rw [hterm]
        have hsum_dot : ∑ k : κ, dotProduct (star u.ofLp) (((K k)ᴴ * K k) *ᵥ u.ofLp) =
            dotProduct (star u.ofLp) ((∑ k : κ, (K k)ᴴ * K k) *ᵥ u.ofLp) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
        rw [hsum_dot, hK, Matrix.one_mulVec]
      rw [hdot, ← euclid_norm_sq_eq_dot u.ofLp]
    have hstep : ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
      have hws : ‖w‖ ^ 2 = (dotProduct (star w.ofLp) (S *ᵥ v.ofLp)).re := by
        simpa [w] using euclid_norm_sq_eq_dot (S *ᵥ v.ofLp)
      rw [hws]
      have hexp : dotProduct (star w.ofLp) (S *ᵥ v.ofLp) =
          ∑ k : κ, dotProduct (star (K k *ᵥ w.ofLp)) (T *ᵥ (K k *ᵥ v.ofLp)) := by
        dsimp [S]
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← dotProduct_star_mulVec_left]
      rw [hexp, Complex.re_sum]
      have hcs1 : ∀ k : κ,
          (dotProduct (star (K k *ᵥ w.ofLp)) (T *ᵥ (K k *ᵥ v.ofLp))).re ≤
          ‖WithLp.toLp 2 (K k *ᵥ w.ofLp)‖ * ‖WithLp.toLp 2 (K k *ᵥ v.ofLp)‖ := by
        intro k
        set a : EuclideanSpace ℂ Out := WithLp.toLp 2 (K k *ᵥ w.ofLp)
        set b : EuclideanSpace ℂ Out := WithLp.toLp 2 (K k *ᵥ v.ofLp)
        have hT_b : ‖WithLp.toLp 2 (T *ᵥ b.ofLp)‖ ≤ ‖b‖ := by
          have h1 := ContinuousLinearMap.le_opNorm
            ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) T) b
          rw [← Matrix.l2_opNorm_def] at h1
          exact h1.trans (mul_le_of_le_one_left (norm_nonneg b) hT_norm)
        have hinner : dotProduct (star a.ofLp) (T *ᵥ b.ofLp) =
            @inner ℂ _ _ a (WithLp.toLp 2 (T *ᵥ b.ofLp)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        calc (dotProduct (star a.ofLp) (T *ᵥ b.ofLp)).re
            ≤ ‖dotProduct (star a.ofLp) (T *ᵥ b.ofLp)‖ := Complex.re_le_norm _
          _ = ‖@inner ℂ _ _ a (WithLp.toLp 2 (T *ᵥ b.ofLp))‖ := by rw [hinner]
          _ ≤ ‖a‖ * ‖WithLp.toLp 2 (T *ᵥ b.ofLp)‖ := norm_inner_le_norm _ _
          _ ≤ ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_left hT_b (norm_nonneg a)
      have hcs2 : (∑ k : κ, ‖WithLp.toLp 2 (K k *ᵥ w.ofLp)‖ * ‖WithLp.toLp 2 (K k *ᵥ v.ofLp)‖) ≤
          ‖w‖ * ‖v‖ := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
          (fun k => ‖WithLp.toLp 2 (K k *ᵥ w.ofLp)‖) (fun k => ‖WithLp.toLp 2 (K k *ᵥ v.ofLp)‖)
        rw [hnorm_sumK w, hnorm_sumK v] at hsq
        have hnn : 0 ≤ ‖w‖ * ‖v‖ := mul_nonneg (norm_nonneg w) (norm_nonneg v)
        nlinarith [sq_nonneg (‖w‖ * ‖v‖ - ∑ k : κ, ‖WithLp.toLp 2 (K k *ᵥ w.ofLp)‖ * ‖WithLp.toLp 2 (K k *ᵥ v.ofLp)‖)]
      exact (Finset.sum_le_sum fun k _ => hcs1 k).trans hcs2
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; exact norm_nonneg v
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      nlinarith
  calc traceNorm (∑ k : κ, K k * X * (K k)ᴴ)
      = (Matrix.trace (T * ∑ k : κ, K k * X * (K k)ᴴ)).re := hT_att.symm
    _ = (Matrix.trace (S * X)).re := by rw [htr_eq]
    _ ≤ ‖S‖ * traceNorm X := trace_pair_le_traceNorm S X
    _ ≤ 1 * traceNorm X := mul_le_mul_of_nonneg_right hS_norm (traceNorm_nonneg_all X)
    _ = traceNorm X := one_mul _

/-- Outcome-indexed ideal outer-`Z` projector (`z = 0 ↦ outerZProj0`, `z = 1 ↦ outerZProj1`). -/
def outerZProj (z : Fin 2) : Matrix (Fin 16) (Fin 16) ℂ :=
  if z = 0 then outerZProj0 else outerZProj1

/-- Ideal registered post-outer-`Z` CQ output blocks on `R × Fin 16` for any normalized state `ρ`. -/
def idealPriorZBlocks {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Fin 16)) (z : Fin 2) : Matrix (R × Fin 16) (R × Fin 16) ℂ :=
  ((1 : Matrix R R ℂ) ⊗ₖ outerZProj z) * ρ.matrix * ((1 : Matrix R R ℂ) ⊗ₖ outerZProj z)

private theorem outerZProj_sum_sq :
    outerZProj0 * outerZProj0 + outerZProj1 * outerZProj1 = (1 : Matrix (Fin 16) (Fin 16) ℂ) := by
  have hsq : ∀ p : ℕ,
      (Matrix.of fun i j : Fin 16 => if i = j ∧ i.val % 2 = p then (1 : ℂ) else 0) *
      (Matrix.of fun i j : Fin 16 => if i = j ∧ i.val % 2 = p then (1 : ℂ) else 0) =
      (Matrix.of fun i j : Fin 16 => if i = j ∧ i.val % 2 = p then (1 : ℂ) else 0) := by
    intro p; ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> by_cases hp : i.val % 2 = p <;> simp [hij, hp]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext i j
  change (outerZProj0 * outerZProj0) i j + (outerZProj1 * outerZProj1) i j =
    (1 : Matrix (Fin 16) (Fin 16) ℂ) i j
  rw [outerZProj0, outerZProj1, hsq 0, hsq 1]
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hmod : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [hij]

/-- Theorem 3 (`prop:priorread` + Appendix C.5, `app_c.tex:122-137` — Direct imperfect serial Bell
comparison wired unconditionally to Theorem 2's `16×16` projection ceiling):
Let `ρ : Density (R × Fin 16)` be ANY normalized input state with arbitrary untouched finite
reference `R`, and let `idealPriorZBlocks ρ : Fin 2 → Matrix (R × Fin 16) (R × Fin 16) ℂ` be the
actual ideal registered outer-`Z` CQ output blocks.
Let `ρ_phys : Fin 2 → Matrix (R × Fin 16) (R × Fin 16) ℂ` (total trace `1`) be the physical prior
outer-`Z` CQ output within half trace distance `≤ ε_Z` of `idealPriorZBlocks ρ`; let
`K : κ → Matrix Out (R × Fin 16) ℂ` (`∑ k, (K k)ᴴ * K k = 1`) and `E_yes : Fin 2 → Matrix Out Out ℂ`
(`0 ≤ E_yes z ≤ 1`) be ANY ideal Bell-test Kraus instrument whose Heisenberg YES pullback equals
`I_R ⊗ bellYesEffect16` (`∀ z, ∑ k, (K k)ᴴ * E_yes z * K k = I_R ⊗ bellYesEffect16`); and let
`out_pp : Fin 2 → Matrix Out Out ℂ` (total trace `1`) be the physical serial output within half
trace distance `≤ ε_B` of `out_pi z = ∑ k, K k * ρ_phys z * (K k)ᴴ`.
Then (with ZERO unpaid ideal-ceiling assumption — discharging `YES_ii ≤ 1/2` directly from
`fourD_ideal_prior_z_read_projection_k12`):
1. Exact ideal-serial trace-sum normalization `∑ z, (idealPriorZBlocks ρ z).trace.re = 1` and
   exact ideal-serial ceiling `∑ z, (Matrix.trace (E_yes z * out_ii z)).re ≤ 1/2`;
2. Data processing of the fixed ideal Bell test contracts the half trace distance:
   `(1/2) ∑ z, traceNorm (out_pi z - out_ii z) ≤ ε_Z`;
3. The physical serial YES rate obeys `YES_pp ≤ 1/2 + ε_Z + ε_B`. -/
theorem fourD_imperfect_serial_bell_comparison
    {R κ Out : Type*}
    [Fintype R] [DecidableEq R] [Fintype κ] [Fintype Out] [DecidableEq Out]
    (ρ : Density (R × Fin 16))
    (ρ_phys : Fin 2 → Matrix (R × Fin 16) (R × Fin 16) ℂ)
    (hρp_tr : (∑ z : Fin 2, (ρ_phys z).trace.re) = 1)
    (K : κ → Matrix Out (R × Fin 16) ℂ) (hK : ∑ k : κ, (K k)ᴴ * K k = 1)
    (out_pp : Fin 2 → Matrix Out Out ℂ)
    (hout_pp_tr : (∑ z : Fin 2, (out_pp z).trace.re) = 1)
    (E_yes : Fin 2 → Matrix Out Out ℂ)
    (hE0 : ∀ z, (E_yes z).PosSemidef) (hE1 : ∀ z, (1 - E_yes z).PosSemidef)
    (hHeis : ∀ z : Fin 2, ∑ k : κ, (K k)ᴴ * E_yes z * K k = (1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16)
    (ε_Z ε_B : ℝ)
    (hZ : (1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm (ρ_phys z - idealPriorZBlocks ρ z) ≤ ε_Z)
    (hB : (1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm (out_pp z - ∑ k : κ, K k * ρ_phys z * (K k)ᴴ) ≤ ε_B) :
    let out_pi : Fin 2 → Matrix Out Out ℂ := fun z => ∑ k : κ, K k * ρ_phys z * (K k)ᴴ
    let out_ii : Fin 2 → Matrix Out Out ℂ := fun z => ∑ k : κ, K k * idealPriorZBlocks ρ z * (K k)ᴴ
    (∑ z : Fin 2, (idealPriorZBlocks ρ z).trace.re = 1) ∧
    (∑ z : Fin 2, (Matrix.trace (E_yes z * out_ii z)).re ≤ 1 / 2) ∧
    ((1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm (out_pi z - out_ii z) ≤ ε_Z) ∧
    (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pp z)).re ≤ 1 / 2 + ε_Z + ε_B) := by
  dsimp only
  let out_pi : Fin 2 → Matrix Out Out ℂ := fun z => ∑ k : κ, K k * ρ_phys z * (K k)ᴴ
  let out_ii : Fin 2 → Matrix Out Out ℂ := fun z => ∑ k : κ, K k * idealPriorZBlocks ρ z * (K k)ᴴ
  have hρi_tr : (∑ z : Fin 2, (idealPriorZBlocks ρ z).trace.re) = 1 := by
    rw [Fin.sum_univ_two, ← Complex.add_re]
    simp only [idealPriorZBlocks, outerZProj, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    have hstep : ∀ P : Matrix (Fin 16) (Fin 16) ℂ,
        Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ P) * ρ.matrix * ((1 : Matrix R R ℂ) ⊗ₖ P)) =
        Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ (P * P)) * ρ.matrix) := fun P => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hstep outerZProj0, hstep outerZProj1, ← Matrix.trace_add, ← Matrix.add_mul,
      ← Matrix.kronecker_add, outerZProj_sum_sq, Matrix.one_kronecker_one, Matrix.one_mul,
      ρ.trace_one, Complex.one_re]
  have hIdeal : ∑ z : Fin 2, (Matrix.trace (E_yes z * out_ii z)).re ≤ 1 / 2 := by
    have hheis_z : ∀ z : Fin 2,
        Matrix.trace (E_yes z * out_ii z) =
        Matrix.trace ((((1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16) * idealPriorZBlocks ρ z)) := by
      intro z
      dsimp only [out_ii]
      rw [Matrix.mul_sum, Matrix.trace_sum]
      have hterm : ∀ k : κ,
          Matrix.trace (E_yes z * (K k * idealPriorZBlocks ρ z * (K k)ᴴ)) =
          Matrix.trace (((K k)ᴴ * E_yes z * K k) * idealPriorZBlocks ρ z) := fun k => by
        calc Matrix.trace (E_yes z * (K k * idealPriorZBlocks ρ z * (K k)ᴴ))
            = Matrix.trace ((E_yes z * K k * idealPriorZBlocks ρ z) * (K k)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((K k)ᴴ * (E_yes z * K k * idealPriorZBlocks ρ z)) :=
              Matrix.trace_mul_comm _ _
          _ = Matrix.trace (((K k)ᴴ * E_yes z * K k) * idealPriorZBlocks ρ z) := by
              simp only [Matrix.mul_assoc]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, hHeis z]
    have hsum_eq : ∑ z : Fin 2, (Matrix.trace (E_yes z * out_ii z)).re =
        (Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16) * ρ.matrix)).re := by
      simp_rw [hheis_z]
      rw [Fin.sum_univ_two, ← Complex.add_re]
      simp only [idealPriorZBlocks, outerZProj, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      have hfold : ∀ P : Matrix (Fin 16) (Fin 16) ℂ,
          Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16) *
            (((1 : Matrix R R ℂ) ⊗ₖ P) * ρ.matrix * ((1 : Matrix R R ℂ) ⊗ₖ P))) =
          Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ (P * bellYesEffect16 * P)) * ρ.matrix) := fun P => by
        calc Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16) *
              (((1 : Matrix R R ℂ) ⊗ₖ P) * ρ.matrix * ((1 : Matrix R R ℂ) ⊗ₖ P)))
            = Matrix.trace ((((1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16) *
                ((1 : Matrix R R ℂ) ⊗ₖ P) * ρ.matrix) * ((1 : Matrix R R ℂ) ⊗ₖ P)) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ P) *
                (((1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16) * ((1 : Matrix R R ℂ) ⊗ₖ P) * ρ.matrix)) :=
              Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((((1 : Matrix R R ℂ) ⊗ₖ P) * ((1 : Matrix R R ℂ) ⊗ₖ bellYesEffect16) *
                ((1 : Matrix R R ℂ) ⊗ₖ P)) * ρ.matrix) := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ (P * bellYesEffect16 * P)) * ρ.matrix) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hfold outerZProj0, hfold outerZProj1, ← Matrix.trace_add, ← Matrix.add_mul,
        ← Matrix.kronecker_add]
      rfl
    rw [hsum_eq]
    exact (fourD_ideal_prior_z_read_projection_k12.2.1 ρ).2
  have htr_K : ∀ (X : Matrix (R × Fin 16) (R × Fin 16) ℂ),
      (Matrix.trace (∑ k : κ, K k * X * (K k)ᴴ)).re = (Matrix.trace X).re := by
    intro X
    have h1 : Matrix.trace (∑ k : κ, K k * X * (K k)ᴴ) = Matrix.trace X := by
      rw [Matrix.trace_sum]
      have h2 : ∑ k : κ, Matrix.trace (K k * X * (K k)ᴴ) =
          ∑ k : κ, Matrix.trace (((K k)ᴴ * K k) * X) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [h2, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]
    rw [h1]
  have hout_pi_tr : (∑ z : Fin 2, (out_pi z).trace.re) = 1 := by
    simp only [out_pi, htr_K]; exact hρp_tr
  have hout_ii_tr : (∑ z : Fin 2, (out_ii z).trace.re) = 1 := by
    simp only [out_ii, htr_K]; exact hρi_tr
  have hdp : (1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm (out_pi z - out_ii z) ≤ ε_Z := by
    have hpt : ∀ z : Fin 2, traceNorm (out_pi z - out_ii z) ≤
        traceNorm (ρ_phys z - idealPriorZBlocks ρ z) := by
      intro z
      have hlin : out_pi z - out_ii z =
          ∑ k : κ, K k * (ρ_phys z - idealPriorZBlocks ρ z) * (K k)ᴴ := by
        simp only [out_pi, out_ii, ← Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]
      exact cptp_kraus_traceNorm_le K hK (ρ_phys z - idealPriorZBlocks ρ z)
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    linarith
  have hdiff1 := terminal_cq_effect_expectation_bound E_yes out_pp out_pi hE0 hE1
    (by rw [hout_pp_tr, hout_pi_tr])
  have hdiff2 := terminal_cq_effect_expectation_bound E_yes out_pi out_ii hE0 hE1
    (by rw [hout_pi_tr, hout_ii_tr])
  have hsub1 : (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pp z)).re) -
      (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pi z)).re) =
      ∑ z : Fin 2, (Matrix.trace (E_yes z * (out_pp z - out_pi z))).re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hsub2 : (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pi z)).re) -
      (∑ z : Fin 2, (Matrix.trace (E_yes z * out_ii z)).re) =
      ∑ z : Fin 2, (Matrix.trace (E_yes z * (out_pi z - out_ii z))).re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hb1 : (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pp z)).re) -
      (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pi z)).re) ≤ ε_B := by
    rw [hsub1]; exact (le_abs_self _).trans (hdiff1.trans hB)
  have hb2 : (∑ z : Fin 2, (Matrix.trace (E_yes z * out_pi z)).re) -
      (∑ z : Fin 2, (Matrix.trace (E_yes z * out_ii z)).re) ≤ ε_Z := by
    rw [hsub2]; exact (le_abs_self _).trans (hdiff2.trans hdp)
  exact ⟨hρi_tr, hIdeal, hdp, by linarith⟩

/-! ### Section 4: `prop:prefix` (1) (`K11`) — Bare Prefix Purity Margins & Floored Rényi-2 Ordering -/

/-- Exact `K11` early bare prefix purity lower bound: `17341187/25920000`. -/
def k11EarlyPurityFloor : ℝ := 17341187 / 25920000

/-- Exact `K11` late bare prefix purity upper bound: `12073037/25920000`. -/
def k11LatePurityCeil : ℝ := 12073037 / 25920000

/-- Floored base-2 Rényi-2 entropy `⌊-log_2 Tr(ρ²)⌋` (`s04.tex:418`). -/
def flooredRenyi2Bits {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) : ℤ :=
  Int.floor (-Real.log (purity ρ) / Real.log 2)

/-- Theorem 4 (`prop:prefix` (1), `K11`, `s04.tex:423-442`):
1. Exact rational identities:
   `(8/9 - 13/200)² - (1/128 + 2/1024) = 17341187/25920000` (`> 2/3` by `61187/25920000`) and
   `((8/9 + 13/200)² + (1 - 8/9 - 13/200)²)/2 + (1/128 + 2/1024) = 12073037/25920000`
   (`< 15/32` by `76963/25920000`);
2. For ANY normalized densities `ρ_early : Density I` and `ρ_late : Density J` obeying the
   supplied bare prefix margins `k11EarlyPurityFloor < purity ρ_early` and
   `purity ρ_late < k11LatePurityCeil`:
   - `2/3 < purity ρ_early ≤ 1` and `0 < purity ρ_late < 15/32`;
   - Exact floored base-2 Rényi-2 entropy ordering:
     `flooredRenyi2Bits ρ_early = 0` and `1 ≤ flooredRenyi2Bits ρ_late`, hence
     `flooredRenyi2Bits ρ_early < flooredRenyi2Bits ρ_late`. -/
theorem fourD_ordered_prefix_purities_and_floored_entropy_k11
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ρ_early : Density I) (ρ_late : Density J)
    (hEarly : k11EarlyPurityFloor < purity ρ_early)
    (hLate : purity ρ_late < k11LatePurityCeil) :
    let a_minus : ℝ := 8 / 9 - 13 / 200
    let a_plus : ℝ := 8 / 9 + 13 / 200
    let allow : ℝ := 1 / 128 + 2 / 1024
    (a_minus ^ 2 - allow = k11EarlyPurityFloor ∧
      k11EarlyPurityFloor - 2 / 3 = 61187 / 25920000 ∧
      (a_plus ^ 2 + (1 - a_plus) ^ 2) / 2 + allow = k11LatePurityCeil ∧
      15 / 32 - k11LatePurityCeil = 76963 / 25920000) ∧
    ((2 / 3 : ℝ) < purity ρ_early ∧ purity ρ_early ≤ 1 ∧
      0 < purity ρ_late ∧ purity ρ_late < 15 / 32) ∧
    (flooredRenyi2Bits ρ_early = 0 ∧
      1 ≤ flooredRenyi2Bits ρ_late ∧
      flooredRenyi2Bits ρ_early < flooredRenyi2Bits ρ_late) := by
  dsimp only
  have hrats : ((8 / 9 - 13 / 200 : ℝ) ^ 2 - (1 / 128 + 2 / 1024) = k11EarlyPurityFloor ∧
      k11EarlyPurityFloor - 2 / 3 = 61187 / 25920000 ∧
      ((8 / 9 + 13 / 200 : ℝ) ^ 2 + (1 - (8 / 9 + 13 / 200)) ^ 2) / 2 + (1 / 128 + 2 / 1024) =
        k11LatePurityCeil ∧
      15 / 32 - k11LatePurityCeil = 76963 / 25920000) := by
    unfold k11EarlyPurityFloor k11LatePurityCeil
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hEbnd := density_purity_bounds ρ_early
  have hLbnd := density_purity_bounds ρ_late
  have hE23 : (2 / 3 : ℝ) < purity ρ_early := by
    unfold k11EarlyPurityFloor at hEarly; linarith
  have hL1532 : purity ρ_late < 15 / 32 := by
    unfold k11LatePurityCeil at hLate; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfl_early : flooredRenyi2Bits ρ_early = 0 := by
    unfold flooredRenyi2Bits
    rw [Int.floor_eq_iff]
    simp only [Int.cast_zero, zero_add]
    constructor
    · have hlog_le : Real.log (purity ρ_early) ≤ 0 := Real.log_nonpos (le_of_lt hEbnd.1) hEbnd.2
      exact div_nonneg (neg_nonneg.mpr hlog_le) (le_of_lt hlog2_pos)
    · rw [div_lt_one hlog2_pos]
      have hhalf_lt : (1 / 2 : ℝ) < purity ρ_early := by linarith
      have hlog_gt : Real.log (1 / 2 : ℝ) < Real.log (purity ρ_early) :=
        Real.log_lt_log (by norm_num) hhalf_lt
      rw [one_div, Real.log_inv] at hlog_gt
      linarith
  have hfl_late : 1 ≤ flooredRenyi2Bits ρ_late := by
    unfold flooredRenyi2Bits
    rw [Int.le_floor]
    simp only [Int.cast_one]
    rw [one_le_div hlog2_pos]
    have hlt_half : purity ρ_late < 1 / 2 := by linarith
    have hlog_lt : Real.log (purity ρ_late) < Real.log (1 / 2 : ℝ) :=
      Real.log_lt_log hLbnd.1 hlt_half
    rw [one_div, Real.log_inv] at hlog_lt
    linarith
  exact ⟨hrats, ⟨hE23, hEbnd.2, hLbnd.1, hL1532⟩, ⟨hfl_early, hfl_late, by omega⟩⟩

/-! ### Section 5: `prop:prefix` (2) — Isometric Protected Retrieval Keeping References & Complements -/

/-- Partial trace over the protected output register `Out`, leaving the untouched `(Ref × Comp)`
marginal intact. -/
def partialTraceProtected {RC Out : Type*} [Fintype Out]
    (M : Matrix (RC × Out) (RC × Out) ℂ) : Matrix RC RC ℂ :=
  Matrix.of fun r1 r2 => ∑ o : Out, M (r1, o) (r2, o)

/-- Theorem 5 (`prop:prefix` (2), `thm:history` item 7, `s04.tex:430-448`):
Let `V : Matrix Out In ℂ` be any finite protected-path isometry (`Vᴴ * V = 1`) carrying the
protected registers `(A, flag, F, D)` while acting as the identity on arbitrary untouched
references and complementary systems `RC = Ref × Comp` (`W = I_RC ⊗ V`). Then for EVERY matrix
`ρ, σ : Matrix (RC × In) (RC × In) ℂ` and every readout effect `E : Matrix (RC × In) (RC × In) ℂ`:
1. Exact isometric retrieval: `Wᴴ * (W * ρ * Wᴴ) * W = ρ` (nothing discarded);
2. Exact trace-norm preservation: `traceNorm (W * (ρ - σ) * Wᴴ) = traceNorm (ρ - σ)`;
3. Exact preservation of the reduced `(Ref × Comp)` marginal:
   `partialTraceProtected (W * ρ * Wᴴ) = partialTraceProtected ρ`;
4. Exact readout preservation: `Tr((W * E * Wᴴ) * (W * ρ * Wᴴ)) = Tr(E * ρ)`. -/
theorem fourD_protected_isometric_retrieval_with_refs
    {RC In Out : Type*} [Fintype RC] [DecidableEq RC]
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (V : Matrix Out In ℂ) (hV : Vᴴ * V = 1)
    (ρ σ E : Matrix (RC × In) (RC × In) ℂ) :
    let W : Matrix (RC × Out) (RC × In) ℂ := (1 : Matrix RC RC ℂ) ⊗ₖ V
    Wᴴ * W = 1 ∧
    Wᴴ * (W * ρ * Wᴴ) * W = ρ ∧
    traceNorm (W * (ρ - σ) * Wᴴ) = traceNorm (ρ - σ) ∧
    partialTraceProtected (W * ρ * Wᴴ) = partialTraceProtected ρ ∧
    Matrix.trace ((W * E * Wᴴ) * (W * ρ * Wᴴ)) = Matrix.trace (E * ρ) := by
  dsimp only
  let W : Matrix (RC × Out) (RC × In) ℂ := (1 : Matrix RC RC ℂ) ⊗ₖ V
  have hWhW : Wᴴ * W = 1 := by
    dsimp [W]
    rw [one_kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hV,
      Matrix.one_kronecker_one]
  have hRet : Wᴴ * (W * ρ * Wᴴ) * W = ρ := by
    calc Wᴴ * (W * ρ * Wᴴ) * W
        = (Wᴴ * W) * ρ * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hWhW, Matrix.one_mul, Matrix.mul_one]
  have hIso : traceNorm (W * (ρ - σ) * Wᴴ) = traceNorm (ρ - σ) := by
    apply le_antisymm
    · have h1 := cptp_kraus_traceNorm_le (fun _ : Unit => W)
        (by simpa using hWhW) (ρ - σ)
      simpa using h1
    · -- Dual direction: `traceNorm (ρ - σ) = traceNorm (Wᴴ * (W * (ρ - σ) * Wᴴ) * W)`
      obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (ρ - σ)
      have htr : Matrix.trace ((W * T * Wᴴ) * (W * (ρ - σ) * Wᴴ)) =
          Matrix.trace (T * (ρ - σ)) := by
        calc Matrix.trace ((W * T * Wᴴ) * (W * (ρ - σ) * Wᴴ))
            = Matrix.trace (W * T * (Wᴴ * W) * (ρ - σ) * Wᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (W * (T * (ρ - σ)) * Wᴴ) := by rw [hWhW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Matrix.trace (Wᴴ * (W * (T * (ρ - σ)))) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Wᴴ * W) * (T * (ρ - σ))) := by rw [Matrix.mul_assoc]
          _ = Matrix.trace (T * (ρ - σ)) := by rw [hWhW, Matrix.one_mul]
      have hWTW_norm : ‖W * T * Wᴴ‖ ≤ 1 := by
        have hW_norm : ‖W‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          rw [one_mul]; change ‖Matrix.toLpLin 2 2 W v‖ ≤ ‖v‖; rw [Matrix.toLpLin_apply]
          have hsq : ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [euclid_norm_sq_eq_dot]
            have hdot : dotProduct (star (W *ᵥ v.ofLp)) (W *ᵥ v.ofLp) =
                dotProduct (star v.ofLp) v.ofLp := by
              rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec, hWhW, Matrix.one_mulVec]
            rw [hdot, ← euclid_norm_sq_eq_dot v.ofLp]
          nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ v.ofLp)), norm_nonneg v]
        have hWh_norm : ‖Wᴴ‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]; exact hW_norm
        calc ‖W * T * Wᴴ‖
            ≤ ‖W * T‖ * ‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖W‖ * ‖T‖) * ‖Wᴴ‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * 1 := by
              have h1 : ‖W‖ * ‖T‖ ≤ 1 * 1 :=
                mul_le_mul hW_norm hT (norm_nonneg T) zero_le_one
              exact mul_le_mul h1 hWh_norm (norm_nonneg Wᴴ) (by norm_num)
          _ = 1 := by ring
      calc traceNorm (ρ - σ)
          = (Matrix.trace (T * (ρ - σ))).re := hT_att.symm
        _ = (Matrix.trace ((W * T * Wᴴ) * (W * (ρ - σ) * Wᴴ))).re := by rw [htr]
        _ ≤ ‖W * T * Wᴴ‖ * traceNorm (W * (ρ - σ) * Wᴴ) := trace_pair_le_traceNorm _ _
        _ ≤ 1 * traceNorm (W * (ρ - σ) * Wᴴ) :=
            mul_le_mul_of_nonneg_right hWTW_norm (traceNorm_nonneg_all _)
        _ = traceNorm (W * (ρ - σ) * Wᴴ) := one_mul _
  have hMarg : partialTraceProtected (W * ρ * Wᴴ) = partialTraceProtected ρ := by
    ext r1 r2
    simp only [partialTraceProtected, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, W, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_mul, apply_ite star, star_one, star_zero]
    have hinner : ∀ o : Out,
        (∑ x : RC × In, (∑ y : RC × In,
          (if r1 = y.1 then (1 : ℂ) else 0) * V o y.2 * ρ y x) *
          (star (V o x.2) * (if r2 = x.1 then (1 : ℂ) else 0))) =
        ∑ i1 : In, ∑ i2 : In, (star (V o i2) * V o i1) * ρ (r1, i1) (r2, i2) := by
      intro o
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r2]
      · simp only [↓reduceIte, mul_one]
        have hstep : ∀ i2 : In,
            (∑ y : RC × In, (if r1 = y.1 then (1 : ℂ) else 0) * V o y.2 * ρ y (r2, i2)) *
              star (V o i2) =
            ∑ i1 : In, (star (V o i2) * V o i1) * ρ (r1, i1) (r2, i2) := by
          intro i2
          rw [Fintype.sum_prod_type, Finset.sum_eq_single r1]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i1 _ => by ring
          · intro r _ hr; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep]
        rw [Finset.sum_comm]
      · intro r _ hr; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    calc ∑ o : Out, ∑ i1 : In, ∑ i2 : In, (star (V o i2) * V o i1) * ρ (r1, i1) (r2, i2)
        = ∑ i1 : In, ∑ o : Out, ∑ i2 : In, (star (V o i2) * V o i1) * ρ (r1, i1) (r2, i2) :=
          Finset.sum_comm
      _ = ∑ i1 : In, ∑ i2 : In, (∑ o : Out, star (V o i2) * V o i1) * ρ (r1, i1) (r2, i2) := by
          refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i2 _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i1 : In, ∑ i2 : In, (if i2 = i1 then (1 : ℂ) else 0) * ρ (r1, i1) (r2, i2) := by
          refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
          have h1 := congrFun (congrFun hV i2) i1
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
            congrArg (· * ρ (r1, i1) (r2, i2)) h1
      _ = ∑ i1 : In, ρ (r1, i1) (r2, i1) := by
          refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.sum_eq_single i1]
          · rw [if_pos rfl, one_mul]
          · intro i2 _ hi2; rw [if_neg hi2, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hRead : Matrix.trace ((W * E * Wᴴ) * (W * ρ * Wᴴ)) = Matrix.trace (E * ρ) := by
    calc Matrix.trace ((W * E * Wᴴ) * (W * ρ * Wᴴ))
        = Matrix.trace (W * E * (Wᴴ * W) * ρ * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (W * (E * ρ) * Wᴴ) := by rw [hWhW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Wᴴ * (W * (E * ρ))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Wᴴ * W) * (E * ρ)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (E * ρ) := by rw [hWhW, Matrix.one_mul]
  exact ⟨hWhW, hRet, hIso, hMarg, hRead⟩

/-! ### Section 6: `thm:entropy` (1)–(3) — Symplectic Pullback, Natural-Log `S_vN ≥ S_2`, & Umegaki Relative Entropy -/

/-- Natural-logarithm von Neumann entropy `S_vN(ρ) = -∑_i λ_i log λ_i` (`s04.tex:455-457`). -/
def vnEntropyNat {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) : ℝ :=
  ∑ i : I, Real.negMulLog (ρ.positive.1.eigenvalues i)

/-- Natural-logarithm Rényi-2 entropy `S_2(ρ) = -log Tr(ρ²)` (`s04.tex:455-457`). -/
def renyi2EntropyNat {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) : ℝ :=
  -Real.log (purity ρ)

/-- Eigenbasis transition probabilities `p_{ij} = |⟨w_j, v_i⟩|²` between `ρ` and `σ`. -/
def eigenOverlapProb {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Density I) (i j : I) : ℝ :=
  ‖(σ.positive.1.eigenvectorUnitary.valᴴ * ρ.positive.1.eigenvectorUnitary.val) j i‖ ^ 2

/-- Finite-dimensional Umegaki relative entropy
`D(ρ ‖ σ) = Tr(ρ (log ρ - log σ)) = ∑_i λ_i log λ_i - ∑_{i,j} λ_i p_{ij} log μ_j`.
**Domain scope:** valid on the supported / positive-definite `σ` domain (`∀ j, 0 < ev_σ j`,
using `0 * log 0 = 0` for `ρ`); outside that domain, orthogonal rank-one states evaluate to `0`
under Lean's totalized `Real.log 0 = 0` rather than `+∞`. -/
def umegakiRelEntropy {I : Type*} [Fintype I] [DecidableEq I] (ρ σ : Density I) : ℝ :=
  (∑ i : I, ρ.positive.1.eigenvalues i * Real.log (ρ.positive.1.eigenvalues i)) -
  (∑ i : I, ∑ j : I, ρ.positive.1.eigenvalues i * eigenOverlapProb ρ σ i j *
    Real.log (σ.positive.1.eigenvalues j))

/-- Theorem 6 (`thm:entropy` (1)–(3), `s04.tex:488-502`):
1. **Symplectic Weyl CCR generator pullback (`thm:entropy` (1)):** any symplectic additive
   equivalence `W : H₁ ≃+ H₂` (`σ₂(W u, W v) = σ₁(u, v)`) pulls back any Weyl CCR representation
   `U₂ : H₂ → 𝒜` to a Weyl CCR representation `U₁ = U₂ ∘ W` with equal generator ranges
   `Set.range U₁ = Set.range U₂`;
2. **Compact type-I reader ordinary entropy (`thm:entropy` (2)):**
   `renyi2EntropyNat ρ_rd ≤ vnEntropyNat ρ_rd` unconditionally, and if the supplied purity ceiling
   `purity ρ_rd ≤ Real.exp (-(c_* * a_tr ^ (4 * γ_tr - β_tr)))` holds, then
   `c_* * a_tr ^ (4 * γ_tr - β_tr) ≤ renyi2EntropyNat ρ_rd ≤ vnEntropyNat ρ_rd`;
3. **Finite-dimensional Umegaki relative entropy on supported domain (`thm:entropy` (3)):**
   - Exact self-vanishing: `umegakiRelEntropy ρ_early ρ_early = 0` (establishing early restriction
     equality `ρ_train_early = ρ_comp_early` is a separate physical duty);
   - Klein's inequality: `0 ≤ umegakiRelEntropy ρ_train ρ_comp` for EVERY normalized `ρ_train`
     and EVERY faithful (strictly positive eigenvalue) `ρ_comp`. -/
theorem fourD_compact_reader_entropy_and_umegaki_relative_entropy
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (ρ_rd : Density I) (ρ_early ρ_train ρ_comp : Density J)
    (hcomp_pos : ∀ j : J, 0 < ρ_comp.positive.1.eigenvalues j)
    (a_tr β_tr γ_tr c_star : ℝ)
    (hpur_rd : purity ρ_rd ≤ Real.exp (-(c_star * a_tr ^ (4 * γ_tr - β_tr)))) :
    (∀ {H₁ H₂ 𝒜 : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
      [Ring 𝒜] [Algebra ℂ 𝒜] [Star 𝒜]
      (σ₁ : H₁ → H₁ → ℝ) (σ₂ : H₂ → H₂ → ℝ) (W : H₁ ≃+ H₂),
      (∀ u v, σ₂ (W u) (W v) = σ₁ u v) →
      ∀ (U₂ : H₂ → 𝒜),
      (∀ f g, U₂ f * U₂ g = Complex.exp (-Complex.I * ((σ₂ f g / 2 : ℝ) : ℂ)) • U₂ (f + g)) →
      U₂ 0 = 1 → (∀ f, U₂ (-f) = star (U₂ f)) →
      let U₁ := fun f => U₂ (W f)
      (∀ f g, U₁ f * U₁ g = Complex.exp (-Complex.I * ((σ₁ f g / 2 : ℝ) : ℂ)) • U₁ (f + g)) ∧
      U₁ 0 = 1 ∧ (∀ f, U₁ (-f) = star (U₁ f)) ∧ Set.range U₁ = Set.range U₂) ∧
    (renyi2EntropyNat ρ_rd ≤ vnEntropyNat ρ_rd ∧
      c_star * a_tr ^ (4 * γ_tr - β_tr) ≤ renyi2EntropyNat ρ_rd ∧
      c_star * a_tr ^ (4 * γ_tr - β_tr) ≤ vnEntropyNat ρ_rd) ∧
    (umegakiRelEntropy ρ_early ρ_early = 0 ∧
      0 ≤ umegakiRelEntropy ρ_train ρ_comp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H₁ H₂ 𝒜 _ _ _ _ _ σ₁ σ₂ W hσ U₂ hCCR h0 hstar
    dsimp only
    refine ⟨fun f g => by rw [hCCR (W f) (W g), hσ f g, ← map_add],
      by rw [map_zero, h0], fun f => by rw [map_neg, hstar (W f)], ?_⟩
    ext a; constructor
    · rintro ⟨f, rfl⟩; exact ⟨W f, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨W.symm g, by simp⟩
  · -- Natural-log S_vN ≥ S_2
    have hP_pos : 0 < purity ρ_rd := (density_purity_bounds ρ_rd).1
    have hS2_le_Svn : renyi2EntropyNat ρ_rd ≤ vnEntropyNat ρ_rd := by
      unfold renyi2EntropyNat vnEntropyNat
      set P : ℝ := purity ρ_rd
      have hP_eq : P = ∑ i : I, (ρ_rd.positive.1.eigenvalues i) ^ 2 :=
        density_purity_eq_sum_sq_eigenvalues ρ_rd
      have hsum1 := density_sum_eigenvalues_eq_one ρ_rd
      have hterm : ∀ i : I,
          ρ_rd.positive.1.eigenvalues i * Real.log (ρ_rd.positive.1.eigenvalues i) -
            ρ_rd.positive.1.eigenvalues i * Real.log P ≤
          (ρ_rd.positive.1.eigenvalues i) ^ 2 / P - ρ_rd.positive.1.eigenvalues i := by
        intro i
        set evi := ρ_rd.positive.1.eigenvalues i
        by_cases h0 : evi = 0
        · simp [h0]
        · have hpos : 0 < evi := lt_of_le_of_ne (ρ_rd.positive.eigenvalues_nonneg i) (Ne.symm h0)
          have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpos hP_pos)
          rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hP_pos)] at hlog_le
          have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hpos)
          calc evi * Real.log evi - evi * Real.log P
              = evi * (Real.log evi - Real.log P) := by ring
            _ ≤ evi * (evi / P - 1) := hmul
            _ = evi ^ 2 / P - evi := by ring
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        hsum1, one_mul, ← hP_eq, div_self (ne_of_gt hP_pos), sub_self] at hsum_le
      have hneg_sum : ∑ i : I, Real.negMulLog (ρ_rd.positive.1.eigenvalues i) =
          -(∑ i : I, ρ_rd.positive.1.eigenvalues i * Real.log (ρ_rd.positive.1.eigenvalues i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by unfold Real.negMulLog; ring
      linarith
    have hS2_ge : c_star * a_tr ^ (4 * γ_tr - β_tr) ≤ renyi2EntropyNat ρ_rd := by
      unfold renyi2EntropyNat
      have hlog := Real.log_le_log hP_pos hpur_rd
      rw [Real.log_exp] at hlog
      linarith
    exact ⟨hS2_le_Svn, hS2_ge, hS2_ge.trans hS2_le_Svn⟩
  · -- Umegaki D(ρ_early ‖ ρ_early) = 0 and Klein's inequality D(ρ_train ‖ ρ_comp) ≥ 0
    have hD_self : umegakiRelEntropy ρ_early ρ_early = 0 := by
      unfold umegakiRelEntropy eigenOverlapProb
      have hQQ : ρ_early.positive.1.eigenvectorUnitary.valᴴ *
          ρ_early.positive.1.eigenvectorUnitary.val = 1 :=
        ρ_early.positive.1.eigenvectorUnitary.property.1
      simp_rw [hQQ]
      have hinner : ∀ i : J,
          (∑ j : J, ρ_early.positive.1.eigenvalues i * ‖(1 : Matrix J J ℂ) j i‖ ^ 2 *
            Real.log (ρ_early.positive.1.eigenvalues j)) =
          ρ_early.positive.1.eigenvalues i * Real.log (ρ_early.positive.1.eigenvalues i) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, sub_self]
    -- Klein's inequality: D(ρ_train ‖ ρ_comp) ≥ 0
    have hD_nn : 0 ≤ umegakiRelEntropy ρ_train ρ_comp := by
      unfold umegakiRelEntropy
      let Q_t := ρ_train.positive.1.eigenvectorUnitary
      let Q_c := ρ_comp.positive.1.eigenvectorUnitary
      have hQt_l : Q_t.valᴴ * Q_t.val = 1 := Q_t.property.1
      have hQt_r : Q_t.val * Q_t.valᴴ = 1 := Q_t.property.2
      have hQc_l : Q_c.valᴴ * Q_c.val = 1 := Q_c.property.1
      have hQc_r : Q_c.val * Q_c.valᴴ = 1 := Q_c.property.2
      let U : Matrix J J ℂ := Q_c.valᴴ * Q_t.val
      have hUhU : Uᴴ * U = 1 := by
        dsimp [U]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc Q_t.valᴴ * Q_c.val * (Q_c.valᴴ * Q_t.val)
            = Q_t.valᴴ * (Q_c.val * Q_c.valᴴ) * Q_t.val := by simp only [Matrix.mul_assoc]
          _ = Q_t.valᴴ * Q_t.val := by rw [hQc_r, Matrix.mul_one]
          _ = 1 := hQt_l
      have hUUh : U * Uᴴ = 1 := by
        dsimp [U]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc Q_c.valᴴ * Q_t.val * (Q_t.valᴴ * Q_c.val)
            = Q_c.valᴴ * (Q_t.val * Q_t.valᴴ) * Q_c.val := by simp only [Matrix.mul_assoc]
          _ = Q_c.valᴴ * Q_c.val := by rw [hQt_r, Matrix.mul_one]
          _ = 1 := hQc_l
      have hp_col : ∀ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j = 1 := by
        intro i
        have h1 := congrArg Complex.re (congrFun (congrFun hUhU i) i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          Complex.one_re, Complex.re_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => ?_
        change ‖U j i‖ ^ 2 = (star (U j i) * U j i).re
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      have hp_row : ∀ j : J, ∑ i : J, eigenOverlapProb ρ_train ρ_comp i j = 1 := by
        intro j
        have h1 := congrArg Complex.re (congrFun (congrFun hUUh j) j)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
          Complex.one_re, Complex.re_sum] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖U j i‖ ^ 2 = (U j i * star (U j i)).re
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      have hpt : ∀ i j : J,
          ρ_train.positive.1.eigenvalues i - ρ_comp.positive.1.eigenvalues j ≤
          ρ_train.positive.1.eigenvalues i * Real.log (ρ_train.positive.1.eigenvalues i) -
            ρ_train.positive.1.eigenvalues i * Real.log (ρ_comp.positive.1.eigenvalues j) := by
        intro i j
        set evi := ρ_train.positive.1.eigenvalues i
        set evj := ρ_comp.positive.1.eigenvalues j
        have hj_pos : 0 < evj := hcomp_pos j
        by_cases h0 : evi = 0
        · simp only [h0, zero_sub, zero_mul, sub_zero]; linarith
        · have hi_pos : 0 < evi :=
            lt_of_le_of_ne (ρ_train.positive.eigenvalues_nonneg i) (Ne.symm h0)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hi_pos)
          rw [Real.log_div (ne_of_gt hj_pos) (ne_of_gt hi_pos)] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hi_pos)
          have hdiv : evi * (evj / evi - 1) = evj - evi := by field_simp [ne_of_gt hi_pos]
          linarith
      have hsum_ge :
          (∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
            (ρ_train.positive.1.eigenvalues i - ρ_comp.positive.1.eigenvalues j)) ≤
          (∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
            (ρ_train.positive.1.eigenvalues i * Real.log (ρ_train.positive.1.eigenvalues i) -
              ρ_train.positive.1.eigenvalues i * Real.log (ρ_comp.positive.1.eigenvalues j))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hpt i j) (sq_nonneg _)
      have hlhs0 :
          (∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
            (ρ_train.positive.1.eigenvalues i - ρ_comp.positive.1.eigenvalues j)) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : (∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
            ρ_train.positive.1.eigenvalues i) = 1 := by
          calc ∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
                ρ_train.positive.1.eigenvalues i
              = ∑ i : J, (∑ j : J, eigenOverlapProb ρ_train ρ_comp i j) *
                ρ_train.positive.1.eigenvalues i :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ i : J, ρ_train.positive.1.eigenvalues i := by
                refine Finset.sum_congr rfl fun i _ => by rw [hp_col i, one_mul]
            _ = 1 := density_sum_eigenvalues_eq_one ρ_train
        have h2 : (∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
            ρ_comp.positive.1.eigenvalues j) = 1 := by
          rw [Finset.sum_comm]
          calc ∑ j : J, ∑ i : J, eigenOverlapProb ρ_train ρ_comp i j *
                ρ_comp.positive.1.eigenvalues j
              = ∑ j : J, (∑ i : J, eigenOverlapProb ρ_train ρ_comp i j) *
                ρ_comp.positive.1.eigenvalues j :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ j : J, ρ_comp.positive.1.eigenvalues j := by
                refine Finset.sum_congr rfl fun j _ => by rw [hp_row j, one_mul]
            _ = 1 := density_sum_eigenvalues_eq_one ρ_comp
        linarith
      have hrhs_eq :
          (∑ i : J, ∑ j : J, eigenOverlapProb ρ_train ρ_comp i j *
            (ρ_train.positive.1.eigenvalues i * Real.log (ρ_train.positive.1.eigenvalues i) -
              ρ_train.positive.1.eigenvalues i * Real.log (ρ_comp.positive.1.eigenvalues j))) =
          (∑ i : J, ρ_train.positive.1.eigenvalues i * Real.log (ρ_train.positive.1.eigenvalues i)) -
          (∑ i : J, ∑ j : J, ρ_train.positive.1.eigenvalues i * eigenOverlapProb ρ_train ρ_comp i j *
            Real.log (ρ_comp.positive.1.eigenvalues j)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, hp_col i, one_mul]
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    exact ⟨hD_self, hD_nn⟩

/-! ### Section 7: `thm:entropy` (4) (`K13`, `app_c.tex:66-77`) — Tied Exponents & Asymptotics -/

/-- Tied train exponents `(β_tr, γ_tr) = (1/100, 9/4000)`. -/
def k13BetaTr : ℝ := 1 / 100
def k13GammaTr : ℝ := 9 / 4000

/-- Theorem 7 (`thm:entropy` (4), `K13`, `s04.tex:48-50, 513-525`, `app_c.tex:66-77`):
1. Exact exponent inequalities and identities:
   `0 < β_tr < 8/141`, `2 β_tr / 9 < γ_tr < β_tr / 4`,
   `8/3 - 47 β_tr = 659/300 > 0`, `4 γ_tr - β_tr = -1/1000 < 0`;
2. As `a_tr → 0^+` (`nhdsWithin 0 (Set.Ioi 0)`):
   - Train source cost `a_tr ^ (8/3 - 47 β_tr) = a_tr ^ (659/300) → 0`;
   - Physical mass scale `M(a_tr) = √(8π / c_ε) * a_tr ^ (-4/3) → +∞` (`c_ε > 0`);
   - Compact reader entropy lower bound `c_* * a_tr ^ (-1/1000) → +∞` (`c_* > 0`);
   - Araki relative entropy lower bound `(1/2) * c_4 * a_tr ^ (-1/1000) → +∞` (`c_4 > 0`);
3. Wrong-sign negative control (`s04.tex:520-522`): for any `β, γ` with `4 γ - β > 0` and any `c`,
   `c * a_tr ^ (4 γ - β) → 0` as `a_tr → 0^+`. -/
theorem fourD_tied_exponents_k13_and_asymptotics
    (c_eps c_star c_4 : ℝ) (hceps : 0 < c_eps) (hcstar : 0 < c_star) (hc4 : 0 < c_4) :
    (0 < k13BetaTr ∧ k13BetaTr < 8 / 141 ∧
      2 * k13BetaTr / 9 < k13GammaTr ∧ k13GammaTr < k13BetaTr / 4 ∧
      (8 / 3 : ℝ) - 47 * k13BetaTr = 659 / 300 ∧
      4 * k13GammaTr - k13BetaTr = -1 / 1000) ∧
    Filter.Tendsto (fun a : ℝ => a ^ ((8 / 3 : ℝ) - 47 * k13BetaTr))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto (fun a : ℝ => Real.sqrt (8 * Real.pi / c_eps) * a ^ (-4 / 3 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (fun a : ℝ => c_star * a ^ (4 * k13GammaTr - k13BetaTr))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (fun a : ℝ => (1 / 2 : ℝ) * c_4 * a ^ (4 * k13GammaTr - k13BetaTr))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    (∀ (β γ c : ℝ), 0 < 4 * γ - β →
      Filter.Tendsto (fun a : ℝ => c * a ^ (4 * γ - β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  have hexp : 0 < k13BetaTr ∧ k13BetaTr < 8 / 141 ∧
      2 * k13BetaTr / 9 < k13GammaTr ∧ k13GammaTr < k13BetaTr / 4 ∧
      (8 / 3 : ℝ) - 47 * k13BetaTr = 659 / 300 ∧
      4 * k13GammaTr - k13BetaTr = -1 / 1000 := by
    unfold k13BetaTr k13GammaTr
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpos_rpow_zero : ∀ p : ℝ, 0 < p →
      Filter.Tendsto (fun a : ℝ => a ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro p hp
    have hcont := (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr (le_of_lt hp))).tendsto
    rw [Real.zero_rpow (ne_of_gt hp)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hneg_rpow_top : ∀ p : ℝ, p < 0 →
      Filter.Tendsto (fun a : ℝ => a ^ p) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    intro p hp
    have hpos : 0 < -p := by linarith
    have hto0 : Filter.Tendsto (fun a : ℝ => a ^ (-p))
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hpos_rpow_zero (-p) hpos, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact Real.rpow_pos_of_pos ha (-p)
    have hinv := Filter.Tendsto.comp tendsto_inv_nhdsGT_zero hto0
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    change (a ^ (-p))⁻¹ = a ^ p
    rw [← Real.rpow_neg (le_of_lt ha), neg_neg]
  have hcost : Filter.Tendsto (fun a : ℝ => a ^ ((8 / 3 : ℝ) - 47 * k13BetaTr))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [hexp.2.2.2.2.1]
    exact hpos_rpow_zero (659 / 300) (by norm_num)
  have hM : Filter.Tendsto (fun a : ℝ => Real.sqrt (8 * Real.pi / c_eps) * a ^ (-4 / 3 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    have hcoeff : 0 < Real.sqrt (8 * Real.pi / c_eps) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) Real.pi_pos) hceps)
    exact Filter.Tendsto.const_mul_atTop hcoeff (hneg_rpow_top (-4 / 3) (by norm_num))
  have hEnt1 : Filter.Tendsto (fun a : ℝ => c_star * a ^ (4 * k13GammaTr - k13BetaTr))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [hexp.2.2.2.2.2]
    exact Filter.Tendsto.const_mul_atTop hcstar (hneg_rpow_top (-1 / 1000) (by norm_num))
  have hEnt2 : Filter.Tendsto (fun a : ℝ => (1 / 2 : ℝ) * c_4 * a ^ (4 * k13GammaTr - k13BetaTr))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [hexp.2.2.2.2.2]
    exact Filter.Tendsto.const_mul_atTop (by positivity) (hneg_rpow_top (-1 / 1000) (by norm_num))
  have hCtrl : ∀ (β γ c : ℝ), 0 < 4 * γ - β →
      Filter.Tendsto (fun a : ℝ => c * a ^ (4 * γ - β))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro β γ c hp
    simpa [mul_zero] using (hpos_rpow_zero (4 * γ - β) hp).const_mul c
  exact ⟨hexp, hcost, hM, hEnt1, hEnt2, hCtrl⟩

/-! ### Section 8: `app_c.tex:35-60, 97-98`, `thm:entropy` (5) (`K14`) — 11-Stage DAG & Spectator Cap -/

/-- Computable Bool adjacency for the 11-stage choice DAG (`0:"1", ..., 6:"7a", 7:"7b",
8:"7c", 9:"8", 10:"9"`), with exactly 31 forward dependency edges. -/
def stageEdgeBool (u v : Fin 11) : Bool :=
  match v.val with
  | 0  => false
  | 1  => u.val == 0
  | 2  => u.val == 1
  | 3  => u.val == 1 || u.val == 2
  | 4  => u.val == 0 || u.val == 2 || u.val == 3
  | 5  => u.val == 2 || u.val == 3 || u.val == 4
  | 6  => u.val == 2 || u.val == 4 || u.val == 5
  | 7  => u.val == 2 || u.val == 6
  | 8  => u.val == 2 || u.val == 6 || u.val == 7
  | 9  => decide (u.val < 9)
  | 10 => u.val == 4 || u.val == 7 || u.val == 8 || u.val == 9
  | _  => false

/-- Exact 11-stage predecessor relation (`u → v` means stage `v` reads stage `u`). -/
def stageEdge (u v : Fin 11) : Prop :=
  stageEdgeBool u v = true

instance : DecidableRel stageEdge := fun u v =>
  inferInstanceAs (Decidable (stageEdgeBool u v = true))

/-- Adding one directed edge `a → b` to `stageEdge` for backward-edge cycle controls. -/
def stageEdgeWith (a b u v : Fin 11) : Prop :=
  stageEdge u v ∨ (u = a ∧ v = b)

/-- Theorem 8 (`app_c.tex:35-60, 97-98`, `thm:entropy` (5), `K14`):
1. The 11-stage parameter choice graph has exactly `31` directed edges;
2. Every edge strictly increases rank (`stageEdge u v → u < v`), so its transitive closure is
   strictly increasing and the graph is acyclic (`∀ i, ¬ Relation.TransGen stageEdge i i`);
3. Adding any one of the four tested backward edges (`9→5` i.e. `10→4`, `7b→7a` i.e. `7→6`,
   `7c→7b` i.e. `8→7`, `8→7c` i.e. `9→8`) closes an explicit directed cycle;
4. Protected-reader `K14` spectator cap: given a finite CQ family `(ρ0, ρ1, X)` with guarded
   block equality `hguard : ∀ c, ρ1 c = ρ0 c`, baseline distance `≤ e_base`, and spectator
   non-vacuum defect `≤ k δ ≤ (1/1025)²`, proves `a_{k,δ} = √(kδ) + kδ/2 < 1/1024` and CQ
   distance `≤ e_base + a_{k,δ}` via
   `TerminalFieldPreservation.terminal_full_catalogue_cq_ledger_and_spectator_cap`. -/
theorem fourD_eleven_stage_choice_dag_and_spectator_k14
    {C B Spec : Type*} [Fintype C] [Fintype B] [DecidableEq B] [Fintype Spec] [DecidableEq Spec]
    (s0 : Spec) (ρ0 ρ1 : C → Matrix (B × Spec) (B × Spec) ℂ) (X : C → Matrix B B ℂ)
    (k : ℕ) (δ e_base : ℝ)
    (hguard : ∀ c, ρ1 c = ρ0 c)
    (hρ0_psd : ∀ c, (ρ0 c).PosSemidef)
    (hρ0_tr : (∑ c : C, (ρ0 c).trace.re) = 1)
    (hvac_def : 1 - (∑ c : C, ∑ b : B, (ρ0 c (b, s0) (b, s0)).re) ≤ (k : ℝ) * δ)
    (hbase : (1 / 2 : ℝ) * ∑ c : C, traceNorm (partialTraceSpec (ρ0 c) - X c) ≤ e_base)
    (hocc_le : (k : ℝ) * δ ≤ (1 / 1025 : ℝ) ^ 2) :
    ((Finset.univ.filter fun p : Fin 11 × Fin 11 => stageEdgeBool p.1 p.2 = true).card = 31 ∧
      (∀ u v : Fin 11, stageEdge u v → u < v) ∧
      (∀ i : Fin 11, ¬ Relation.TransGen stageEdge i i) ∧
      Relation.TransGen (stageEdgeWith 10 4) 10 10 ∧
      Relation.TransGen (stageEdgeWith 7 6) 7 7 ∧
      Relation.TransGen (stageEdgeWith 8 7) 8 8 ∧
      Relation.TransGen (stageEdgeWith 9 8) 9 9) ∧
    (let a_kd := Real.sqrt ((k : ℝ) * δ) + ((k : ℝ) * δ) / 2;
      a_kd < 1 / 1024 ∧
      (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ1 c - X c ⊗ₖ vacProj s0) ≤ e_base + a_kd) := by
  have hcard : (Finset.univ.filter fun p : Fin 11 × Fin 11 => stageEdgeBool p.1 p.2 = true).card = 31 := by
    decide
  have hmono : ∀ u v : Fin 11, stageEdge u v → u < v := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [stageEdge, stageEdgeBool] at h ⊢
  have htrans_lt : ∀ {u v : Fin 11}, Relation.TransGen stageEdge u v → u < v := by
    intro u v h
    induction h with
    | single huv => exact hmono _ _ huv
    | tail _ hbc ih => exact lt_trans ih (hmono _ _ hbc)
  have hacyc : ∀ i : Fin 11, ¬ Relation.TransGen stageEdge i i := fun i h =>
    lt_irrefl i (htrans_lt h)
  -- Explicit directed cycle witnesses for each of the 4 backward edges:
  have hcyc1 : Relation.TransGen (stageEdgeWith 10 4) 10 10 := by
    have e1 : stageEdgeWith 10 4 10 4 := Or.inr ⟨rfl, rfl⟩
    have e2 : stageEdgeWith 10 4 4 5 := Or.inl rfl
    have e3 : stageEdgeWith 10 4 5 6 := Or.inl rfl
    have e4 : stageEdgeWith 10 4 6 7 := Or.inl rfl
    have e5 : stageEdgeWith 10 4 7 10 := Or.inl rfl
    exact ((((Relation.TransGen.single e1).tail e2).tail e3).tail e4).tail e5
  have hcyc2 : Relation.TransGen (stageEdgeWith 7 6) 7 7 := by
    have e1 : stageEdgeWith 7 6 7 6 := Or.inr ⟨rfl, rfl⟩
    have e2 : stageEdgeWith 7 6 6 7 := Or.inl rfl
    exact (Relation.TransGen.single e1).tail e2
  have hcyc3 : Relation.TransGen (stageEdgeWith 8 7) 8 8 := by
    have e1 : stageEdgeWith 8 7 8 7 := Or.inr ⟨rfl, rfl⟩
    have e2 : stageEdgeWith 8 7 7 8 := Or.inl rfl
    exact (Relation.TransGen.single e1).tail e2
  have hcyc4 : Relation.TransGen (stageEdgeWith 9 8) 9 9 := by
    have e1 : stageEdgeWith 9 8 9 8 := Or.inr ⟨rfl, rfl⟩
    have e2 : stageEdgeWith 9 8 8 9 := Or.inl rfl
    exact (Relation.TransGen.single e1).tail e2
  have hK14 := terminal_full_catalogue_cq_ledger_and_spectator_cap
    s0 ρ1 ρ0 X k δ e_base hguard hρ0_psd hρ0_tr hvac_def hbase hocc_le
  exact ⟨⟨hcard, hmono, hacyc, hcyc1, hcyc2, hcyc3, hcyc4⟩, hK14⟩

/-! ### Section 9: Master Return Theorem -/

/-- Theorem 9 (Master bundle for `thm:bell`, `prop:priorread` + finite-Kraus Appendix C.5,
`prop:prefix`, `thm:entropy`, `K10`–`K14`, and Appendix C.2):
Bundles the separate finite readout, projection, finite-Kraus serial-comparison, prefix-purity,
protected isometric retrieval, compact-reader/Umegaki entropy, scalar tied-exponent limits (which
do not identify a common 4D physical family), 11-stage DAG, and `K14` spectator bounds into one
exported declaration. The Weyl CCR generator pullback is exported separately in Theorem 6, and `M`,
the Bell/serial inputs, and the entropy densities are supplied independently. -/
theorem four_d_history_readouts_master_return
    -- Early Bell (`thm:bell`, `K10`)
    {I_b : Type*} [Fintype I_b] [DecidableEq I_b]
    (ρ_b : Density I_b) (E_yes : Matrix I_b I_b ℂ)
    (hE0 : E_yes.PosSemidef) (hE1 : (1 - E_yes).PosSemidef)
    (e_cap e_impl : ℝ) (hcap : e_cap ≤ 7 / 250) (himpl : e_impl ≤ 33 / 64000)
    (hp_yes : 1199 / 1620 - e_cap - e_impl < (Matrix.trace (E_yes * ρ_b.matrix)).re)
    (M τ_norm : ℝ) (hM : 0 < M) (hτ : τ_norm < 21 / 100)
    -- Imperfect serial Bell comparison (`prop:priorread` + finite-Kraus Appendix C.5, zero unpaid ideal ceiling)
    {R_s κ_s Out_s : Type*}
    [Fintype R_s] [DecidableEq R_s] [Fintype κ_s] [Fintype Out_s] [DecidableEq Out_s]
    (ρ_s_in : Density (R_s × Fin 16))
    (ρ_s_phys : Fin 2 → Matrix (R_s × Fin 16) (R_s × Fin 16) ℂ)
    (hρsp_tr : (∑ z : Fin 2, (ρ_s_phys z).trace.re) = 1)
    (K_s : κ_s → Matrix Out_s (R_s × Fin 16) ℂ) (hKs : ∑ k : κ_s, (K_s k)ᴴ * K_s k = 1)
    (out_pp : Fin 2 → Matrix Out_s Out_s ℂ)
    (hout_pp_tr : (∑ z : Fin 2, (out_pp z).trace.re) = 1)
    (E_s_yes : Fin 2 → Matrix Out_s Out_s ℂ)
    (hEs0 : ∀ z, (E_s_yes z).PosSemidef) (hEs1 : ∀ z, (1 - E_s_yes z).PosSemidef)
    (hHeis_s : ∀ z : Fin 2, ∑ k : κ_s, (K_s k)ᴴ * E_s_yes z * K_s k =
      (1 : Matrix R_s R_s ℂ) ⊗ₖ bellYesEffect16)
    (ε_Z ε_B : ℝ)
    (hZ_s : (1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm (ρ_s_phys z - idealPriorZBlocks ρ_s_in z) ≤ ε_Z)
    (hB_s : (1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm (out_pp z - ∑ k : κ_s, K_s k * ρ_s_phys z * (K_s k)ᴴ) ≤ ε_B)
    -- Ordered bare prefixes (`prop:prefix` (1), `K11`)
    {I_e I_l : Type*} [Fintype I_e] [DecidableEq I_e] [Fintype I_l] [DecidableEq I_l]
    (ρ_early : Density I_e) (ρ_late : Density I_l)
    (hEarly : k11EarlyPurityFloor < purity ρ_early)
    (hLate : purity ρ_late < k11LatePurityCeil)
    -- Protected retrieval (`prop:prefix` (2))
    {RC In Out : Type*} [Fintype RC] [DecidableEq RC]
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (V : Matrix Out In ℂ) (hV : Vᴴ * V = 1)
    (ρ_prot σ_prot E_prot : Matrix (RC × In) (RC × In) ℂ)
    -- Compact reader & Umegaki (`thm:entropy` (2)–(4), `K13`)
    {I_rd J_ent : Type*} [Fintype I_rd] [DecidableEq I_rd] [Fintype J_ent] [DecidableEq J_ent]
    (ρ_rd : Density I_rd) (ρ_cut0 ρ_train ρ_comp : Density J_ent)
    (hcomp_pos : ∀ j : J_ent, 0 < ρ_comp.positive.1.eigenvalues j)
    (a_tr c_eps c_star c_4 : ℝ)
    (hceps : 0 < c_eps) (hcstar : 0 < c_star) (hc4 : 0 < c_4)
    (hpur_rd : purity ρ_rd ≤ Real.exp (-(c_star * a_tr ^ (4 * k13GammaTr - k13BetaTr))))
    -- Protected-reader `K14` spectator family (`thm:entropy` (5))
    {C B Spec : Type*} [Fintype C] [Fintype B] [DecidableEq B] [Fintype Spec] [DecidableEq Spec]
    (s0 : Spec) (ρ0 ρ1 : C → Matrix (B × Spec) (B × Spec) ℂ) (X : C → Matrix B B ℂ)
    (k : ℕ) (δ e_base : ℝ)
    (hguard : ∀ c, ρ1 c = ρ0 c) (hρ0_psd : ∀ c, (ρ0 c).PosSemidef)
    (hρ0_tr : (∑ c : C, (ρ0 c).trace.re) = 1)
    (hvac_def : 1 - (∑ c : C, ∑ b : B, (ρ0 c (b, s0) (b, s0)).re) ≤ (k : ℝ) * δ)
    (hbase : (1 / 2 : ℝ) * ∑ c : C, traceNorm (partialTraceSpec (ρ0 c) - X c) ≤ e_base)
    (hocc_le : (k : ℝ) * δ ≤ (1 / 1025 : ℝ) ^ 2) :
    -- 1. K10 Bell YES & 0.21M clock
    ((7 / 10 : ℝ) < k10BellYesFloor ∧
      k10BellYesFloor < (Matrix.trace (E_yes * ρ_b.matrix)).re ∧
      M * τ_norm < (21 / 100 : ℝ) * M) ∧
    -- 2. K12 ideal prior-Z projection & arbitrary-reference ≤ 1/2 ceiling + finite-Kraus Appendix C.5 imperfect serial ceiling (unconditionally discharging YES_ii ≤ 1/2)
    (priorZGapProj16.PosSemidef ∧
      (∀ {R : Type*} [Fintype R] [DecidableEq R] (ρ : Density (R × Fin 16)),
        (Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16) * ρ.matrix)).re ≤ 1 / 2) ∧
      (∑ z : Fin 2, (Matrix.trace (E_s_yes z * (∑ k : κ_s, K_s k * idealPriorZBlocks ρ_s_in z * (K_s k)ᴴ))).re ≤ 1 / 2) ∧
      ((1 / 2 : ℝ) * ∑ z : Fin 2, traceNorm
        ((∑ k : κ_s, K_s k * ρ_s_phys z * (K_s k)ᴴ) - (∑ k : κ_s, K_s k * idealPriorZBlocks ρ_s_in z * (K_s k)ᴴ)) ≤ ε_Z) ∧
      (∑ z : Fin 2, (Matrix.trace (E_s_yes z * out_pp z)).re ≤ 1 / 2 + ε_Z + ε_B)) ∧
    -- 3. K11 bare prefix purities & floored base-2 Rényi-2 ordering
    ((2 / 3 : ℝ) < purity ρ_early ∧ purity ρ_late < 15 / 32 ∧
      flooredRenyi2Bits ρ_early = 0 ∧ 1 ≤ flooredRenyi2Bits ρ_late) ∧
    -- 4. Protected isometric retrieval keeping Ref × Comp intact
    (let W := (1 : Matrix RC RC ℂ) ⊗ₖ V;
      Wᴴ * (W * ρ_prot * Wᴴ) * W = ρ_prot ∧
      traceNorm (W * (ρ_prot - σ_prot) * Wᴴ) = traceNorm (ρ_prot - σ_prot) ∧
      partialTraceProtected (W * ρ_prot * Wᴴ) = partialTraceProtected ρ_prot ∧
      Matrix.trace ((W * E_prot * Wᴴ) * (W * ρ_prot * Wᴴ)) = Matrix.trace (E_prot * ρ_prot)) ∧
    -- 5. Compact-reader & Umegaki relative entropy + K13 scalar limits
    (c_star * a_tr ^ (-1 / 1000 : ℝ) ≤ renyi2EntropyNat ρ_rd ∧
      renyi2EntropyNat ρ_rd ≤ vnEntropyNat ρ_rd ∧
      umegakiRelEntropy ρ_cut0 ρ_cut0 = 0 ∧
      0 ≤ umegakiRelEntropy ρ_train ρ_comp ∧
      Filter.Tendsto (fun a : ℝ => a ^ (659 / 300 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun a : ℝ => Real.sqrt (8 * Real.pi / c_eps) * a ^ (-4 / 3 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (fun a : ℝ => c_star * a ^ (-1 / 1000 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (fun a : ℝ => (1 / 2 : ℝ) * c_4 * a ^ (-1 / 1000 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    -- 6. 11-stage DAG acyclicity + K14 spectator cap
    ((∀ i : Fin 11, ¬ Relation.TransGen stageEdge i i) ∧
      Real.sqrt ((k : ℝ) * δ) + ((k : ℝ) * δ) / 2 < 1 / 1024 ∧
      (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ1 c - X c ⊗ₖ vacProj s0) ≤
        e_base + (Real.sqrt ((k : ℝ) * δ) + ((k : ℝ) * δ) / 2)) := by
  have h1 := fourD_early_bell_k10_and_proper_time ρ_b E_yes hE0 hE1 e_cap e_impl
    hcap himpl hp_yes M τ_norm hM hτ
  have h2 := fourD_ideal_prior_z_read_projection_k12
  have h3 := fourD_imperfect_serial_bell_comparison
    ρ_s_in ρ_s_phys hρsp_tr K_s hKs out_pp hout_pp_tr E_s_yes hEs0 hEs1 hHeis_s
    ε_Z ε_B hZ_s hB_s
  have h4 := fourD_ordered_prefix_purities_and_floored_entropy_k11 ρ_early ρ_late hEarly hLate
  have h5 := fourD_protected_isometric_retrieval_with_refs V hV ρ_prot σ_prot E_prot
  have h6 := fourD_compact_reader_entropy_and_umegaki_relative_entropy.{_, _, 0, 0, 0}
    ρ_rd ρ_cut0 ρ_train ρ_comp hcomp_pos a_tr k13BetaTr k13GammaTr c_star hpur_rd
  have h7 := fourD_tied_exponents_k13_and_asymptotics c_eps c_star c_4 hceps hcstar hc4
  have h8 := fourD_eleven_stage_choice_dag_and_spectator_k14
    s0 ρ0 ρ1 X k δ e_base hguard hρ0_psd hρ0_tr hvac_def hbase hocc_le
  have hexp_src : (8 / 3 : ℝ) - 47 * k13BetaTr = 659 / 300 := h7.1.2.2.2.2.1
  have hexp_ent : 4 * k13GammaTr - k13BetaTr = -1 / 1000 := h7.1.2.2.2.2.2
  have h6_s2 : c_star * a_tr ^ (-1 / 1000 : ℝ) ≤ renyi2EntropyNat ρ_rd := by
    rw [← hexp_ent]; exact h6.2.1.2.1
  have h7_src : Filter.Tendsto (fun a : ℝ => a ^ (659 / 300 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [hexp_src] using h7.2.1
  have h7_ent1 : Filter.Tendsto (fun a : ℝ => c_star * a ^ (-1 / 1000 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [hexp_ent] using h7.2.2.2.1
  have h7_ent2 : Filter.Tendsto (fun a : ℝ => (1 / 2 : ℝ) * c_4 * a ^ (-1 / 1000 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [hexp_ent] using h7.2.2.2.2.1
  refine ⟨⟨h1.1.2.2, h1.2.1.1, h1.2.2.1⟩,
    ⟨h2.1.2.2.1, fun ρ => (h2.2.1 ρ).2, h3.2.1, h3.2.2.1, h3.2.2.2⟩,
    ⟨h4.2.1.1, h4.2.1.2.2.2, h4.2.2.1, h4.2.2.2.1⟩,
    ⟨h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2⟩,
    ⟨h6_s2, h6.2.1.1, h6.2.2.1, h6.2.2.2, h7_src, h7.2.2.1, h7_ent1, h7_ent2⟩,
    ⟨h8.1.2.2.1, h8.2.1, h8.2.2⟩⟩

#print axioms fourD_early_bell_k10_and_proper_time
#print axioms fourD_ideal_prior_z_read_projection_k12
#print axioms fourD_imperfect_serial_bell_comparison
#print axioms fourD_ordered_prefix_purities_and_floored_entropy_k11
#print axioms fourD_protected_isometric_retrieval_with_refs
#print axioms fourD_compact_reader_entropy_and_umegaki_relative_entropy
#print axioms fourD_tied_exponents_k13_and_asymptotics
#print axioms fourD_eleven_stage_choice_dag_and_spectator_k14
#print axioms four_d_history_readouts_master_return

end SixBirdsBH.Closure.Smoothness.FourDReadouts
