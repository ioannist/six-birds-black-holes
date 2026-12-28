import SixBirdsBH.Closure.Smoothness.FilteredPortSource
import SixBirdsBH.Access.MonogamyBound
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Three Separate Physical Realizations (`prop:realizations` (i)–(iii), `K26`–`K30`)

Public Lean mechanization of the algebraic, operator-algebraic, calculus-diffeomorphic,
symplectic, and Fourier-recurrence core of Proposition `prop:realizations` (i)–(iii)
(`paper/manuscript/appendices/app_o.tex:1878-1903`, `app_j.tex:150-212`) and
constants `K26`, `K27`, `K28`, `K29`, `K30` (`app_k_table.tex:110-128`).

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Part (i) — Prescribed `1+1` mixed source (`K26`, `K27`, `K29`, `K30`):**
   - Exact 16-outcome private-bank Pauli-parity Kraus dilation: four orthogonal
     Pauli-parity projectors `Π_s` (`Π_{0,0} = bellDensity Qubit`), 16 Kraus operators
     `K_{s,r} = (1/2) Π_s` satisfying `∑ K_idxᴴ K_idx = 1` keeping all failure branches,
     and the explicit Stinespring/private-bank dilation isometry `V : Sys → Sys × Bank`
     satisfying `Vᴴ * V = 1` with bank-record slices `⟨idx| V = K_idx`;
   - Chronological word induction over arbitrary finite lists of factored steps
     `U_log ⊗ₖ U_comp` keeping the logical code cell factored from an actively evolving
     private complement without tracing out an active complement;
   - Finite-dimensional trace-distance purity stability
     `|purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)` for ALL `ρ, σ : Density I`,
     exact `K26` early Bell-YES floor (given the supplied source-comparison inequality
     `hp_yes : 1199/1620 - e_lead ≤ (E_yes * ρ_AB.matrix).trace.re` alongside
     `e_lead < 3/250 < 4/250` ⇒ `p_yes > 1199/1620 - 4/250 > 7/10` and
     `bellOverlap ρ_AB ≥ p_yes > 7/10`), and
     density-level normalized prefix-purity transfer from `FilteredPortSource`
     (`bBlock: 5249/6561 - 1/256 > 2/3`, `bData: 65/81 - 1/256 > 2/3`,
     `bFlag: 6401/6561 - 1/256 > 2/3`, `lateB: 5249/13122 + 1/256 < 15/32`,
     covering `K27`, `K29`, `K30`) for ANY normalized densities within trace-norm
     distance `≤ 1/256` (half-trace distance `≤ 1/512`) of the comparison densities.
2. **Part (ii) — Regulated global JT model at `τ_JT = 69/50` (`K28`):**
   - Concrete 4-mode Jordan–Wigner CAR algebra on `ℂ¹⁶` (`(Qubit × Qubit) × (Qubit × Qubit)`)
     with exact anticommutation relations `{c_i, c_j} = 0`, `{c_i, c_jᴴ} = δ_{ij} 1`,
     genuine **unital** two-mode even-parity logical qubit
     `X_L = i(c_0 - c_0ᴴ)(c_1 - c_1ᴴ)`, `Y_L = (c_0 + c_0ᴴ)(c_1 - c_1ᴴ)`,
     `Z_L = 1 - 2 c_0ᴴ c_0` (squares to `1` on ALL of `ℂ¹⁶` — ZERO occupation
     postselection and ZERO remote Majorana modes!), forming an actual unital
     `StarAlgHom` `jwEvenQubitHom : M₂(ℂ) →⋆ₐ[ℂ] M₁₆(ℂ)` (`1 ↦ 1`) that commutes
     with every disjoint `(I ⊗ I) ⊗ B` and every disjoint even fermionic quadratic
     operator on modes `(2, 3)` and plugs directly into Theorem 5;
   - General C*-algebraic commuting-decoder monogamy lift (valid in any C*-algebra `𝒜`,
     finite- or infinite-dimensional): constructing the exact joint positive map
     `Φ_MRD : M₈(ℂ) → 𝒜` and induced 3-qubit density `ρ : Density (Fin 8)` from any
     commuting held-memory/reference `M₂(ℂ)` *-subalgebras and any commuting unital
     4-positive (CP) qubit decoder `𝒟`, applying `MonogamyBound.all_density_monogamy`
     to prove `heldMemoryOverlap + decoderOverlap ≤ 3/2`, and—given the supplied
     prepared-memory overlap inequality `hHeld : 1 - e_m ≤ heldMemoryOverlap` alongside
     `e_m = e_prep + e_trans + e_track + e_fail ≤ 1/64000`—deriving
     `63999/64000 ≤ heldMemoryOverlap` and `decoderOverlap ≤ 1/2 + e_m ≤ 32001/64000` (`K28`).
3. **Part (iii) — Single-action Einstein static universe on `ℝ × S³`:**
   - Exact diffeomorphism `X(t, n̂) = e^t n̂ : ℝ × S³ ↔ ℝ⁴ \ {0}` with explicit inverse
     `esuXInv`, genuine calculus `HasDerivAt` chain rules proving `esuDX` is the exact
     derivative of `esuX` and `esuDXInv` is the exact derivative of `esuXInv` along all
     differentiable curves, everywhere-invertible Jacobian `dX` with positive 4-field
     kinetic norm `e^{2t}(dt² + ‖dn‖²)`, and exact Einstein + total Ward identity +
     scalar Euler `E_φ = 0` ⇒ sourced `X`-Euler equations `E_X = 0`;
   - Exact integer-frequency `ω_n = n + 1` free-field `2π`-periodicity, temporal
     `π`-shift parity `(-1)^{n+1}`, and exact zero integrated flux
     `∫_{t₀}^{t₀+2π} Φ(t) dt = 0` (both for arbitrary finite `ω_n = n + 1` mode sums
     and for any `C¹` `2π`-periodic covariance energy derivative);
   - Exact three-shear chronological symplectic station transport `S₁ * S₂ * S₁`
     on `(ℝ⁴, J₄)` preserving `J₄` at each shear, realizing the exact canonical station
     swap `(q₁, p₁, q₂, p₂) ↦ (-p₂, q₂, -p₁, q₁)`, with `S_tot² = -1` and `S_tot⁴ = 1`.

**Remaining written-analysis inputs (external to this Lean module, matching `app_j.tex`):**
constructing the `1+1` curved Schwarzschild geometry proper-clock check (`< 0.21M`),
the full 6-wire / 1-formation / `≤ 1`-ancilla / word-length-`≤ 16` physical protocol
instantiation, and the source-to-control / continuum field-to-comparison derivations supplying
`hp_yes` (`1199/1620 - e_lead ≤ p_yes`), `e_lead < 3/250`, and `traceNorm ≤ 1/256`;
the global JT dilaton ODE positivity, permanent shutdown guard, strip-time `34/25`
receiver, and `τ_JT = 69/50` packet localization supplying `e_m ≤ 1/64000` and `hHeld`
(`1 - e_m ≤ heldMemoryOverlap`); and the 4D ESU single-action 5-field kinetic matrix,
transient trapping pulse, and static-reserve stress bound remain in the written analysis
of `app_j.tex`.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Closure.Smoothness.FilteredPortSource
open SixBirdsBH.Replica.Scrambling

namespace SixBirdsBH.Closure.Smoothness.ThreeRealizations

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

/-! ### Part (i): Prescribed `1+1` mixed source (`K26`, `K27`, `K29`, `K30`) -/

/-- Orthonormal Bell-basis vectors `|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩` on `Qubit × Qubit`. -/
def bellBasisVec (s : Qubit × Qubit) : Qubit × Qubit → ℂ := fun ⟨a, b⟩ =>
  if (a = b ↔ s.2 = 0) then
    if (a = 0) ∨ (s.1 = 0) then ((Real.sqrt 2)⁻¹ : ℝ) else -((Real.sqrt 2)⁻¹ : ℝ)
  else 0

/-- Exact 4 orthogonal two-qubit Pauli-parity (Bell-basis) projectors on `Qubit × Qubit`:
`Π_{0,0} = |Φ⁺⟩⟨Φ⁺|`, `Π_{1,0} = |Φ⁻⟩⟨Φ⁻|`, `Π_{0,1} = |Ψ⁺⟩⟨Ψ⁺|`, `Π_{1,1} = |Ψ⁻⟩⟨Ψ⁻|`. -/
def pauliParityProj (s : Qubit × Qubit) :
    Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  Matrix.of fun ⟨a, b⟩ ⟨c, d⟩ =>
    if (a = b ↔ s.2 = 0) ∧ (c = d ↔ s.2 = 0) then
      if (a = c) ∨ (s.1 = 0) then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹
    else 0

/-- The 16-outcome private-bank Pauli-parity Kraus operator `K_{s, r} = (1/2) Π_s`,
indexed by `s : Qubit × Qubit` (4 Pauli-parity outcomes) and `r : Qubit × Qubit`
(4 private-bank record outcomes, 16 visible records total). -/
def privateBankParityKraus (idx : (Qubit × Qubit) × (Qubit × Qubit)) :
    Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • pauliParityProj idx.1

/-- Explicit 16-outcome Stinespring/private-bank dilation isometry
`V : Sys → Sys × Bank`, whose slice at bank record `idx` is identically
`privateBankParityKraus idx`. -/
def privateBankStinespring :
    Matrix ((Qubit × Qubit) × ((Qubit × Qubit) × (Qubit × Qubit))) (Qubit × Qubit) ℂ :=
  Matrix.of fun ⟨q, idx⟩ p => privateBankParityKraus idx q p

private theorem pauliParityProj_eq_vecMulVec (s : Qubit × Qubit) :
    pauliParityProj s = Matrix.vecMulVec (bellBasisVec s) (star (bellBasisVec s)) := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases s with ⟨s1, s2⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases s1 <;> fin_cases s2 <;> fin_cases a <;> fin_cases b <;>
    fin_cases c <;> fin_cases d <;>
    simp [pauliParityProj, bellBasisVec, Matrix.vecMulVec_apply, hsq]

private theorem bellBasisVec_orthonormal (s t : Qubit × Qubit) :
    dotProduct (star (bellBasisVec s)) (bellBasisVec t) = if s = t then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  fin_cases s1 <;> fin_cases s2 <;> fin_cases t1 <;> fin_cases t2 <;>
    simp [bellBasisVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hsq] <;>
    norm_num

/-- Theorem 1 (Part (i) — 16-outcome private-bank Pauli-parity Kraus dilation):
the four Pauli-parity projectors are Hermitian, mutually orthogonal, idempotent,
sum to `1`, identify `Π_{0,0}` with the exact two-qubit Bell projector `bellDensity Qubit`;
the 16 Kraus operators `K_{s,r} = (1/2) Π_s` are Hermitian and satisfy exact
completeness `∑_idx K_idxᴴ K_idx = 1` retaining all failure branches; and the
explicit Stinespring/private-bank dilation `privateBankStinespring` is an exact
isometry `Vᴴ * V = 1` whose bank-record slices recover `privateBankParityKraus idx`. -/
theorem realization1_pauli_parity_kraus_complete :
    (∀ s, (pauliParityProj s)ᴴ = pauliParityProj s) ∧
    (∀ s t, pauliParityProj s * pauliParityProj t =
      if s = t then pauliParityProj s else 0) ∧
    (∑ s : Qubit × Qubit, pauliParityProj s = 1) ∧
    (pauliParityProj (0, 0) = (Evaporation.bellDensity Qubit).matrix) ∧
    (Fintype.card ((Qubit × Qubit) × (Qubit × Qubit)) = 16) ∧
    (∀ idx, (privateBankParityKraus idx)ᴴ = privateBankParityKraus idx) ∧
    (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      (privateBankParityKraus idx)ᴴ * privateBankParityKraus idx = 1) ∧
    (privateBankStinespringᴴ * privateBankStinespring = 1 ∧
      ∀ idx q p, privateBankStinespring (q, idx) p = privateBankParityKraus idx q p) := by
  have hH : ∀ s, (pauliParityProj s)ᴴ = pauliParityProj s := by
    intro s
    rw [pauliParityProj_eq_vecMulVec s]
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hMul : ∀ s t, pauliParityProj s * pauliParityProj t =
      if s = t then pauliParityProj s else 0 := by
    intro s t
    rw [pauliParityProj_eq_vecMulVec s, pauliParityProj_eq_vecMulVec t]
    have hvm : Matrix.vecMulVec (bellBasisVec s) (star (bellBasisVec s)) *
        Matrix.vecMulVec (bellBasisVec t) (star (bellBasisVec t)) =
        dotProduct (star (bellBasisVec s)) (bellBasisVec t) •
          Matrix.vecMulVec (bellBasisVec s) (star (bellBasisVec t)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hvm, bellBasisVec_orthonormal s t]
    split_ifs with h
    · subst h; rw [one_smul]
    · rw [zero_smul]
  have hSum : ∑ s : Qubit × Qubit, pauliParityProj s = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [pauliParityProj, Matrix.sum_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.one_apply]
  have hBell : pauliParityProj (0, 0) = (Evaporation.bellDensity Qubit).matrix := by
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [pauliParityProj, bell_density_entry, Qubit]
  have hCard : Fintype.card ((Qubit × Qubit) × (Qubit × Qubit)) = 16 := by decide
  have hKH : ∀ idx, (privateBankParityKraus idx)ᴴ = privateBankParityKraus idx := by
    intro ⟨s, r⟩
    simp only [privateBankParityKraus, Matrix.conjTranspose_smul, hH s]
    simp
  have hKComp : ∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      (privateBankParityKraus idx)ᴴ * privateBankParityKraus idx = 1 := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ s r : Qubit × Qubit,
        (privateBankParityKraus (s, r))ᴴ * privateBankParityKraus (s, r) =
          (4 : ℂ)⁻¹ • pauliParityProj s := by
      intro s r
      rw [hKH (s, r)]
      simp only [privateBankParityKraus, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hMul s s, ↓reduceIte]
      congr 1
      norm_num
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
    exact hSum
  have hStine : privateBankStinespringᴴ * privateBankStinespring = 1 := by
    ext p r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, privateBankStinespring,
      Matrix.of_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have heq : (∑ idx : (Qubit × Qubit) × (Qubit × Qubit), ∑ q : Qubit × Qubit,
        star (privateBankParityKraus idx q p) * privateBankParityKraus idx q r) =
        (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
          (privateBankParityKraus idx)ᴴ * privateBankParityKraus idx) p r := by
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq, hKComp]
  exact ⟨hH, hMul, hSum, hBell, hCard, hKH, hKComp, ⟨hStine, fun _ _ _ => rfl⟩⟩

/-- Chronological matrix product of a list of steps (earlier step on the right,
later step on the left, matching Schrödinger evolution `U_n ⋯ U_2 U_1`). -/
def chronProd {I : Type*} [Fintype I] [DecidableEq I] :
    List (Matrix I I ℂ) → Matrix I I ℂ
  | [] => 1
  | U :: rest => chronProd rest * U

/-- Theorem 2 (Part (i) — chronological code-cell / evolving-complement word induction):
for ANY finite sequence of chronological steps `steps` on `Log × Comp` where each step
factors as `U_log_k ⊗ₖ U_comp_k` with an actively evolving private complement `U_comp_k`
(not traced out as an inactive environment):
1. The cumulative chronological word factors identically as
   `(chronProd logSteps) ⊗ₖ (chronProd compSteps)`;
2. When every completed move acts as identity on the logical register (`U_log_k = 1`),
   the full chronological word acts as `1 ⊗ₖ (chronProd compSteps)`;
3. Whenever the evolving complement steps are unitary (`U_comp_kᴴ U_comp_k = 1`,
   `U_comp_k U_comp_kᴴ = 1`), the cumulative complement operator `U_comp` is unitary
   and the exact partial trace over `Comp` of any evolved product state
   `(U_tot) (ρ_log ⊗ₖ ρ_comp) (U_tot)ᴴ` (with `Tr(ρ_comp) = 1`) equals
   `(chronProd logSteps) * ρ_log * (chronProd logSteps)ᴴ`. -/
theorem realization1_chronological_word_induction
    {Log Comp : Type*} [Fintype Log] [DecidableEq Log] [Fintype Comp] [DecidableEq Comp]
    (steps : List (Matrix Log Log ℂ × Matrix Comp Comp ℂ)) :
    chronProd (steps.map fun p => p.1 ⊗ₖ p.2) =
      chronProd (steps.map Prod.fst) ⊗ₖ chronProd (steps.map Prod.snd) ∧
    ((∀ p ∈ steps, p.1 = 1) →
      chronProd (steps.map fun p => p.1 ⊗ₖ p.2) =
        (1 : Matrix Log Log ℂ) ⊗ₖ chronProd (steps.map Prod.snd)) ∧
    ((∀ p ∈ steps, p.2ᴴ * p.2 = 1 ∧ p.2 * p.2ᴴ = 1) →
      let U_L := chronProd (steps.map Prod.fst)
      let U_C := chronProd (steps.map Prod.snd)
      let U_tot := chronProd (steps.map fun p => p.1 ⊗ₖ p.2)
      U_Cᴴ * U_C = 1 ∧ U_C * U_Cᴴ = 1 ∧
      ∀ (ρ_L : Matrix Log Log ℂ) (ρ_C : Matrix Comp Comp ℂ),
        ρ_C.trace = 1 →
        partialTraceRight (U_tot * (ρ_L ⊗ₖ ρ_C) * U_totᴴ) = U_L * ρ_L * U_Lᴴ) := by
  have hFactor : ∀ (l : List (Matrix Log Log ℂ × Matrix Comp Comp ℂ)),
      chronProd (l.map fun p => p.1 ⊗ₖ p.2) =
        chronProd (l.map Prod.fst) ⊗ₖ chronProd (l.map Prod.snd) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, chronProd, Matrix.one_kronecker_one]
    | cons p rest ih =>
      simp only [List.map_cons, chronProd, ih, Matrix.mul_kronecker_mul]
  have hIdLog : ∀ (l : List (Matrix Log Log ℂ × Matrix Comp Comp ℂ)),
      (∀ p ∈ l, p.1 = 1) → chronProd (l.map Prod.fst) = 1 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro h
      simp only [List.map_cons, chronProd]
      rw [ih (fun q hq => h q (List.mem_cons_of_mem p hq)), h p (List.mem_cons_self ..),
        Matrix.one_mul]
  have hUnitComp : ∀ (l : List (Matrix Log Log ℂ × Matrix Comp Comp ℂ)),
      (∀ p ∈ l, p.2ᴴ * p.2 = 1 ∧ p.2 * p.2ᴴ = 1) →
        let U := chronProd (l.map Prod.snd)
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, chronProd, Matrix.conjTranspose_one, Matrix.one_mul, and_self]
    | cons p rest ih =>
      intro h
      obtain ⟨hL, hR⟩ := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
      obtain ⟨hpL, hpR⟩ := h p (List.mem_cons_self ..)
      simp only [List.map_cons, chronProd]
      constructor
      · calc (chronProd (rest.map Prod.snd) * p.2)ᴴ * (chronProd (rest.map Prod.snd) * p.2)
            = p.2ᴴ * (((chronProd (rest.map Prod.snd))ᴴ * chronProd (rest.map Prod.snd)) * p.2) := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = p.2ᴴ * (1 * p.2) := by rw [hL]
          _ = 1 := by rw [Matrix.one_mul, hpL]
      · calc (chronProd (rest.map Prod.snd) * p.2) * (chronProd (rest.map Prod.snd) * p.2)ᴴ
            = chronProd (rest.map Prod.snd) * ((p.2 * p.2ᴴ) * (chronProd (rest.map Prod.snd))ᴴ) := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = chronProd (rest.map Prod.snd) * (1 * (chronProd (rest.map Prod.snd))ᴴ) := by rw [hpR]
          _ = 1 := by rw [Matrix.one_mul, hR]
  refine ⟨hFactor steps, ?_, ?_⟩
  · intro hid
    rw [hFactor steps, hIdLog steps hid]
  · intro hU
    dsimp only
    obtain ⟨hCL, hCR⟩ := hUnitComp steps hU
    refine ⟨hCL, hCR, ?_⟩
    intro ρ_L ρ_C htr
    rw [hFactor steps, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    ext i j
    simp only [partialTraceRight, Matrix.kronecker_apply, ← Finset.mul_sum]
    have htr_ev : (∑ k : Comp,
        (chronProd (steps.map Prod.snd) * ρ_C * (chronProd (steps.map Prod.snd))ᴴ) k k) = 1 := by
      change (chronProd (steps.map Prod.snd) * ρ_C * (chronProd (steps.map Prod.snd))ᴴ).trace = 1
      rw [Matrix.trace_mul_cycle, hCL, Matrix.one_mul, htr]
    rw [htr_ev, mul_one]

/-- Helper: operator-norm bound `‖Matrix.diagonal v‖ ≤ c` whenever `0 ≤ c` and
`∀ i, ‖v i‖ ≤ c`. -/
private theorem l2_opNorm_diagonal_le {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) (c : ℝ) (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ c) :
    ‖Matrix.diagonal v‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  set y := ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (Matrix.diagonal v)) x
  have hsq : ‖y‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hval : y.ofLp i = v i * x.ofLp i := by
      change (Matrix.toLpLin 2 2 (Matrix.diagonal v) x).ofLp i = v i * x.ofLp i
      simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hval, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) (sq_nonneg _)
  have hnonneg : 0 ≤ c * ‖x‖ := mul_nonneg hc (norm_nonneg x)
  nlinarith [norm_nonneg y]

/-- Helper: for any finite density matrix `ρ : Density I`,
`‖ρ.matrix - (1/2 : ℂ) • 1‖ ≤ 1/2` in L2 operator norm. -/
private theorem density_sub_half_opNorm_le {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) :
    ‖ρ.matrix - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ)‖ ≤ 1 / 2 := by
  have hρ := ρ.positive
  let Q : Matrix.unitaryGroup I ℂ := hρ.1.eigenvectorUnitary
  let ev : I → ℝ := hρ.1.eigenvalues
  have hspec : ρ.matrix = Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ :=
    hρ.1.spectral_theorem
  have hsum_ev : ∑ i : I, ev i = 1 := by
    have ht := congrArg Complex.re hρ.1.trace_eq_sum_eigenvalues
    rw [ρ.trace_one, Complex.one_re] at ht
    simpa only [Complex.re_sum, Complex.ofReal_re] using ht.symm
  have hev_le : ∀ i : I, |ev i - 1 / 2| ≤ 1 / 2 := by
    intro i
    have h0 : 0 ≤ ev i := hρ.eigenvalues_nonneg i
    have h1 : ev i ≤ 1 := by
      rw [← hsum_ev]
      exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
    rw [abs_le]
    constructor <;> linarith
  have hQQh : Q.val * Q.valᴴ = 1 := Q.property.2
  have hdiff : ρ.matrix - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ) =
      Q.val * Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ)) * Q.valᴴ := by
    have h1 : ((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ) =
        Q.val * Matrix.diagonal (fun _ : I => ((1 / 2 : ℝ) : ℂ)) * Q.valᴴ := by
      have hdiag : Matrix.diagonal (fun _ : I => ((1 / 2 : ℝ) : ℂ)) =
          ((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQh]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.ofReal_sub]
    · simp [h]
  rw [hdiff]
  have hD : ‖Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ))‖ ≤ 1 / 2 := by
    apply l2_opNorm_diagonal_le _ (1 / 2) (by norm_num)
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hev_le i
  calc ‖Q.val * Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ)) * Q.valᴴ‖
      ≤ ‖Q.val * Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ))‖ * ‖Q.valᴴ‖ := norm_mul_le _ _
    _ ≤ ‖Q.val * Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ))‖ := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact mul_le_of_le_one_right (norm_nonneg _) (matrix_unitary_norm_le_one Q)
    _ ≤ ‖Q.val‖ * ‖Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ))‖ := norm_mul_le _ _
    _ ≤ ‖Matrix.diagonal (fun i => ((ev i - 1 / 2 : ℝ) : ℂ))‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (matrix_unitary_norm_le_one Q)
    _ ≤ 1 / 2 := hD

/-- Genuine finite-dimensional trace-distance purity stability for ALL normalized density
matrices `ρ, σ : Density I`: `|purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)`
(equivalently `≤ 2 * ((1/2) * traceNorm (ρ.matrix - σ.matrix))`). -/
private theorem density_purity_stability {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Density I) :
    |purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix) := by
  let T : Matrix I I ℂ := ρ.matrix + σ.matrix - 1
  have hT_split : T =
      (ρ.matrix - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ)) +
      (σ.matrix - ((1 / 2 : ℝ) : ℂ) • (1 : Matrix I I ℂ)) := by
    ext i j
    simp only [T, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hT_norm : ‖T‖ ≤ 1 := by
    rw [hT_split]
    calc ‖(ρ.matrix - ((1 / 2 : ℝ) : ℂ) • 1) + (σ.matrix - ((1 / 2 : ℝ) : ℂ) • 1)‖
        ≤ ‖ρ.matrix - ((1 / 2 : ℝ) : ℂ) • 1‖ + ‖σ.matrix - ((1 / 2 : ℝ) : ℂ) • 1‖ :=
          norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (density_sub_half_opNorm_le ρ) (density_sub_half_opNorm_le σ)
      _ = 1 := by norm_num
  have htrace_eq : (Matrix.trace (T * (ρ.matrix - σ.matrix))).re = purity ρ - purity σ := by
    have hmul : Matrix.trace (T * (ρ.matrix - σ.matrix)) =
        Matrix.trace (ρ.matrix * ρ.matrix) - Matrix.trace (σ.matrix * σ.matrix) := by
      have hcomm : Matrix.trace (σ.matrix * ρ.matrix) = Matrix.trace (ρ.matrix * σ.matrix) :=
        Matrix.trace_mul_comm _ _
      have htr0 : Matrix.trace (ρ.matrix - σ.matrix) = 0 := by
        rw [Matrix.trace_sub, ρ.trace_one, σ.trace_one, sub_self]
      dsimp only [T]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr0, sub_zero,
        Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add,
        Matrix.trace_sub, Matrix.trace_sub, hcomm]
      ring
    rw [hmul, Complex.sub_re]
    rfl
  have htn_nn : 0 ≤ traceNorm (ρ.matrix - σ.matrix) := by
    unfold traceNorm
    exact (Complex.le_def.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg (ρ.matrix - σ.matrix))).trace_nonneg).1
  rw [abs_le]
  constructor
  · have hneg := trace_pair_le_traceNorm (-T) (ρ.matrix - σ.matrix)
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, htrace_eq, norm_neg] at hneg
    have h1 : ‖T‖ * traceNorm (ρ.matrix - σ.matrix) ≤ 1 * traceNorm (ρ.matrix - σ.matrix) :=
      mul_le_mul_of_nonneg_right hT_norm htn_nn
    linarith
  · have hpos := trace_pair_le_traceNorm T (ρ.matrix - σ.matrix)
    rw [htrace_eq] at hpos
    have h1 : ‖T‖ * traceNorm (ρ.matrix - σ.matrix) ≤ 1 * traceNorm (ρ.matrix - σ.matrix) :=
      mul_le_mul_of_nonneg_right hT_norm htn_nn
    linarith

/-- Theorem 3 (Part (i) — trace-distance purity stability and `K26`, `K27`, `K29`, `K30`
returns on actual normalized densities):
1. **(Trace-distance purity stability)** For ALL normalized densities `ρ, σ : Density I`,
   `|purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)`;
2. (`K26`) For any positive Bell-YES effect `0 ≤ E_yes ≤ Π_Bell` on any two-qubit density
   `ρ_AB`, if `p_yes = Re Tr(E_yes ρ_AB) ≥ 1199/1620 - e_lead` with `e_lead < 3/250`, then
   `e_lead < 4/250`, `p_yes > 1199/1620 - 4/250 > 7/10`, and
   `bellOverlap ρ_AB ≥ p_yes > 1199/1620 - 4/250 > 7/10`;
3. (`K27`, `K29`, `K30`) Directly consuming `FilteredPortSource` (`bBlock`, `bData`, `bFlag`,
   `lateB`), for ANY normalized stopped densities `ρ_bBlock`, `ρ_bData`, `ρ_bFlag`, `ρ_late`
   within trace-norm distance `≤ 1/256` (half-trace distance `≤ 1/512`) of the comparison
   densities, `density_purity_stability` derives `|purity ρ - purity comp| ≤ 1/256`,
   every early bare purity strictly exceeds `2/3` (`5249/6561 - 1/256 > 2/3`,
   `65/81 - 1/256 > 2/3`, `6401/6561 - 1/256 > 2/3`), the late `D`-cut purity is strictly
   below `15/32` (`5249/13122 + 1/256 < 15/32`), and `purity ρ_late < purity ρ_bBlock`. -/
theorem realization1_bell_yes_and_purity_return
    (ρ_AB : Density (Qubit × Qubit))
    (E_yes : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (hE_le : ((Evaporation.bellDensity Qubit).matrix - E_yes).PosSemidef)
    (e_lead : ℝ) (he_lead : e_lead < 3 / 250)
    (hp_yes : 1199 / 1620 - e_lead ≤ (E_yes * ρ_AB.matrix).trace.re)
    (ρ_bBlock : Density (Qubit × Qubit))
    (ρ_bData ρ_bFlag : Density Qubit)
    (ρ_late : Density ((Qubit × Qubit) × Qubit))
    (hB_dist : traceNorm (ρ_bBlock.matrix - bBlock.matrix) ≤ 1 / 256)
    (hData_dist : traceNorm (ρ_bData.matrix - bData.matrix) ≤ 1 / 256)
    (hFlag_dist : traceNorm (ρ_bFlag.matrix - bFlag.matrix) ≤ 1 / 256)
    (hLate_dist : traceNorm (ρ_late.matrix - lateB.matrix) ≤ 1 / 256) :
    (∀ {I : Type} [Fintype I] [DecidableEq I] (ρ σ : Density I),
      |purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)) ∧
    (e_lead < 4 / 250) ∧
    ((7 : ℝ) / 10 < (1199 : ℝ) / 1620 - 4 / 250) ∧
    (1199 / 1620 - 4 / 250 < (E_yes * ρ_AB.matrix).trace.re) ∧
    ((E_yes * ρ_AB.matrix).trace.re ≤ bellOverlap ρ_AB) ∧
    (7 / 10 < bellOverlap ρ_AB) ∧
    (purity bBlock = 5249 / 6561 ∧ purity lateB = 5249 / 13122) ∧
    ((2 : ℝ) / 3 < (5249 : ℝ) / 6561 - 1 / 256 ∧ (5249 : ℝ) / 13122 + 1 / 256 < 15 / 32) ∧
    ((2 : ℝ) / 3 < purity ρ_bBlock ∧ (2 : ℝ) / 3 < purity ρ_bData ∧
      (2 : ℝ) / 3 < purity ρ_bFlag) ∧
    (purity ρ_late < 15 / 32) ∧
    (purity ρ_late < purity ρ_bBlock) := by
  have hDiff : 0 ≤ (((Evaporation.bellDensity Qubit).matrix - E_yes) * ρ_AB.matrix).trace.re :=
    positive_trace_pairing _ ρ_AB.matrix hE_le ρ_AB.positive
  have hLeBell : (E_yes * ρ_AB.matrix).trace.re ≤ bellOverlap ρ_AB := by
    have hsub : (((Evaporation.bellDensity Qubit).matrix - E_yes) * ρ_AB.matrix).trace.re =
        bellOverlap ρ_AB - (E_yes * ρ_AB.matrix).trace.re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      rfl
    linarith
  have hB := b_block_purity
  have hD := b_data_purity
  have hF := b_flag_purity
  have hL := late_B_purity
  have hB_err : |purity ρ_bBlock - purity bBlock| ≤ 1 / 256 :=
    (density_purity_stability ρ_bBlock bBlock).trans hB_dist
  have hData_err : |purity ρ_bData - purity bData| ≤ 1 / 256 :=
    (density_purity_stability ρ_bData bData).trans hData_dist
  have hFlag_err : |purity ρ_bFlag - purity bFlag| ≤ 1 / 256 :=
    (density_purity_stability ρ_bFlag bFlag).trans hFlag_dist
  have hLate_err : |purity ρ_late - purity lateB| ≤ 1 / 256 :=
    (density_purity_stability ρ_late lateB).trans hLate_dist
  have hB_lo : purity bBlock - 1 / 256 ≤ purity ρ_bBlock := by linarith [(abs_le.mp hB_err).1]
  have hD_lo : purity bData - 1 / 256 ≤ purity ρ_bData := by linarith [(abs_le.mp hData_err).1]
  have hF_lo : purity bFlag - 1 / 256 ≤ purity ρ_bFlag := by linarith [(abs_le.mp hFlag_err).1]
  have hL_hi : purity ρ_late ≤ purity lateB + 1 / 256 := by linarith [(abs_le.mp hLate_err).2]
  refine ⟨fun ρ σ => density_purity_stability ρ σ,
    by linarith, by norm_num, by linarith, hLeBell, by linarith, ⟨hB, hL⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by linarith, by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-! ### Part (ii): Regulated global JT model at `τ_JT = 69/50` (`K28`) -/

/-- Four-mode fermionic Fock carrier `(Qubit × Qubit) × (Qubit × Qubit) ≃ ℂ¹⁶`:
modes `(0, 1)` form the held-memory two-mode register; modes `(2, 3)` are disjoint modes. -/
abbrev FourModes := (Qubit × Qubit) × (Qubit × Qubit)

/-- Single-mode `2 × 2` building blocks for the Jordan–Wigner CAR representation. -/
def jwI2 : Matrix Qubit Qubit ℂ := !![1, 0; 0, 1]
def jwX2 : Matrix Qubit Qubit ℂ := !![0, 1; 1, 0]
def jwY2 : Matrix Qubit Qubit ℂ := !![0, -Complex.I; Complex.I, 0]
def jwZ2 : Matrix Qubit Qubit ℂ := !![1, 0; 0, -1]
def jwA2 : Matrix Qubit Qubit ℂ := !![0, 1; 0, 0]
def jwAd2 : Matrix Qubit Qubit ℂ := !![0, 0; 1, 0]

/-- Explicit 4-mode Jordan–Wigner fermionic annihilation operators `c_0, c_1, c_2, c_3` on `ℂ¹⁶`. -/
def jwAnnih : Fin 4 → Matrix FourModes FourModes ℂ
  | 0 => (jwA2 ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2)
  | 1 => (jwZ2 ⊗ₖ jwA2) ⊗ₖ (jwI2 ⊗ₖ jwI2)
  | 2 => (jwZ2 ⊗ₖ jwZ2) ⊗ₖ (jwA2 ⊗ₖ jwI2)
  | 3 => (jwZ2 ⊗ₖ jwZ2) ⊗ₖ (jwZ2 ⊗ₖ jwA2)

/-- Genuine **unital** two-mode even-parity logical qubit Pauli operators `(X_L, Y_L, Z_L)`
built strictly from quadratic (even-parity) polynomials in `(c_0, c_0ᴴ, c_1, c_1ᴴ)` with
ZERO occupation postselection and ZERO remote Majorana modes:
- `X_L = i (c_0 - c_0ᴴ)(c_1 - c_1ᴴ) = (X ⊗ Y) ⊗ (I ⊗ I)`,
- `Y_L = (c_0 + c_0ᴴ)(c_1 - c_1ᴴ) = (Y ⊗ Y) ⊗ (I ⊗ I)`,
- `Z_L = 1 - 2 c_0ᴴ c_0 = (Z ⊗ I) ⊗ (I ⊗ I)`. -/
def jwXL : Matrix FourModes FourModes ℂ :=
  Complex.I • ((jwAnnih 0 - (jwAnnih 0)ᴴ) * (jwAnnih 1 - (jwAnnih 1)ᴴ))

def jwYL : Matrix FourModes FourModes ℂ :=
  (jwAnnih 0 + (jwAnnih 0)ᴴ) * (jwAnnih 1 - (jwAnnih 1)ᴴ)

def jwZL : Matrix FourModes FourModes ℂ :=
  1 - (2 : ℂ) • ((jwAnnih 0)ᴴ * jwAnnih 0)

/-- Matrix-unit basis of the unital two-mode even-parity qubit on ALL of `ℂ¹⁶`. -/
def jwEvenUnit (a b : Qubit) : Matrix FourModes FourModes ℂ :=
  if a = 0 ∧ b = 0 then (2 : ℂ)⁻¹ • (1 + jwZL)
  else if a = 1 ∧ b = 1 then (2 : ℂ)⁻¹ • (1 - jwZL)
  else if a = 0 ∧ b = 1 then (2 : ℂ)⁻¹ • (jwXL + Complex.I • jwYL)
  else (2 : ℂ)⁻¹ • (jwXL - Complex.I • jwYL)

/-- Unital even-parity two-mode qubit embedding `M₂(ℂ) → M₁₆(ℂ)` (maps `1 ↦ 1` on ALL of
`ℂ¹⁶` without occupation postselection or remote Majorana modes). -/
def jwEvenQubitMap (M : Matrix Qubit Qubit ℂ) : Matrix FourModes FourModes ℂ :=
  ∑ a : Qubit, ∑ b : Qubit, M a b • jwEvenUnit a b

private theorem jwI2_eq_one : jwI2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwI2, Matrix.one_apply]
private theorem jwI2_h : jwI2ᴴ = jwI2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwI2, Matrix.conjTranspose_apply]
private theorem jwZ2_h : jwZ2ᴴ = jwZ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwZ2, Matrix.conjTranspose_apply]
private theorem jwA2_h : jwA2ᴴ = jwAd2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwA2, jwAd2, Matrix.conjTranspose_apply]
private theorem jwZ2_sq : jwZ2 * jwZ2 = jwI2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwI2, jwZ2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwA2_sq : jwA2 * jwA2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwA2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwA2_car : jwA2 * jwAd2 + jwAd2 * jwA2 = jwI2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [jwI2, jwA2, jwAd2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwZ2_A2 : jwZ2 * jwA2 = jwA2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwZ2, jwA2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwA2_Z2 : jwA2 * jwZ2 = -jwA2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwZ2, jwA2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwZ2_Ad2 : jwZ2 * jwAd2 = -jwAd2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwZ2, jwAd2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwAd2_Z2 : jwAd2 * jwZ2 = jwAd2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwZ2, jwAd2, Matrix.mul_apply, Fin.sum_univ_two]
private theorem jwI2_mul (M : Matrix Qubit Qubit ℂ) : jwI2 * M = M := by
  rw [jwI2_eq_one, Matrix.one_mul]
private theorem jw_mul_I2 (M : Matrix Qubit Qubit ℂ) : M * jwI2 = M := by
  rw [jwI2_eq_one, Matrix.mul_one]

private theorem kronecker_neg_left {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp

private theorem kronecker_neg_right {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp

private theorem kronecker_sub_left {l m n p : Type*} (A A' : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp [sub_mul]

private theorem kronecker_sub_right {l m n p : Type*} (A : Matrix l m ℂ) (B B' : Matrix n p ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext ⟨i, k⟩ ⟨j, r⟩; simp [mul_sub]

private theorem jw_unital_pauli_forms :
    jwXL = (jwX2 ⊗ₖ jwY2) ⊗ₖ (jwI2 ⊗ₖ jwI2) ∧
    jwYL = (jwY2 ⊗ₖ jwY2) ⊗ₖ (jwI2 ⊗ₖ jwI2) ∧
    jwZL = (jwZ2 ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
  have hc0sub : jwAnnih 0 - (jwAnnih 0)ᴴ = ((jwA2 - jwAd2) ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    simp only [jwAnnih, Matrix.conjTranspose_kronecker, jwI2_h, jwA2_h,
      ← kronecker_sub_left]
  have hc0add : jwAnnih 0 + (jwAnnih 0)ᴴ = ((jwA2 + jwAd2) ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    simp only [jwAnnih, Matrix.conjTranspose_kronecker, jwI2_h, jwA2_h,
      ← Matrix.add_kronecker]
  have hc1sub : jwAnnih 1 - (jwAnnih 1)ᴴ = (jwZ2 ⊗ₖ (jwA2 - jwAd2)) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    simp only [jwAnnih, Matrix.conjTranspose_kronecker, jwI2_h, jwZ2_h, jwA2_h,
      ← kronecker_sub_left, ← kronecker_sub_right]
  have hX : jwXL = (jwX2 ⊗ₖ jwY2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    rw [jwXL, hc0sub, hc1sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, jwI2_mul, jwI2_mul, ← Matrix.smul_kronecker]
    congr 1
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [jwX2, jwY2, jwZ2, jwA2, jwAd2, Matrix.kronecker_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.I_sq]
  have hY : jwYL = (jwY2 ⊗ₖ jwY2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    rw [jwYL, hc0add, hc1sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, jwI2_mul, jwI2_mul]
    congr 1
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [jwY2, jwZ2, jwA2, jwAd2, Matrix.kronecker_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.I_sq]
  have hZ : jwZL = (jwZ2 ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    have h1 : (1 : Matrix FourModes FourModes ℂ) = (jwI2 ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
      rw [jwI2_eq_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have hN0 : (jwAnnih 0)ᴴ * jwAnnih 0 = ((jwAd2 * jwA2) ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
      simp only [jwAnnih, Matrix.conjTranspose_kronecker, jwI2_h, jwA2_h,
        ← Matrix.mul_kronecker_mul, jwI2_mul]
    rw [jwZL, h1, hN0, ← Matrix.smul_kronecker, ← kronecker_sub_left]
    congr 1
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [jwI2, jwZ2, jwA2, jwAd2, Matrix.kronecker_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
  exact ⟨hX, hY, hZ⟩

private theorem jw_even_unit_facts :
    (∀ a b : Qubit, jwEvenUnit a b =
      (Matrix.single a b (1 : ℂ) ⊗ₖ (if a = b then jwI2 else jwY2)) ⊗ₖ (jwI2 ⊗ₖ jwI2)) ∧
    (∀ a b c d : Qubit, jwEvenUnit a b * jwEvenUnit c d = if b = c then jwEvenUnit a d else 0) ∧
    (∀ a b : Qubit, (jwEvenUnit a b)ᴴ = jwEvenUnit b a) ∧
    (∑ a : Qubit, jwEvenUnit a a = 1) := by
  have hP := jw_unital_pauli_forms
  have h1 : (1 : Matrix FourModes FourModes ℂ) = (jwI2 ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    rw [jwI2_eq_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hY2h : jwY2ᴴ = jwY2 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [jwY2, Matrix.conjTranspose_apply]
  have hY2sq : jwY2 * jwY2 = jwI2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [jwI2, jwY2, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]
  have h00 : (2 : ℂ)⁻¹ • (jwI2 ⊗ₖ jwI2 + jwZ2 ⊗ₖ jwI2) =
      Matrix.single (0 : Qubit) 0 (1 : ℂ) ⊗ₖ jwI2 := by
    ext ⟨x, y⟩ ⟨u, v⟩; fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
      norm_num [jwI2, jwZ2, Matrix.kronecker_apply, Matrix.single_apply]
  have h11 : (2 : ℂ)⁻¹ • (jwI2 ⊗ₖ jwI2 - jwZ2 ⊗ₖ jwI2) =
      Matrix.single (1 : Qubit) 1 (1 : ℂ) ⊗ₖ jwI2 := by
    ext ⟨x, y⟩ ⟨u, v⟩; fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
      norm_num [jwI2, jwZ2, Matrix.kronecker_apply, Matrix.single_apply]
  have h01 : (2 : ℂ)⁻¹ • (jwX2 ⊗ₖ jwY2 + Complex.I • (jwY2 ⊗ₖ jwY2)) =
      Matrix.single (0 : Qubit) 1 (1 : ℂ) ⊗ₖ jwY2 := by
    ext ⟨x, y⟩ ⟨u, v⟩; fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
      (norm_num [jwX2, jwY2, Matrix.kronecker_apply, Matrix.single_apply, Complex.I_sq]; try ring)
  have h10 : (2 : ℂ)⁻¹ • (jwX2 ⊗ₖ jwY2 - Complex.I • (jwY2 ⊗ₖ jwY2)) =
      Matrix.single (1 : Qubit) 0 (1 : ℂ) ⊗ₖ jwY2 := by
    ext ⟨x, y⟩ ⟨u, v⟩; fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
      (norm_num [jwX2, jwY2, Matrix.kronecker_apply, Matrix.single_apply, Complex.I_sq]; try ring)
  have hForm : ∀ a b : Qubit, jwEvenUnit a b =
      (Matrix.single a b (1 : ℂ) ⊗ₖ (if a = b then jwI2 else jwY2)) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    intro a b
    fin_cases a <;> fin_cases b
    · change (2 : ℂ)⁻¹ • (1 + jwZL) =
        (Matrix.single (0 : Qubit) 0 (1 : ℂ) ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2)
      rw [h1, hP.2.2, ← Matrix.add_kronecker, ← Matrix.smul_kronecker, h00]
    · change (2 : ℂ)⁻¹ • (jwXL + Complex.I • jwYL) =
        (Matrix.single (0 : Qubit) 1 (1 : ℂ) ⊗ₖ jwY2) ⊗ₖ (jwI2 ⊗ₖ jwI2)
      rw [hP.1, hP.2.1, ← Matrix.smul_kronecker, ← Matrix.add_kronecker, ← Matrix.smul_kronecker, h01]
    · change (2 : ℂ)⁻¹ • (jwXL - Complex.I • jwYL) =
        (Matrix.single (1 : Qubit) 0 (1 : ℂ) ⊗ₖ jwY2) ⊗ₖ (jwI2 ⊗ₖ jwI2)
      rw [hP.1, hP.2.1, ← Matrix.smul_kronecker, ← kronecker_sub_left, ← Matrix.smul_kronecker, h10]
    · change (2 : ℂ)⁻¹ • (1 - jwZL) =
        (Matrix.single (1 : Qubit) 1 (1 : ℂ) ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2)
      rw [h1, hP.2.2, ← kronecker_sub_left, ← Matrix.smul_kronecker, h11]
  have hMul : ∀ a b c d : Qubit,
      jwEvenUnit a b * jwEvenUnit c d = if b = c then jwEvenUnit a d else 0 := by
    intro a b c d
    rw [hForm a b, hForm c d, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, jwI2_mul]
    by_cases hbc : b = c
    · subst hbc
      rw [if_pos rfl, hForm a d, Matrix.single_mul_single_same, one_mul]
      congr 2
      fin_cases a <;> fin_cases b <;> fin_cases d <;>
        simp [jwI2_mul, jw_mul_I2, hY2sq]
    · rw [if_neg hbc]
      simp [Matrix.single_mul_single_of_ne, hbc]
  have hStar : ∀ a b : Qubit, (jwEvenUnit a b)ᴴ = jwEvenUnit b a := by
    intro a b
    rw [hForm a b, hForm b a, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, star_one, jwI2_h]
    congr 2
    fin_cases a <;> fin_cases b <;> simp [jwI2_h, hY2h]
  have hSum : ∑ a : Qubit, jwEvenUnit a a = 1 := by
    simp only [Fin.sum_univ_two, hForm, ↓reduceIte, ← Matrix.add_kronecker, h1]
    congr 1
    ext ⟨x, y⟩ ⟨u, v⟩
    fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
      norm_num [jwI2, Matrix.kronecker_apply, Matrix.single_apply]
  exact ⟨hForm, hMul, hStar, hSum⟩

/-- Genuine **unital** `StarAlgHom` `M₂(ℂ) →⋆ₐ[ℂ] M₁₆(ℂ)` realizing the two-mode
even-parity fermionic qubit on ALL of `ℂ¹⁶` (maps `1 ↦ 1`, zero occupation postselection,
zero remote Majorana modes, directly instantiating `ι_M` in Theorem 5!). -/
def jwEvenQubitHom : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] Matrix FourModes FourModes ℂ where
  toFun := jwEvenQubitMap
  map_one' := by
    unfold jwEvenQubitMap
    have hdiag : ∀ a : Qubit,
        (∑ b : Qubit, (1 : Matrix Qubit Qubit ℂ) a b • jwEvenUnit a b) = jwEvenUnit a a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag]
    exact jw_even_unit_facts.2.2.2
  map_mul' M N := by
    unfold jwEvenQubitMap
    have hLU_mul := jw_even_unit_facts.2.1
    calc ∑ a : Qubit, ∑ d : Qubit, (M * N) a d • jwEvenUnit a d
        = ∑ a : Qubit, ∑ d : Qubit, ∑ b : Qubit, (M a b * N b d) • jwEvenUnit a d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Matrix.mul_apply, Finset.sum_smul]
      _ = ∑ a : Qubit, ∑ b : Qubit, ∑ d : Qubit, (M a b * N b d) • jwEvenUnit a d := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit, ∑ d : Qubit,
            (M a b • jwEvenUnit a b) * (N c d • jwEvenUnit c d) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          symm
          rw [Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun d _ => ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hLU_mul, if_pos rfl]
          · intro c _ hne
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hLU_mul, if_neg hne.symm, smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (∑ a : Qubit, ∑ b : Qubit, M a b • jwEvenUnit a b) *
          (∑ c : Qubit, ∑ d : Qubit, N c d • jwEvenUnit c d) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
  map_zero' := by
    simp [jwEvenQubitMap]
  map_add' M N := by
    simp only [jwEvenQubitMap, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, jwEvenQubitMap]
    have hdiag : ∀ a : Qubit,
        (∑ b : Qubit, (c • (1 : Matrix Qubit Qubit ℂ)) a b • jwEvenUnit a b) =
          c • jwEvenUnit a a := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag, ← Finset.smul_sum, jw_even_unit_facts.2.2.2]
  map_star' M := by
    simp only [Matrix.star_eq_conjTranspose, jwEvenQubitMap, Matrix.conjTranspose_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, jw_even_unit_facts.2.2.1 a b]
    rfl

/-- Theorem 4 (Part (ii) — concrete 4-mode Jordan–Wigner CAR **unital** even-parity qubit):
1. `jwAnnih` satisfies the exact 4-mode CAR relations `{c_i, c_j} = 0` and
   `{c_i, c_jᴴ} = δ_{ij} 1` on `ℂ¹⁶`;
2. `(jwXL, jwYL, jwZL)` are Hermitian quadratic even-parity operators in `(c_0, c_0ᴴ, c_1, c_1ᴴ)`
   satisfying the exact Pauli algebra on ALL of `ℂ¹⁶` (`X_L² = Y_L² = Z_L² = 1`,
   `X_L Y_L = i Z_L`, `Y_L Z_L = i X_L`, `Z_L X_L = i Y_L`) — ZERO occupation postselection
   and ZERO remote Majorana modes;
3. `jwEvenQubitHom : M₂(ℂ) →⋆ₐ[ℂ] M₁₆(ℂ)` is a genuine **unital** `StarAlgHom` (`1 ↦ 1`,
   `jwX2 ↦ jwXL`, `jwY2 ↦ jwYL`, `jwZ2 ↦ jwZL`), directly compatible with `ι_M` in Theorem 5;
4. Every operator `jwEvenQubitHom M` commutes with EVERY `(jwI2 ⊗ₖ jwI2) ⊗ₖ B` and EVERY
   disjoint even fermionic quadratic operator on modes `(2, 3)` (`c_a c_b`, `c_aᴴ c_b`,
   `c_aᴴ c_bᴴ` for `a, b ∈ {2, 3}`). -/
theorem realization2_jw_even_parity_qubit :
    (∀ i j : Fin 4, jwAnnih i * jwAnnih j + jwAnnih j * jwAnnih i = 0) ∧
    (∀ i j : Fin 4, jwAnnih i * (jwAnnih j)ᴴ + (jwAnnih j)ᴴ * jwAnnih i =
      if i = j then 1 else 0) ∧
    (jwXLᴴ = jwXL ∧ jwYLᴴ = jwYL ∧ jwZLᴴ = jwZL) ∧
    (jwXL * jwXL = 1 ∧ jwYL * jwYL = 1 ∧ jwZL * jwZL = 1) ∧
    (jwXL * jwYL = Complex.I • jwZL ∧ jwYL * jwZL = Complex.I • jwXL ∧
      jwZL * jwXL = Complex.I • jwYL) ∧
    (jwEvenQubitHom 1 = 1 ∧ jwEvenQubitHom jwX2 = jwXL ∧
      jwEvenQubitHom jwY2 = jwYL ∧ jwEvenQubitHom jwZ2 = jwZL) ∧
    (∀ (M : Matrix Qubit Qubit ℂ) (B : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ),
      Commute (jwEvenQubitHom M) ((jwI2 ⊗ₖ jwI2) ⊗ₖ B)) ∧
    (∀ (M : Matrix Qubit Qubit ℂ) (a b : Fin 4),
      (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) →
      Commute (jwEvenQubitHom M) (jwAnnih a * jwAnnih b) ∧
      Commute (jwEvenQubitHom M) ((jwAnnih a)ᴴ * jwAnnih b) ∧
      Commute (jwEvenQubitHom M) ((jwAnnih a)ᴴ * (jwAnnih b)ᴴ)) := by
  have hP := jw_unital_pauli_forms
  have hI4 : (1 : Matrix FourModes FourModes ℂ) = (jwI2 ⊗ₖ jwI2) ⊗ₖ (jwI2 ⊗ₖ jwI2) := by
    rw [jwI2_eq_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hCAR1 : ∀ i j : Fin 4, jwAnnih i * jwAnnih j + jwAnnih j * jwAnnih i = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [jwAnnih, ← Matrix.mul_kronecker_mul,
        jwZ2_sq, jwA2_sq, jwZ2_A2, jwA2_Z2, jwI2_mul, jw_mul_I2,
        Matrix.zero_kronecker, Matrix.kronecker_zero, kronecker_neg_left, kronecker_neg_right,
        add_zero, neg_add_cancel, add_neg_cancel]
  have hCAR2 : ∀ i j : Fin 4, jwAnnih i * (jwAnnih j)ᴴ + (jwAnnih j)ᴴ * jwAnnih i =
      if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [jwAnnih, Matrix.conjTranspose_kronecker, jwI2_h, jwZ2_h, jwA2_h,
        ← Matrix.mul_kronecker_mul, hI4,
        jwZ2_sq, jwZ2_A2, jwA2_Z2, jwZ2_Ad2, jwAd2_Z2, jwI2_mul, jw_mul_I2,
        kronecker_neg_left, kronecker_neg_right,
        ← Matrix.add_kronecker, ← Matrix.kronecker_add,
        jwA2_car]
  have hPauli2 :
      jwX2ᴴ = jwX2 ∧ jwY2ᴴ = jwY2 ∧ jwZ2ᴴ = jwZ2 ∧
      jwX2 * jwX2 = jwI2 ∧ jwY2 * jwY2 = jwI2 ∧ jwZ2 * jwZ2 = jwI2 ∧
      jwX2 * jwY2 = Complex.I • jwZ2 ∧ jwY2 * jwZ2 = Complex.I • jwX2 ∧
      jwZ2 * jwX2 = Complex.I • jwY2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [jwI2, jwX2, jwY2, jwZ2, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Complex.I_sq])
  have hHomPauli : jwEvenQubitHom jwX2 = jwXL ∧
      jwEvenQubitHom jwY2 = jwYL ∧ jwEvenQubitHom jwZ2 = jwZL := by
    have hU := jw_even_unit_facts.1
    refine ⟨?_, ?_, ?_⟩ <;>
      · change ∑ a : Qubit, ∑ b : Qubit, _ • jwEvenUnit a b = _
        simp only [Fin.sum_univ_two, hU, hP.1, hP.2.1, hP.2.2,
          ← Matrix.add_kronecker, ← Matrix.smul_kronecker, ↓reduceIte, Fin.reduceEq]
        congr 1
        ext ⟨x, y⟩ ⟨u, v⟩
        fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
          norm_num [jwI2, jwX2, jwY2, jwZ2, Matrix.kronecker_apply, Matrix.single_apply,
            Complex.I_sq]
  have hCommB : ∀ (M : Matrix Qubit Qubit ℂ)
      (B : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ),
      Commute (jwEvenQubitHom M) ((jwI2 ⊗ₖ jwI2) ⊗ₖ B) := by
    intro M B
    change Commute (∑ a : Qubit, ∑ b : Qubit, M a b • jwEvenUnit a b) ((jwI2 ⊗ₖ jwI2) ⊗ₖ B)
    refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_
    refine Commute.smul_left ?_ (M a b)
    rw [jw_even_unit_facts.1 a b]
    unfold Commute SemiconjBy
    have hI22 : (jwI2 ⊗ₖ jwI2 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) = 1 := by
      rw [jwI2_eq_one, Matrix.one_kronecker_one]
    rw [hI22, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hDisjoint : ∀ (M : Matrix Qubit Qubit ℂ) (a b : Fin 4),
      (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) →
      Commute (jwEvenQubitHom M) (jwAnnih a * jwAnnih b) ∧
      Commute (jwEvenQubitHom M) ((jwAnnih a)ᴴ * jwAnnih b) ∧
      Commute (jwEvenQubitHom M) ((jwAnnih a)ᴴ * (jwAnnih b)ᴴ) := by
    intro M a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [jwAnnih, Matrix.conjTranspose_kronecker, jwZ2_h,
          ← Matrix.mul_kronecker_mul, jwZ2_sq]
        exact hCommB M _
  refine ⟨hCAR1, hCAR2, ?_, ?_, ?_, ⟨map_one jwEvenQubitHom, hHomPauli⟩, hCommB, hDisjoint⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hP.1, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_kronecker, hPauli2.1, hPauli2.2.1, jwI2_h]
    · rw [hP.2.1, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_kronecker, hPauli2.2.1, jwI2_h]
    · rw [hP.2.2, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_kronecker, hPauli2.2.2.1, jwI2_h]
  · refine ⟨?_, ?_, ?_⟩
    · rw [hP.1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hPauli2.2.2.2.1, hPauli2.2.2.2.2.1, jwI2_mul, hI4]
    · rw [hP.2.1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hPauli2.2.2.2.2.1, jwI2_mul, hI4]
    · rw [hP.2.2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hPauli2.2.2.2.2.2.1, jwI2_mul, hI4]
  · refine ⟨?_, ?_, ?_⟩
    · rw [hP.1, hP.2.1, hP.2.2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hPauli2.2.2.2.2.2.2.1, hPauli2.2.2.2.2.1, jwI2_mul,
        Matrix.smul_kronecker, Matrix.smul_kronecker]
    · rw [hP.2.1, hP.2.2, hP.1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hPauli2.2.2.2.2.2.2.2.1, jw_mul_I2, jwI2_mul,
        Matrix.smul_kronecker, Matrix.smul_kronecker]
    · rw [hP.2.2, hP.1, hP.2.1, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, hPauli2.2.2.2.2.2.2.2.2, jwI2_mul, jwI2_mul,
        Matrix.smul_kronecker, Matrix.smul_kronecker]

/-- Index equivalence `((M, R), D) ≃ Fin 8` matching `MonogamyMatrix.tripleIndex`. -/
def jtTripleIdx : (Qubit × Qubit) × Qubit ≃ Fin 8 :=
  (Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex

/-- Held-memory-to-reference Bell overlap in any C*-algebra `𝒜` with commuting qubit
*-subalgebras `ι_M, ι_R : M₂(ℂ) →⋆ₐ[ℂ] 𝒜` and state `ω : 𝒜 →ₚ[ℂ] ℂ`. -/
def cstarHeldMemoryBellOverlap {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ)
    (ι_M ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜) : ℝ :=
  (ω (∑ a : Qubit, ∑ b : Qubit,
    (2 : ℂ)⁻¹ • (ι_M (Matrix.single a b 1) * ι_R (Matrix.single a b 1)))).re

/-- Simultaneous-outgoing-algebra decoder-to-reference Bell overlap in `𝒜`. -/
def cstarDecoderBellOverlap {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ)
    (ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜) : ℝ :=
  (ω (∑ a : Qubit, ∑ b : Qubit,
    (2 : ℂ)⁻¹ • (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1)))).re

private def jtFunctionalMatrix {J : Type*} [Fintype J] [DecidableEq J]
    (φ : Matrix J J ℂ →ₗ[ℂ] ℂ) : Matrix J J ℂ :=
  fun i j => φ (Matrix.single j i 1)

private theorem jt_functional_matrix_pairing {J : Type*} [Fintype J] [DecidableEq J]
    (φ : Matrix J J ℂ →ₗ[ℂ] ℂ) (X : Matrix J J ℂ) :
    (jtFunctionalMatrix φ * X).trace = φ X := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, jtFunctionalMatrix, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- Theorem 5 (Part (ii) — C*-algebraic commuting-decoder monogamy lift and `K28` bounds):
for ANY C*-algebra `𝒜` (finite- or infinite-dimensional), ANY normalized state `ω : 𝒜 →ₚ[ℂ] ℂ`,
ANY commuting unital qubit *-homomorphisms `ι_M, ι_R : M₂(ℂ) →⋆ₐ[ℂ] 𝒜` (for instance
`ι_M = jwEvenQubitHom` from Theorem 4 on `M₁₆(ℂ)`!), and ANY commuting unital 4-positive
(completely positive) qubit decoder `𝒟 : M₂(ℂ) →ₗ[ℂ] 𝒜` on the simultaneous postcollector
outgoing algebra:
1. There exists an explicit induced 3-qubit density `ρ : Density (Fin 8)` whose
   `infallFidelity ρ = cstarHeldMemoryBellOverlap ω ι_M ι_R` and
   `exteriorFidelity ρ = cstarDecoderBellOverlap ω ι_R 𝒟`;
2. By `MonogamyBound.all_density_monogamy ρ`,
   `cstarHeldMemoryBellOverlap ω ι_M ι_R + cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2`;
3. For any handoff error budget `e_m = e_prep + e_trans + e_track + e_fail ≤ 1/64000`
   with `1 - e_m ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R`, we have:
   - `63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R`, AND
   - `cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 1 / 2 + e_m ≤ 32001 / 64000` (`K28`). -/
theorem realization2_jt_held_memory_monogamy_ceiling
    {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι_M ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (hMR : ∀ X Y, Commute (ι_M X) (ι_R Y))
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜)
    (h𝒟1 : 𝒟 1 = 1)
    (h𝒟star : ∀ X, 𝒟 (star X) = star (𝒟 X))
    (h𝒟M : ∀ X Y, Commute (ι_M X) (𝒟 Y))
    (h𝒟R : ∀ X Y, Commute (ι_R X) (𝒟 Y))
    (h𝒟_cp4 : ∀ (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ),
      Y.PosSemidef →
      ∀ (v : Qubit × Qubit → 𝒜),
        0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          star (v p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * v q)
    (e_prep e_trans e_track e_fail : ℝ)
    (he_budget : e_prep + e_trans + e_track + e_fail ≤ 1 / 64000)
    (hHeld : 1 - (e_prep + e_trans + e_track + e_fail) ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R) :
    (∃ ρ : Density (Fin 8),
      infallFidelity ρ = cstarHeldMemoryBellOverlap ω ι_M ι_R ∧
      exteriorFidelity ρ = cstarDecoderBellOverlap ω ι_R 𝒟) ∧
    cstarHeldMemoryBellOverlap ω ι_M ι_R + cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2 ∧
    63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R ∧
    cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 1 / 2 + (e_prep + e_trans + e_track + e_fail) ∧
    cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000 := by
  let E_MR (p q : Qubit × Qubit) : 𝒜 :=
    ι_M (Matrix.single p.1 q.1 1) * ι_R (Matrix.single p.2 q.2 1)
  have hEMR_star : ∀ p q, star (E_MR p q) = E_MR q p := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [E_MR, star_mul, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single, star_one]
    exact (hMR _ _).eq.symm
  have hEMR_mul : ∀ p q r s, E_MR p q * E_MR r s = if q = r then E_MR p s else 0 := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨r1, r2⟩ ⟨s1, s2⟩
    simp only [E_MR]
    calc (ι_M (Matrix.single p1 q1 1) * ι_R (Matrix.single p2 q2 1)) *
          (ι_M (Matrix.single r1 s1 1) * ι_R (Matrix.single r2 s2 1))
        = (ι_M (Matrix.single p1 q1 1) * ι_M (Matrix.single r1 s1 1)) *
          (ι_R (Matrix.single p2 q2 1) * ι_R (Matrix.single r2 s2 1)) := by
            rw [mul_assoc, ← mul_assoc (ι_R _), (hMR _ _).eq.symm, mul_assoc, ← mul_assoc]
      _ = ι_M (Matrix.single p1 q1 1 * Matrix.single r1 s1 1) *
          ι_R (Matrix.single p2 q2 1 * Matrix.single r2 s2 1) := by rw [map_mul, map_mul]
      _ = if (q1, q2) = (r1, r2) then E_MR (p1, p2) (s1, s2) else 0 := by
            by_cases h1 : q1 = r1 <;> by_cases h2 : q2 = r2
            · subst h1; subst h2
              simp [Matrix.single_mul_single_same, E_MR]
            · subst h1
              simp [Matrix.single_mul_single_of_ne, h2]
            · simp [Matrix.single_mul_single_of_ne, h1]
            · simp [Matrix.single_mul_single_of_ne, h1]
  have hEMR_sum : ∑ p : Qubit × Qubit, E_MR p p = 1 := by
    have hM1 : ∑ a : Qubit, (Matrix.single a a (1 : ℂ) : Matrix Qubit Qubit ℂ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two]
    calc ∑ p : Qubit × Qubit, E_MR p p
        = ∑ a : Qubit, ∑ b : Qubit, ι_M (Matrix.single a a 1) * ι_R (Matrix.single b b 1) :=
            Fintype.sum_prod_type _
      _ = (∑ a : Qubit, ι_M (Matrix.single a a 1)) * (∑ b : Qubit, ι_R (Matrix.single b b 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ι_M 1 * ι_R 1 := by rw [← map_sum, ← map_sum, hM1]
      _ = 1 := by rw [map_one, map_one, one_mul]
  have hEMR_comm_D : ∀ p q Z, Commute (E_MR p q) (𝒟 Z) := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ Z
    exact (h𝒟M _ Z).mul_left (h𝒟R _ Z)
  let blockOf (p q : Qubit × Qubit) : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ :=
    { toFun := fun X => Matrix.of fun a b => X (jtTripleIdx (p, a)) (jtTripleIdx (q, b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ_MRD : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] 𝒜 :=
    ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
      (LinearMap.mulLeft ℂ (E_MR p q)).comp (𝒟.comp (blockOf p q))
  have hΦ_apply : ∀ X, Φ_MRD X =
      ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
        E_MR p q * 𝒟 (Matrix.of fun a b => X (jtTripleIdx (p, a)) (jtTripleIdx (q, b))) := by
    intro X
    simp only [Φ_MRD, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, blockOf,
      LinearMap.coe_mk, AddHom.coe_mk]
  have hΦ_one : Φ_MRD 1 = 1 := by
    rw [hΦ_apply]
    have hblk : ∀ p q : Qubit × Qubit,
        (Matrix.of fun a b => (1 : Matrix (Fin 8) (Fin 8) ℂ) (jtTripleIdx (p, a)) (jtTripleIdx (q, b))) =
          if p = q then 1 else 0 := by
      intro p q
      ext a b
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, Matrix.of_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
          Prod.mk.injEq, true_and]
      · simp only [hpq, ↓reduceIte, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, false_and]
    simp_rw [hblk]
    have hrow : ∀ p : Qubit × Qubit,
        (∑ q : Qubit × Qubit, E_MR p q * 𝒟 (if p = q then 1 else 0)) = E_MR p p := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, h𝒟1, mul_one]
      · intro q _ hne
        simp only [hne.symm, ↓reduceIte, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow]
    exact hEMR_sum
  have hΦ_star : ∀ X, Φ_MRD (star X) = star (Φ_MRD X) := by
    intro X
    rw [hΦ_apply, hΦ_apply, star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hblk_star :
        (Matrix.of fun a b => (star X) (jtTripleIdx (q, a)) (jtTripleIdx (p, b))) =
          star (Matrix.of fun a b => X (jtTripleIdx (p, a)) (jtTripleIdx (q, b))) := by
      ext a b
      simp
    have hc := hEMR_comm_D q p (star (Matrix.of fun a b => X (jtTripleIdx (p, a)) (jtTripleIdx (q, b))))
    rw [h𝒟star] at hc
    rw [hblk_star, h𝒟star, star_mul, hEMR_star p q, hc.eq]
  have hΦ_pos : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, X.PosSemidef → 0 ≤ Φ_MRD X := by
    intro X hX
    let Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ :=
      X.submatrix jtTripleIdx jtTripleIdx
    have hY : Y.PosSemidef := hX.submatrix jtTripleIdx
    have hcp := h𝒟_cp4 Y hY (fun p => E_MR (0, 0) p)
    have heq : (∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
        star (E_MR (0, 0) p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * E_MR (0, 0) q) =
        Φ_MRD X := by
      rw [hΦ_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hEMR_star (0, 0) p, mul_assoc, (hEMR_comm_D (0, 0) q _).eq.symm, ← mul_assoc,
        hEMR_mul p (0, 0) (0, 0) q, if_pos rfl]
      rfl
    rw [← heq]
    exact hcp
  let φ : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] ℂ := ω.toLinearMap.comp Φ_MRD
  have hφ_pos : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, X.PosSemidef → 0 ≤ φ X := by
    intro X hX
    exact ω.map_nonneg (hΦ_pos X hX)
  have hφ_star : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, φ (star X) = star (φ X) := by
    intro X
    change ω (Φ_MRD (star X)) = star (ω (Φ_MRD X))
    rw [hΦ_star X, map_star]
  have hρ_psd : (jtFunctionalMatrix φ).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      change star (φ (Matrix.single i j 1)) = φ (Matrix.single j i 1)
      rw [← hφ_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
    · intro x
      have he := jt_functional_matrix_pairing φ (Matrix.vecMulVec x (star x))
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at he
      rw [he]
      exact hφ_pos _ (Matrix.posSemidef_vecMulVec_self_star x)
  have hρ_tr : (jtFunctionalMatrix φ).trace = 1 := by
    have h1 := jt_functional_matrix_pairing φ 1
    rw [Matrix.mul_one] at h1
    rw [h1]
    change ω (Φ_MRD 1) = 1
    rw [hΦ_one, hω]
  let ρ : Density (Fin 8) := ⟨jtFunctionalMatrix φ, hρ_psd, hρ_tr⟩
  have hInfall_Φ : Φ_MRD infallProjector =
      ∑ a : Qubit, ∑ b : Qubit,
        (2 : ℂ)⁻¹ • (ι_M (Matrix.single a b 1) * ι_R (Matrix.single a b 1)) := by
    rw [hΦ_apply]
    have hblk : ∀ p q : Qubit × Qubit,
        (Matrix.of fun a b => infallProjector (jtTripleIdx (p, a)) (jtTripleIdx (q, b))) =
          (if p.1 = p.2 ∧ q.1 = q.2 then (2 : ℂ)⁻¹ else 0) • (1 : Matrix Qubit Qubit ℂ) := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩
      ext a b
      simp only [infallProjector, jtTripleIdx, relocate, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, bell_density_entry]
      split_ifs <;> simp
    simp_rw [hblk, map_smul, h𝒟1, mul_smul_comm, mul_one]
    have hsum : (∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
        (if p.1 = p.2 ∧ q.1 = q.2 then (2 : ℂ)⁻¹ else 0) • E_MR p q) =
        ∑ a : Qubit, ∑ b : Qubit, (2 : ℂ)⁻¹ • E_MR (a, a) (b, b) := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, zero_smul, add_zero,
        zero_add, Fin.reduceEq, and_false, false_and, and_self]
    exact hsum
  have hExt_Φ : Φ_MRD exteriorProjector =
      ∑ a : Qubit, ∑ b : Qubit,
        (2 : ℂ)⁻¹ • (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1)) := by
    rw [hΦ_apply]
    have hblk : ∀ p q : Qubit × Qubit,
        (Matrix.of fun a b => exteriorProjector (jtTripleIdx (p, a)) (jtTripleIdx (q, b))) =
          if p.1 = q.1 then (2 : ℂ)⁻¹ • Matrix.single p.2 q.2 (1 : ℂ) else 0 := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩
      ext a b
      simp only [exteriorProjector, jtTripleIdx, relocate, Equiv.trans_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.prodAssoc_apply,
        Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply, bell_density_entry]
      by_cases h1 : p1 = q1
      · subst h1
        simp only [↓reduceIte, one_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        by_cases h2 : p2 = a ∧ q2 = b
        · rcases h2 with ⟨rfl, rfl⟩; simp
        · rw [if_neg h2, if_neg (fun ⟨hp, hq⟩ => h2 ⟨hp, hq⟩), mul_zero]
      · simp [h1]
    simp_rw [hblk]
    have hM1 : ∑ m : Qubit, ι_M (Matrix.single m m 1) = 1 := by
      have h1 : ∑ m : Qubit, (Matrix.single m m (1 : ℂ) : Matrix Qubit Qubit ℂ) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two]
      rw [← map_sum, h1, map_one]
    calc ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          E_MR p q * 𝒟 (if p.1 = q.1 then (2 : ℂ)⁻¹ • Matrix.single p.2 q.2 1 else 0)
        = ∑ m : Qubit, ∑ a : Qubit, ∑ n : Qubit, ∑ b : Qubit,
            E_MR (m, a) (n, b) *
              𝒟 (if m = n then (2 : ℂ)⁻¹ • Matrix.single a b 1 else 0) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ m : Qubit, ∑ a : Qubit, ∑ b : Qubit,
            E_MR (m, a) (m, b) * ((2 : ℂ)⁻¹ • 𝒟 (Matrix.single a b 1)) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, map_smul]
          · intro n _ hne
            simp only [hne.symm, ↓reduceIte, map_zero, mul_zero, Finset.sum_const_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a : Qubit, ∑ b : Qubit,
            (2 : ℂ)⁻¹ • ((∑ m : Qubit, ι_M (Matrix.single m m 1)) *
              (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [E_MR, mul_smul_comm, ← Finset.smul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ a : Qubit, ∑ b : Qubit,
            (2 : ℂ)⁻¹ • (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1)) := by
          simp only [hM1, one_mul]
  have hInfall : infallFidelity ρ = cstarHeldMemoryBellOverlap ω ι_M ι_R := by
    unfold infallFidelity cstarHeldMemoryBellOverlap
    rw [Matrix.trace_mul_comm]
    change ((jtFunctionalMatrix φ * infallProjector).trace).re = _
    rw [jt_functional_matrix_pairing]
    change (ω (Φ_MRD infallProjector)).re = _
    rw [hInfall_Φ]
  have hExt : exteriorFidelity ρ = cstarDecoderBellOverlap ω ι_R 𝒟 := by
    unfold exteriorFidelity cstarDecoderBellOverlap
    rw [Matrix.trace_mul_comm]
    change ((jtFunctionalMatrix φ * exteriorProjector).trace).re = _
    rw [jt_functional_matrix_pairing]
    change (ω (Φ_MRD exteriorProjector)).re = _
    rw [hExt_Φ]
  have hMono : cstarHeldMemoryBellOverlap ω ι_M ι_R + cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2 := by
    rw [← hInfall, ← hExt]
    exact all_density_monogamy ρ
  refine ⟨⟨ρ, hInfall, hExt⟩, hMono, by linarith, by linarith, by linarith⟩

/-! ### Part (iii): Single-action Einstein static universe on `ℝ × S³` -/

/-- Radial-exponential coframe map `X(t, n̂) = e^t n̂ : ℝ × S³ → ℝ⁴ \ {0}`. -/
def esuX (t : ℝ) (n : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => Real.exp t * n i

/-- Explicit smooth inverse `(t, n̂) = ((1/2) log ‖X‖², X / ‖X‖)` on `ℝ⁴ \ {0}`. -/
def esuXInv (X : Fin 4 → ℝ) : ℝ × (Fin 4 → ℝ) :=
  ((1 / 2 : ℝ) * Real.log (∑ i : Fin 4, (X i) ^ 2),
   fun i => X i / Real.sqrt (∑ j : Fin 4, (X j) ^ 2))

/-- Differential `dX_{(t, n̂)}(dt, dn) = e^t (dt • n̂ + dn)` mapping `ℝ × T_n S³ → ℝ⁴`. -/
def esuDX (t : ℝ) (n : Fin 4 → ℝ) (dt : ℝ) (dn : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => Real.exp t * (dt * n i + dn i)

/-- Explicit inverse differential `dX_{(t, n̂)}^{-1}(v) = (e^{-t}(n̂·v), e^{-t}(v - (n̂·v)n̂))`. -/
def esuDXInv (t : ℝ) (n : Fin 4 → ℝ) (v : Fin 4 → ℝ) : ℝ × (Fin 4 → ℝ) :=
  let dot := ∑ i : Fin 4, n i * v i
  (Real.exp (-t) * dot, fun i => Real.exp (-t) * (v i - dot * n i))

/-- Theorem 6 (Part (iii) — exact ESU diffeomorphism `X = e^t n̂`, calculus derivatives
`dX` / `d(X⁻¹)`, and Ward-to-Euler return):
1. `esuX` and `esuXInv` are exact mutual inverses between `ℝ × S³` (`∑ i, (n i)^2 = 1`)
   and `ℝ⁴ \ {0}` (`X ≠ 0`);
2. **Exact calculus derivatives (`HasDerivAt`):**
   - For ANY differentiable curve `(t(s), n(s))` at `s₀`, the derivative of `s ↦ esuX (t s) (n s)`
     is identically `esuDX (t s₀) (n s₀) dt dn`;
   - For ANY differentiable curve `X(s)` with `X s₀ ≠ 0`, the derivative of `s ↦ esuXInv (X s)`
     is identically `esuDXInv (esuXInv (X s₀)).1 (esuXInv (X s₀)).2 v`;
3. At every `(t, n̂) ∈ ℝ × S³`, `esuDX` and `esuDXInv` are exact mutual inverses between
   `ℝ × T_{n̂} S³` (`∑ i, n i * dn i = 0`) and `ℝ⁴`, with positive-definite 4-field kinetic norm
   `∑ i, (esuDX t n dt dn i)^2 = e^{2t} (dt^2 + ∑ i, (dn i)^2)`;
4. **Einstein + total Ward identity + scalar Euler ⇒ sourced `X`-Euler return:** if the total
   Ward identity `∑ a, E_X a * esuDX t n dt dn a + E_φ * dφ dt dn = divG dt dn` holds for all
   tangent directions `(dt, dn) ∈ ℝ × T_{n̂} S³`, and both Einstein (`divG = 0`) and the scalar
   Euler equation (`E_φ = 0`) hold, then invertibility of `dX` forces `E_X = 0` identically. -/
theorem realization3_esu_diffeomorphism_and_ward_euler :
    (∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      esuX t n ≠ 0 ∧ esuXInv (esuX t n) = (t, n)) ∧
    (∀ (X : Fin 4 → ℝ), X ≠ 0 →
      (∑ i : Fin 4, ((esuXInv X).2 i) ^ 2 = 1) ∧
      esuX (esuXInv X).1 (esuXInv X).2 = X) ∧
    (∀ (t : ℝ → ℝ) (n : ℝ → Fin 4 → ℝ) (s₀ dt : ℝ) (dn : Fin 4 → ℝ),
      HasDerivAt t dt s₀ →
      (∀ i, HasDerivAt (fun s => n s i) (dn i) s₀) →
      ∀ i, HasDerivAt (fun s => esuX (t s) (n s) i) (esuDX (t s₀) (n s₀) dt dn i) s₀) ∧
    (∀ (X : ℝ → Fin 4 → ℝ) (s₀ : ℝ) (v : Fin 4 → ℝ),
      X s₀ ≠ 0 →
      (∀ i, HasDerivAt (fun s => X s i) (v i) s₀) →
      HasDerivAt (fun s => (esuXInv (X s)).1)
        (esuDXInv (esuXInv (X s₀)).1 (esuXInv (X s₀)).2 v).1 s₀ ∧
      ∀ i, HasDerivAt (fun s => (esuXInv (X s)).2 i)
        ((esuDXInv (esuXInv (X s₀)).1 (esuXInv (X s₀)).2 v).2 i) s₀) ∧
    (∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      (∀ (dt : ℝ) (dn : Fin 4 → ℝ), (∑ i : Fin 4, n i * dn i = 0) →
        esuDXInv t n (esuDX t n dt dn) = (dt, dn) ∧
        ∑ i : Fin 4, (esuDX t n dt dn i) ^ 2 =
          Real.exp (2 * t) * (dt ^ 2 + ∑ i : Fin 4, (dn i) ^ 2)) ∧
      (∀ (v : Fin 4 → ℝ),
        (∑ i : Fin 4, n i * (esuDXInv t n v).2 i = 0) ∧
        esuDX t n (esuDXInv t n v).1 (esuDXInv t n v).2 = v)) ∧
    (∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      ∀ (E_X : Fin 4 → ℝ) (E_φ : ℝ)
        (dφ divG : ℝ → (Fin 4 → ℝ) → ℝ),
        (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) →
          (∑ a : Fin 4, E_X a * esuDX t n dt dn a) + E_φ * dφ dt dn = divG dt dn) →
        (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) → divG dt dn = 0) →
        E_φ = 0 →
        E_X = 0) := by
  have hsum_pos : ∀ X : Fin 4 → ℝ, X ≠ 0 → 0 < ∑ i : Fin 4, (X i) ^ 2 := by
    intro X hX
    have hex : ∃ i, X i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hX (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hpos : 0 < (X i0) ^ 2 := sq_pos_of_ne_zero hi0
    have hle : (X i0) ^ 2 ≤ ∑ i : Fin 4, (X i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (X i)) (Finset.mem_univ i0)
    linarith
  have h1 : ∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      esuX t n ≠ 0 ∧ esuXInv (esuX t n) = (t, n) := by
    intro t n hn
    have hnormSq : ∑ i : Fin 4, (esuX t n i) ^ 2 = (Real.exp t) ^ 2 := by
      simp only [esuX, mul_pow, ← Finset.mul_sum, hn, mul_one]
    have hne : esuX t n ≠ 0 := by
      intro h0
      have : (Real.exp t) ^ 2 = 0 := by
        rw [← hnormSq]; simp [h0]
      exact (pow_ne_zero 2 (Real.exp_ne_zero t)) this
    have hsqrt : Real.sqrt (∑ i : Fin 4, (esuX t n i) ^ 2) = Real.exp t := by
      rw [hnormSq, Real.sqrt_sq (le_of_lt (Real.exp_pos t))]
    refine ⟨hne, ?_⟩
    apply Prod.ext
    · simp only [esuXInv, hnormSq, Real.log_pow, Real.log_exp]
      ring
    · funext i
      dsimp only [esuXInv]
      rw [hsqrt]
      exact mul_div_cancel_left₀ (n i) (Real.exp_ne_zero t)
  have h2 : ∀ (X : Fin 4 → ℝ), X ≠ 0 →
      (∑ i : Fin 4, ((esuXInv X).2 i) ^ 2 = 1) ∧
      esuX (esuXInv X).1 (esuXInv X).2 = X := by
    intro X hX
    have hs_pos : 0 < ∑ i : Fin 4, (X i) ^ 2 := hsum_pos X hX
    have hsqrt_pos : 0 < Real.sqrt (∑ i : Fin 4, (X i) ^ 2) := Real.sqrt_pos.mpr hs_pos
    have hsqrt_sq : (Real.sqrt (∑ i : Fin 4, (X i) ^ 2)) ^ 2 = ∑ i : Fin 4, (X i) ^ 2 :=
      Real.sq_sqrt (le_of_lt hs_pos)
    have hexp : Real.exp ((1 / 2 : ℝ) * Real.log (∑ i : Fin 4, (X i) ^ 2)) =
        Real.sqrt (∑ i : Fin 4, (X i) ^ 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs_pos, mul_comm]
    constructor
    · simp only [esuXInv, div_pow, ← Finset.sum_div, hsqrt_sq]
      exact div_self (ne_of_gt hs_pos)
    · funext i
      simp only [esuX, esuXInv, hexp]
      exact mul_div_cancel₀ (X i) (ne_of_gt hsqrt_pos)
  have hDerivF : ∀ (t : ℝ → ℝ) (n : ℝ → Fin 4 → ℝ) (s₀ dt : ℝ) (dn : Fin 4 → ℝ),
      HasDerivAt t dt s₀ →
      (∀ i, HasDerivAt (fun s => n s i) (dn i) s₀) →
      ∀ i, HasDerivAt (fun s => esuX (t s) (n s) i) (esuDX (t s₀) (n s₀) dt dn i) s₀ := by
    intro t n s₀ dt dn ht hn i
    have hexp : HasDerivAt (fun s => Real.exp (t s)) (Real.exp (t s₀) * dt) s₀ :=
      (Real.hasDerivAt_exp (t s₀)).comp s₀ ht
    have hmul := hexp.mul (hn i)
    convert hmul using 1
    dsimp only [esuDX]
    ring
  have hDerivInv : ∀ (X : ℝ → Fin 4 → ℝ) (s₀ : ℝ) (v : Fin 4 → ℝ),
      X s₀ ≠ 0 →
      (∀ i, HasDerivAt (fun s => X s i) (v i) s₀) →
      HasDerivAt (fun s => (esuXInv (X s)).1)
        (esuDXInv (esuXInv (X s₀)).1 (esuXInv (X s₀)).2 v).1 s₀ ∧
      ∀ i, HasDerivAt (fun s => (esuXInv (X s)).2 i)
        ((esuDXInv (esuXInv (X s₀)).1 (esuXInv (X s₀)).2 v).2 i) s₀ := by
    intro X s₀ v hX0 hXd
    set r2 : ℝ → ℝ := fun s => ∑ j : Fin 4, (X s j) ^ 2
    have hr2_pos : 0 < r2 s₀ := hsum_pos (X s₀) hX0
    have hr2_ne : r2 s₀ ≠ 0 := ne_of_gt hr2_pos
    set r0 : ℝ := Real.sqrt (r2 s₀)
    have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hr2_pos
    have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
    have hr0_sq : r0 ^ 2 = r2 s₀ := Real.sq_sqrt (le_of_lt hr2_pos)
    have hexp_t0 : Real.exp (esuXInv (X s₀)).1 = r0 := by
      dsimp only [esuXInv, r0, r2]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr2_pos, mul_comm]
    have hexp_negt0 : Real.exp (-(esuXInv (X s₀)).1) = r0⁻¹ := by
      rw [Real.exp_neg, hexp_t0]
    have hr2_deriv : HasDerivAt r2 (2 * ∑ j : Fin 4, X s₀ j * v j) s₀ := by
      have hterm : ∀ j : Fin 4,
          HasDerivAt (fun s => (X s j) ^ 2) (2 * (X s₀ j * v j)) s₀ := by
        intro j
        have hp := (hXd j).pow 2
        convert hp using 1
        ring
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun j _ => hterm j
      convert hsum using 1
      rw [Finset.mul_sum]
    have hdot_eq : (∑ j : Fin 4, (esuXInv (X s₀)).2 j * v j) =
        (∑ j : Fin 4, X s₀ j * v j) / r0 := by
      dsimp only [esuXInv]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    constructor
    · have hlog : HasDerivAt (fun s => Real.log (r2 s))
          ((2 * ∑ j : Fin 4, X s₀ j * v j) / r2 s₀) s₀ :=
        hr2_deriv.log hr2_ne
      have hhalf := hlog.const_mul (1 / 2 : ℝ)
      convert hhalf using 1
      dsimp only [esuDXInv]
      rw [hexp_negt0, hdot_eq, ← hr0_sq]
      field_simp [hr0_ne]
    · intro i
      have hsqrt : HasDerivAt (fun s => Real.sqrt (r2 s))
          ((2 * ∑ j : Fin 4, X s₀ j * v j) / (2 * r0)) s₀ :=
        hr2_deriv.sqrt hr2_ne
      have hdiv := (hXd i).div hsqrt hr0_ne
      convert hdiv using 1
      dsimp only [esuDXInv]
      rw [hexp_negt0, hdot_eq]
      change r0⁻¹ * (v i - (∑ j : Fin 4, X s₀ j * v j) / r0 * (X s₀ i / r0)) =
        (v i * r0 - X s₀ i * ((2 * ∑ j : Fin 4, X s₀ j * v j) / (2 * r0))) / r0 ^ 2
      field_simp [hr0_ne]
  have h3 : ∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      (∀ (dt : ℝ) (dn : Fin 4 → ℝ), (∑ i : Fin 4, n i * dn i = 0) →
        esuDXInv t n (esuDX t n dt dn) = (dt, dn) ∧
        ∑ i : Fin 4, (esuDX t n dt dn i) ^ 2 =
          Real.exp (2 * t) * (dt ^ 2 + ∑ i : Fin 4, (dn i) ^ 2)) ∧
      (∀ (v : Fin 4 → ℝ),
        (∑ i : Fin 4, n i * (esuDXInv t n v).2 i = 0) ∧
        esuDX t n (esuDXInv t n v).1 (esuDXInv t n v).2 = v) := by
    intro t n hn
    have hexp_inv : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_inv' : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    constructor
    · intro dt dn hdn
      have hdot : ∑ i : Fin 4, n i * esuDX t n dt dn i = Real.exp t * dt := by
        calc ∑ i : Fin 4, n i * (Real.exp t * (dt * n i + dn i))
            = Real.exp t * (dt * (∑ i : Fin 4, (n i) ^ 2) + ∑ i : Fin 4, n i * dn i) := by
              simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = Real.exp t * dt := by rw [hn, hdn]; ring
      constructor
      · apply Prod.ext
        · dsimp only [esuDXInv]
          rw [hdot, ← mul_assoc, hexp_inv, one_mul]
        · funext i
          dsimp only [esuDXInv]
          rw [hdot]
          dsimp only [esuDX]
          calc Real.exp (-t) * (Real.exp t * (dt * n i + dn i) - Real.exp t * dt * n i)
              = (Real.exp (-t) * Real.exp t) * dn i := by ring
            _ = dn i := by rw [hexp_inv, one_mul]
      · have hexp2 : (Real.exp t) ^ 2 = Real.exp (2 * t) := by
          rw [sq, ← Real.exp_add, two_mul]
        calc ∑ i : Fin 4, (esuDX t n dt dn i) ^ 2
            = (Real.exp t) ^ 2 *
                (dt ^ 2 * (∑ i : Fin 4, (n i) ^ 2) +
                 2 * dt * (∑ i : Fin 4, n i * dn i) +
                 ∑ i : Fin 4, (dn i) ^ 2) := by
              simp only [esuDX, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = Real.exp (2 * t) * (dt ^ 2 + ∑ i : Fin 4, (dn i) ^ 2) := by
              rw [hexp2, hn, hdn]; ring
    · intro v
      constructor
      · dsimp only [esuDXInv]
        calc ∑ i : Fin 4, n i * (Real.exp (-t) * (v i - (∑ j : Fin 4, n j * v j) * n i))
            = Real.exp (-t) * ((∑ i : Fin 4, n i * v i) -
                (∑ j : Fin 4, n j * v j) * (∑ i : Fin 4, (n i) ^ 2)) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [hn]; ring
      · funext i
        dsimp only [esuDX, esuDXInv]
        calc Real.exp t * (Real.exp (-t) * (∑ j : Fin 4, n j * v j) * n i +
              Real.exp (-t) * (v i - (∑ j : Fin 4, n j * v j) * n i))
            = (Real.exp t * Real.exp (-t)) * v i := by ring
          _ = v i := by rw [hexp_inv', one_mul]
  have h4 : ∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      ∀ (E_X : Fin 4 → ℝ) (E_φ : ℝ)
        (dφ divG : ℝ → (Fin 4 → ℝ) → ℝ),
        (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) →
          (∑ a : Fin 4, E_X a * esuDX t n dt dn a) + E_φ * dφ dt dn = divG dt dn) →
        (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) → divG dt dn = 0) →
        E_φ = 0 →
        E_X = 0 := by
    intro t n hn E_X E_φ dφ divG hWard hEin hPhi
    funext a
    let e_a : Fin 4 → ℝ := fun i => if i = a then 1 else 0
    obtain ⟨htan, hinv⟩ := (h3 t n hn).2 e_a
    have hW := hWard (esuDXInv t n e_a).1 (esuDXInv t n e_a).2 htan
    rw [hinv, hEin _ _ htan, hPhi, zero_mul, add_zero] at hW
    have hsum : (∑ i : Fin 4, E_X i * e_a i) = E_X a := by
      rw [Finset.sum_eq_single a]
      · simp [e_a]
      · intro i _ hne; simp [e_a, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum]
    exact hW
  exact ⟨h1, h2, hDerivF, hDerivInv, h3, h4⟩

/-- Finite free-field mode sum on `S³` with exact integer eigenfrequencies `ω_n = n + 1`. -/
def esuFreeModeSum (N : ℕ) (a b : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ n : Fin N, (a n * Real.cos (((n : ℕ) + 1 : ℝ) * t) +
                b n * Real.sin (((n : ℕ) + 1 : ℝ) * t))

/-- Theorem 7 (Part (iii) — exact ESU `2π`-recurrence, temporal `π`-shift parity, and zero
integrated flux over a free period):
1. For ANY finite mode expansion `Φ(t) = ∑_{n < N} (a_n cos((n+1)t) + b_n sin((n+1)t))`
   with `S³` frequencies `ω_n = n + 1`:
   - Exact `2π`-periodicity: `Φ(t + 2π) = Φ(t)` for all `t ∈ ℝ`;
   - Exact temporal `π`-shift parity on each mode `n`:
     `cos((n+1)(t+π)) = (-1)^{n+1} cos((n+1)t)` and
     `sin((n+1)(t+π)) = (-1)^{n+1} sin((n+1)t)`;
   - Exact zero integrated flux over EVERY free period `[t₀, t₀ + 2π]`:
     `∫ t in t₀..(t₀ + 2π), Φ(t) = 0`;
2. For ANY `C¹` `2π`-periodic function `E : ℝ → ℝ` with derivative `Φ_flux` (periodic
   post-shutdown covariance energy on `ℝ × S³`), the integrated flux over any free period
   vanishes identically: `∫ t in t₀..(t₀ + 2π), Φ_flux(t) = 0`. -/
theorem realization3_esu_recurrence_antipodal_and_zero_flux :
    (∀ (N : ℕ) (a b : Fin N → ℝ) (t : ℝ),
      esuFreeModeSum N a b (t + 2 * Real.pi) = esuFreeModeSum N a b t) ∧
    (∀ (n : ℕ) (t : ℝ),
      Real.cos (((n : ℝ) + 1) * (t + Real.pi)) = (-1 : ℝ) ^ (n + 1) * Real.cos (((n : ℝ) + 1) * t) ∧
      Real.sin (((n : ℝ) + 1) * (t + Real.pi)) = (-1 : ℝ) ^ (n + 1) * Real.sin (((n : ℝ) + 1) * t)) ∧
    (∀ (N : ℕ) (a b : Fin N → ℝ) (t₀ : ℝ),
      ∫ t in t₀..(t₀ + 2 * Real.pi), esuFreeModeSum N a b t = 0) ∧
    (∀ (E Φ_flux : ℝ → ℝ) (t₀ : ℝ),
      E (t₀ + 2 * Real.pi) = E t₀ →
      (∀ t ∈ Set.uIcc t₀ (t₀ + 2 * Real.pi), HasDerivAt E (Φ_flux t) t) →
      ContinuousOn Φ_flux (Set.uIcc t₀ (t₀ + 2 * Real.pi)) →
      ∫ t in t₀..(t₀ + 2 * Real.pi), Φ_flux t = 0) := by
  have hper_mode : ∀ (k : ℕ) (t : ℝ),
      Real.cos ((k : ℝ) * (t + 2 * Real.pi)) = Real.cos ((k : ℝ) * t) ∧
      Real.sin ((k : ℝ) * (t + 2 * Real.pi)) = Real.sin ((k : ℝ) * t) := by
    intro k t
    have heq : (k : ℝ) * (t + 2 * Real.pi) = (k : ℝ) * t + (k : ℕ) * (2 * Real.pi) := by ring
    rw [heq]
    exact ⟨Real.cos_add_nat_mul_two_pi _ k, Real.sin_add_nat_mul_two_pi _ k⟩
  have h1 : ∀ (N : ℕ) (a b : Fin N → ℝ) (t : ℝ),
      esuFreeModeSum N a b (t + 2 * Real.pi) = esuFreeModeSum N a b t := by
    intro N a b t
    unfold esuFreeModeSum
    refine Finset.sum_congr rfl fun n _ => ?_
    have hc := (hper_mode ((n : ℕ) + 1) t).1
    have hs := (hper_mode ((n : ℕ) + 1) t).2
    push_cast at hc hs
    rw [hc, hs]
  have h2 : ∀ (n : ℕ) (t : ℝ),
      Real.cos (((n : ℝ) + 1) * (t + Real.pi)) = (-1 : ℝ) ^ (n + 1) * Real.cos (((n : ℝ) + 1) * t) ∧
      Real.sin (((n : ℝ) + 1) * (t + Real.pi)) = (-1 : ℝ) ^ (n + 1) * Real.sin (((n : ℝ) + 1) * t) := by
    intro n t
    have heq : ((n : ℝ) + 1) * (t + Real.pi) = ((n : ℝ) + 1) * t + ((n + 1 : ℕ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [heq]
    constructor
    · exact Real.cos_add_nat_mul_pi _ (n + 1)
    · exact Real.sin_add_nat_mul_pi _ (n + 1)
  have hFTC : ∀ (E Φ_flux : ℝ → ℝ) (t₀ : ℝ),
      E (t₀ + 2 * Real.pi) = E t₀ →
      (∀ t ∈ Set.uIcc t₀ (t₀ + 2 * Real.pi), HasDerivAt E (Φ_flux t) t) →
      ContinuousOn Φ_flux (Set.uIcc t₀ (t₀ + 2 * Real.pi)) →
      ∫ t in t₀..(t₀ + 2 * Real.pi), Φ_flux t = 0 := by
    intro E Φ_flux t₀ hper hderiv hcont
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable), hper, sub_self]
  have h3 : ∀ (N : ℕ) (a b : Fin N → ℝ) (t₀ : ℝ),
      ∫ t in t₀..(t₀ + 2 * Real.pi), esuFreeModeSum N a b t = 0 := by
    intro N a b t₀
    let E (t : ℝ) : ℝ :=
      ∑ n : Fin N,
        (a n / ((n : ℕ) + 1 : ℝ) * Real.sin (((n : ℕ) + 1 : ℝ) * t) -
         b n / ((n : ℕ) + 1 : ℝ) * Real.cos (((n : ℕ) + 1 : ℝ) * t))
    apply hFTC E (esuFreeModeSum N a b) t₀
    · dsimp only [E]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hc := (hper_mode ((n : ℕ) + 1) t₀).1
      have hs := (hper_mode ((n : ℕ) + 1) t₀).2
      push_cast at hc hs
      rw [hc, hs]
    · intro t _
      unfold esuFreeModeSum
      have hterm : ∀ n : Fin N,
          HasDerivAt (fun s => a n / ((n : ℕ) + 1 : ℝ) * Real.sin (((n : ℕ) + 1 : ℝ) * s) -
            b n / ((n : ℕ) + 1 : ℝ) * Real.cos (((n : ℕ) + 1 : ℝ) * s))
            (a n * Real.cos (((n : ℕ) + 1 : ℝ) * t) +
              b n * Real.sin (((n : ℕ) + 1 : ℝ) * t)) t := by
        intro n
        set ω : ℝ := (n : ℕ) + 1
        have hω : ω ≠ 0 := by positivity
        have hlin : HasDerivAt (fun s => ω * s) ω t := by
          simpa using (hasDerivAt_id t).const_mul ω
        have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
          (Real.hasDerivAt_sin (ω * t)).comp t hlin
        have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
          (Real.hasDerivAt_cos (ω * t)).comp t hlin
        have hsub := (hsin.const_mul (a n / ω)).sub (hcos.const_mul (b n / ω))
        convert hsub using 1
        field_simp [hω]
        ring
      exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun n _ => hterm n
    · apply Continuous.continuousOn
      unfold esuFreeModeSum
      exact continuous_finset_sum _ fun n _ =>
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  exact ⟨h1, h2, h3, hFTC⟩

/-- Canonical symplectic form `J_4` on two canonical modes `(q₁, p₁, q₂, p₂)`. -/
def esuJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, -1, 0]

/-- First and third chronological symplectic shear `S₁ = S₃`:
`(q₁, p₁, q₂, p₂) ↦ (q₁, p₁ + q₂, q₂, p₂ + q₁)`. -/
def esuShear1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 1, 0;
     0, 0, 1, 0;
     1, 0, 0, 1]

/-- Second chronological symplectic shear `S₂`:
`(q₁, p₁, q₂, p₂) ↦ (q₁ - p₂, p₁, q₂ - p₁, p₂)`. -/
def esuShear2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, -1;
     0, 1, 0, 0;
     0, -1, 1, 0;
     0, 0, 0, 1]

/-- Exact canonical station-swap matrix `(q₁, p₁, q₂, p₂) ↦ (-p₂, q₂, -p₁, q₁)`. -/
def esuStationSwap : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     1, 0, 0, 0]

/-- Theorem 8 (Part (iii) — three chronological symplectic shears on one canonical plane):
1. Each shear `S₁, S₂` preserves the canonical symplectic form `J₄` (`Sᵀ J₄ S = J₄`);
2. Their chronological three-shear product `S_tot = S₁ * S₂ * S₁` preserves `J₄` and
   equals the exact canonical station swap `esuStationSwap` mapping
   `(q₁, p₁, q₂, p₂) ↦ (-p₂, q₂, -p₁, q₁)`;
3. `esuStationSwap * esuStationSwap = -1` and `esuStationSwap ^ 4 = 1`. -/
theorem realization3_three_shear_symplectic_swap :
    esuShear1ᵀ * esuJ4 * esuShear1 = esuJ4 ∧
    esuShear2ᵀ * esuJ4 * esuShear2 = esuJ4 ∧
    esuShear1 * esuShear2 * esuShear1 = esuStationSwap ∧
    esuStationSwapᵀ * esuJ4 * esuStationSwap = esuJ4 ∧
    esuStationSwap * esuStationSwap = -1 ∧
    esuStationSwap ^ 4 = 1 ∧
    (∀ q1 p1 q2 p2 : ℝ,
      esuStationSwap *ᵥ ![q1, p1, q2, p2] = ![-p2, q2, -p1, q1]) := by
  have hsq : esuStationSwap * esuStationSwap = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [esuStationSwap, Matrix.mul_apply, Fin.sum_univ_four]
  have hpow4 : esuStationSwap ^ 4 = 1 := by
    have h4 : esuStationSwap ^ 4 =
        (esuStationSwap * esuStationSwap) * (esuStationSwap * esuStationSwap) := by
      simp [pow_succ, Matrix.mul_assoc]
    rw [h4, hsq, neg_mul_neg, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_, hsq, hpow4, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [esuShear1, esuJ4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [esuShear2, esuJ4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [esuShear1, esuShear2, esuStationSwap, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [esuStationSwap, esuJ4, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  · intro q1 p1 q2 p2
    ext i; fin_cases i <;>
      simp [esuStationSwap, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ### Master Return Theorem (`prop:realizations` (i)–(iii), `K26`–`K30`) -/

/-- Theorem 9 (Master return for Proposition `prop:realizations` (i)–(iii) and `K26`–`K30`):
bundles all three separate physical-realization cores into one audited theorem matching
its exported type 1-to-1:
- **(i)** 16-outcome private-bank Pauli-parity Kraus completeness, `Π_{0,0} = bellDensity Qubit`,
  and Stinespring/bank isometry `Vᴴ V = 1`; chronological evolving-complement factorization
  and unitary complement `partialTraceRight` preservation; finite trace-distance purity
  stability, exact `K26` Bell-YES floor `> 1199/1620 - 4/250 > 7/10`, and density-level
  `FilteredPortSource` early (`> 2/3`) vs. late `D`-cut (`< 15/32`) purity margins
  (`K27`, `K29`, `K30`);
- **(ii)** concrete 4-mode Jordan–Wigner CAR relations `{c_i, c_j} = 0`, `{c_i, c_jᴴ} = δ_{ij}`,
  unital even-parity qubit `jwEvenQubitHom` (`1 ↦ 1`, `X_L Y_L = i Z_L`, commuting with
  `c_a c_b`, `c_aᴴ c_b`, `c_aᴴ c_bᴴ` for `a, b ∈ {2, 3}`), and the C*-algebraic
  commuting-decoder monogamy lift yielding `63999/64000 ≤ heldMemoryOverlap` and
  `decoderOverlap ≤ 32001/64000` (`K28`);
- **(iii)** exact radial-exponential diffeomorphism `esuX`/`esuXInv` (both directions),
  calculus `HasDerivAt` Jacobian `esuDX` (with inverse `esuDXInv` in Theorem 6), and Einstein + Ward + `E_φ = 0` ⇒
  `E_X = 0`; exact `ω_n = n + 1` `2π`-periodicity, temporal `π`-shift parity `(-1)^{n+1}`,
  and zero integrated flux over `[t₀, t₀ + 2π]` (both finite mode sums and `C¹` periodic
  covariance FTC); and exact three-shear chronological symplectic station swap
  `S₁ S₂ S₁ = esuStationSwap` preserving `J₄` with `esuStationSwap ^ 4 = 1`. -/
theorem three_physical_realizations_master_return
    -- Part (i) inputs
    {Log Comp : Type*} [Fintype Log] [DecidableEq Log] [Fintype Comp] [DecidableEq Comp]
    (steps : List (Matrix Log Log ℂ × Matrix Comp Comp ℂ))
    (ρ_AB : Density (Qubit × Qubit))
    (E_yes : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (hE_le : ((Evaporation.bellDensity Qubit).matrix - E_yes).PosSemidef)
    (e_lead : ℝ) (he_lead : e_lead < 3 / 250)
    (hp_yes : 1199 / 1620 - e_lead ≤ (E_yes * ρ_AB.matrix).trace.re)
    (ρ_bBlock : Density (Qubit × Qubit))
    (ρ_bData ρ_bFlag : Density Qubit)
    (ρ_late : Density ((Qubit × Qubit) × Qubit))
    (hB_dist : traceNorm (ρ_bBlock.matrix - bBlock.matrix) ≤ 1 / 256)
    (hData_dist : traceNorm (ρ_bData.matrix - bData.matrix) ≤ 1 / 256)
    (hFlag_dist : traceNorm (ρ_bFlag.matrix - bFlag.matrix) ≤ 1 / 256)
    (hLate_dist : traceNorm (ρ_late.matrix - lateB.matrix) ≤ 1 / 256)
    -- Part (ii) inputs
    {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι_M ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (hMR : ∀ X Y, Commute (ι_M X) (ι_R Y))
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜)
    (h𝒟1 : 𝒟 1 = 1)
    (h𝒟star : ∀ X, 𝒟 (star X) = star (𝒟 X))
    (h𝒟M : ∀ X Y, Commute (ι_M X) (𝒟 Y))
    (h𝒟R : ∀ X Y, Commute (ι_R X) (𝒟 Y))
    (h𝒟_cp4 : ∀ (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ),
      Y.PosSemidef →
      ∀ (v : Qubit × Qubit → 𝒜),
        0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          star (v p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * v q)
    (e_prep e_trans e_track e_fail : ℝ)
    (he_budget : e_prep + e_trans + e_track + e_fail ≤ 1 / 64000)
    (hHeld : 1 - (e_prep + e_trans + e_track + e_fail) ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R) :
    -- Part (i) return
    ((pauliParityProj (0, 0) = (Evaporation.bellDensity Qubit).matrix ∧
        ∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
          (privateBankParityKraus idx)ᴴ * privateBankParityKraus idx = 1 ∧
        privateBankStinespringᴴ * privateBankStinespring = 1) ∧
      (chronProd (steps.map fun p => p.1 ⊗ₖ p.2) =
          chronProd (steps.map Prod.fst) ⊗ₖ chronProd (steps.map Prod.snd) ∧
        ((∀ p ∈ steps, p.2ᴴ * p.2 = 1 ∧ p.2 * p.2ᴴ = 1) →
          ∀ (ρ_L : Matrix Log Log ℂ) (ρ_C : Matrix Comp Comp ℂ), ρ_C.trace = 1 →
            partialTraceRight (chronProd (steps.map fun p => p.1 ⊗ₖ p.2) * (ρ_L ⊗ₖ ρ_C) *
              (chronProd (steps.map fun p => p.1 ⊗ₖ p.2))ᴴ) =
              chronProd (steps.map Prod.fst) * ρ_L * (chronProd (steps.map Prod.fst))ᴴ)) ∧
      (∀ {I : Type} [Fintype I] [DecidableEq I] (ρ σ : Density I),
        |purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)) ∧
      (1199 / 1620 - 4 / 250 < (E_yes * ρ_AB.matrix).trace.re ∧
        7 / 10 < bellOverlap ρ_AB) ∧
      ((2 : ℝ) / 3 < purity ρ_bBlock ∧ (2 : ℝ) / 3 < purity ρ_bData ∧
        (2 : ℝ) / 3 < purity ρ_bFlag ∧ purity ρ_late < 15 / 32)) ∧
    -- Part (ii) return
    (((∀ i j : Fin 4, jwAnnih i * jwAnnih j + jwAnnih j * jwAnnih i = 0) ∧
        (∀ i j : Fin 4, jwAnnih i * (jwAnnih j)ᴴ + (jwAnnih j)ᴴ * jwAnnih i =
          if i = j then 1 else 0) ∧
        jwEvenQubitHom 1 = 1 ∧ jwXL * jwYL = Complex.I • jwZL ∧
        ∀ M a b, (a = 2 ∨ a = 3) → (b = 2 ∨ b = 3) →
          Commute (jwEvenQubitHom M) (jwAnnih a * jwAnnih b) ∧
          Commute (jwEvenQubitHom M) ((jwAnnih a)ᴴ * jwAnnih b) ∧
          Commute (jwEvenQubitHom M) ((jwAnnih a)ᴴ * (jwAnnih b)ᴴ)) ∧
      63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R ∧
      cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000) ∧
    -- Part (iii) return
    (((∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
          esuXInv (esuX t n) = (t, n)) ∧
        (∀ (X : Fin 4 → ℝ), X ≠ 0 → esuX (esuXInv X).1 (esuXInv X).2 = X) ∧
        (∀ (t : ℝ → ℝ) (n : ℝ → Fin 4 → ℝ) (s₀ dt : ℝ) (dn : Fin 4 → ℝ),
          HasDerivAt t dt s₀ →
          (∀ i, HasDerivAt (fun s => n s i) (dn i) s₀) →
          ∀ i, HasDerivAt (fun s => esuX (t s) (n s) i) (esuDX (t s₀) (n s₀) dt dn i) s₀) ∧
        (∀ (t : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
          ∀ (E_X : Fin 4 → ℝ) (E_φ : ℝ) (dφ divG : ℝ → (Fin 4 → ℝ) → ℝ),
            (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) →
              (∑ a : Fin 4, E_X a * esuDX t n dt dn a) + E_φ * dφ dt dn = divG dt dn) →
            (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) → divG dt dn = 0) →
            E_φ = 0 → E_X = 0)) ∧
      ((∀ (N : ℕ) (a b : Fin N → ℝ) (t : ℝ),
          esuFreeModeSum N a b (t + 2 * Real.pi) = esuFreeModeSum N a b t) ∧
        (∀ (n : ℕ) (t : ℝ),
          Real.cos (((n : ℝ) + 1) * (t + Real.pi)) =
            (-1 : ℝ) ^ (n + 1) * Real.cos (((n : ℝ) + 1) * t) ∧
          Real.sin (((n : ℝ) + 1) * (t + Real.pi)) =
            (-1 : ℝ) ^ (n + 1) * Real.sin (((n : ℝ) + 1) * t)) ∧
        (∀ (N : ℕ) (a b : Fin N → ℝ) (t₀ : ℝ),
          ∫ t in t₀..(t₀ + 2 * Real.pi), esuFreeModeSum N a b t = 0) ∧
        (∀ (E Φ_flux : ℝ → ℝ) (t₀ : ℝ),
          E (t₀ + 2 * Real.pi) = E t₀ →
          (∀ t ∈ Set.uIcc t₀ (t₀ + 2 * Real.pi), HasDerivAt E (Φ_flux t) t) →
          ContinuousOn Φ_flux (Set.uIcc t₀ (t₀ + 2 * Real.pi)) →
          ∫ t in t₀..(t₀ + 2 * Real.pi), Φ_flux t = 0)) ∧
      (esuShear1 * esuShear2 * esuShear1 = esuStationSwap ∧
        esuStationSwapᵀ * esuJ4 * esuStationSwap = esuJ4 ∧
        esuStationSwap ^ 4 = 1)) := by
  have h1a := realization1_pauli_parity_kraus_complete
  have h1b := realization1_chronological_word_induction steps
  have h1c := realization1_bell_yes_and_purity_return ρ_AB E_yes hE_le e_lead he_lead hp_yes
    ρ_bBlock ρ_bData ρ_bFlag ρ_late hB_dist hData_dist hFlag_dist hLate_dist
  have h2a := realization2_jw_even_parity_qubit
  have h2b := realization2_jt_held_memory_monogamy_ceiling ω hω ι_M ι_R hMR 𝒟 h𝒟1 h𝒟star
    h𝒟M h𝒟R h𝒟_cp4 e_prep e_trans e_track e_fail he_budget hHeld
  have h3a := realization3_esu_diffeomorphism_and_ward_euler
  have h3b := realization3_esu_recurrence_antipodal_and_zero_flux
  have h3c := realization3_three_shear_symplectic_swap
  refine ⟨⟨⟨h1a.2.2.2.1, h1a.2.2.2.2.2.2.1, h1a.2.2.2.2.2.2.2.1⟩,
      ⟨h1b.1, fun hU => (h1b.2.2 hU).2.2⟩,
      h1c.1,
      ⟨h1c.2.2.2.1, h1c.2.2.2.2.2.1⟩,
      ⟨h1c.2.2.2.2.2.2.2.2.1.1, h1c.2.2.2.2.2.2.2.2.1.2.1,
       h1c.2.2.2.2.2.2.2.2.1.2.2, h1c.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨⟨h2a.1, h2a.2.1, h2a.2.2.2.2.2.1.1, h2a.2.2.2.2.1.1, h2a.2.2.2.2.2.2.2⟩,
      h2b.2.2.1, h2b.2.2.2.2⟩,
    ⟨⟨fun t n hn => (h3a.1 t n hn).2, fun X hX => (h3a.2.1 X hX).2, h3a.2.2.1, h3a.2.2.2.2.2⟩,
      h3b,
      ⟨h3c.2.2.1, h3c.2.2.2.1, h3c.2.2.2.2.2.1⟩⟩⟩

/-- The purity price used on both actually executed bare prefix marginals. -/
theorem prefix_purity_trace_distance {I : Type*} [Fintype I] [DecidableEq I]
    (ρ σ : Density I) : |purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix) :=
  density_purity_stability ρ σ

#print axioms realization1_pauli_parity_kraus_complete
#print axioms realization1_chronological_word_induction
#print axioms realization1_bell_yes_and_purity_return
#print axioms realization2_jw_even_parity_qubit
#print axioms realization2_jt_held_memory_monogamy_ceiling
#print axioms realization3_esu_diffeomorphism_and_ward_euler
#print axioms realization3_esu_recurrence_antipodal_and_zero_flux
#print axioms realization3_three_shear_symplectic_swap
#print axioms three_physical_realizations_master_return

end SixBirdsBH.Closure.Smoothness.ThreeRealizations
