import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import SixBirdsBH.Access.ThermalHeatAlignedBranch

/-!
# Logical Information in Emission: Energy Ledgers, Autonomous Positive Full-Fock Cascade,
Orthogonal-Stage Purity & Flagged Half-Diamond Bounds, and Pauli–Fierz Finite-Code Transfer
(`prop:emission` (i)–(iv))

This module mechanizes the finite-dimensional, algebraic-Fock, ODE-cascade, and operator-analytic
core of `prop:emission` (i)–(iv) (`paper/manuscript/appendices/app_o.tex:737-781`,
`paper/manuscript/appendices/app_d.tex:474-526`; part (v) is already mechanized in
`SixBirdsBH.Replica.Gravitational.SharpEnergyContinuum`):

1. **Part (i) — Driven native-source & microcanonical shell/Fock energy ledgers**
   (`driven_native_swap_energy_ledger`, `microcanonical_shell_fock_energy_conservation`):
   - On `n` equal-frequency (`ω_0 > 0`) hole and fresh-radiation qubit modes with arbitrary finite
     external reference `R` (carrying both `Ref_D` and `E_F`), the exact mode-swap unitary `swapMode k`
     strictly commutes with total free energy `H_hole + H_rad`, gives `Δ⟨H_rad⟩ = -Δ⟨H_hole⟩` on
     every entangled state, telescopes with explicit preparation drive work `W_prep` (zero work
     during emission swaps), and leaves the `R`-marginal invariant.
   - On strictly increasing microcanonical shells `0 ≤ M_0 < ... < M_n` with gaps
     `ω_j = M_{n-j} - M_{n-j-1} > 0`, the shell-plus-one-photon-polarization energy `M_{n-j} + ∑_{i<j} ω_i`
     equals `M_n` identically at every step (`ΔM = -E_rad`), and the logical-bit-to-polarization
     isometry strictly commutes with total energy and preserves arbitrary external references `R`.

2. **Part (ii) — Autonomous positive full-Fock Hamiltonian & hierarchical cascade**
   (`autonomous_full_fock_hamiltonian_nonneg`, `autonomous_full_fock_threshold_sharp`,
   `autonomous_chain_decoupling_and_zero_drive_work`, `autonomous_hierarchical_cascade_marks`):
   - On the **entire** multi-mode algebraic bosonic Fock space (arbitrary finite occupation numbers
     `n : Fin N → Fin M_lead → ℕ`, no occupation cutoff, arbitrary polarization/reference `PolRef`),
     Cauchy–Schwarz completion of squares proves `0 ≤ ⟨ψ, H_full ψ⟩.re` (`Im = 0`) for EVERY vector
     whenever `∑_m ‖g k m‖^2 / ω k m ≤ E_body k` for each edge `k : Fin N`, and proves universal
     sharpness: for ANY `N, M_lead`, nonempty `PolRef`, and edge `k` with `0 ≤ E_body (k+1)` and
     `E_body k < ∑_m ‖g k m‖^2 / (E_body (k+1) + ω k m)`, exhibits a finitely supported state with
     exact negative expectation `E_body k - ∑_m ‖g k m‖^2 / (E_body (k+1) + ω k m) < 0`.
   - On a time-independent factorized chain Hamiltonian `H = H_chain ⊗ 1_{PolRef}`, unitary
     evolution decouples scalar chain dynamics from polarization/input/reference and does zero
     emission-drive work (`d⟨H⟩/dt = 0`).
   - For any stage count `N ≥ 1` and accuracy target `ε_acc ∈ (0, 1]`, constructs explicit descending
     rates `Γ_k > 0` and increasing marks `0 < t_1 < ... < t_N`, proves non-vacuity via the explicit
     matrix-exponential solution `p(j, t) = (exp(t Q))_{j, 0}`, and proves that EVERY nonnegative
     probability-conserving solution of the `N`-stage cascade ODE satisfies
     `1 - p_j(t_j) ≤ (2/3) ε_acc^2 ≤ ε_acc^2` at every mark `t_j` (leaving a full `(1/3) ε_acc^2`
     allowance for a third error sum) and `1 - p_N(t) ≤ (1/3) ε_acc^2 ≤ ε_acc^2` for ALL `t ≥ t_N`.

3. **Part (iii) — Orthogonal-stage purity, bin-margin invariance, and quadratic flagged half-diamond**
   (`orthogonal_stage_radiation_purity_identity`, `stage_amplitude_error_to_purity_bounds`,
   `bin_margin_invariance_joint_laws`, `flagged_terminal_channel_half_diamond_bound`):
   - Proves `Tr(ρ_rad^2) = ∑_j p_j^2 Tr(ρ_j^2)` for orthogonal-stage/orthogonal-photon-number
     block-diagonal densities with pure input-independent multifrequency photon wavepackets.
   - Proves the Pythagorean floor `1 - ‖P_k Ψ‖^2 ≤ ‖Ψ - Ψ_target‖^2 ≤ ε_acc^2`, exact purity shift
     bounds `-(1 - p_k^2) ≤ Tr(ρ_rad^2) - q_k ≤ (1 - p_k)^2` with `1 - p_k^2 ≤ 2 ε_acc^2`, and
     exact preservation of all rounded readings, joint binned laws, and positive-probability
     conditional rows whenever `2 ε_acc^2` is strictly below the certified bin margin.
   - Proves the exact arbitrary-reference flagged terminal half-diamond bound
     `(1 / 2) ‖(Φ_actual - Φ_ideal)(X)‖_1 ≤ (1 - p_succ) ‖X‖_1 ≤ ε_acc^2 ‖X‖_1` for every CPTP
     failure channel `Λ_fail` and every finite external reference `R`.

4. **Part (iv) — Pauli–Fierz spectator invariance & finite-code strong-to-norm channel transfer**
   (`spectator_reservoir_dynamics_invariance`, `finite_code_strong_to_norm_partial_isometry`,
   `pauli_fierz_finite_code_reference_channel_transfer`, `logical_emission_master_return`):
   - Proves that adding an uncoupled spectator reservoir with `H_spec |Ω_spec⟩ = 0` leaves physical
     unitary evolution and all reference-inclusive reduced states identically unchanged.
   - Proves that on any finite-dimensional code space `C`, strong (pointwise) convergence of partial
     isometries / initial projections `P_λ = V_λᴴ V_λ → 1` becomes operator-norm convergence
     `‖1 - P_λ‖ → 0` (vanishing nonresonant leakage), and strong convergence of finite-code channels
     `Φ_λ → Φ_ideal` yields reference-dimension-independent diamond-norm convergence
     `‖(id_R ⊗ (Φ_λ - Φ_ideal))(X)‖_1 ≤ (∑_{a,b} ‖(Φ_λ - Φ_ideal)(E_{ab})‖_1) ‖X‖_1 → 0`.

Scope boundary: the infinite-dimensional continuum Wigner–Weisskopf / Friedrichs lead-evolution
derivation (identifying the continuum photon-lead dynamics with the hierarchical cascade up to the
third error sum `≤ (1/3) ε_acc^2`) and the published extended Pauli–Fierz weak-coupling theorem of
Dereziński and De Roeck (`derezinski2008extended`, supplying strong convergence on the
spectator-augmented reservoir) remain explicit analytic inputs outside this Lean module.
-/

noncomputable section

open Filter Matrix Finset BigOperators Topology
open SixBirdsBH.Replica.Scrambling SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsQGGR
open scoped Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

namespace SixBirdsBH.Replica.Gravitational.LogicalEmission

/-! ### Part (i): Driven Native-Source & Microcanonical Shell/Fock Energy Ledgers -/

/-- Exact Hamming weight (number of excited modes) of an `n`-qubit computational basis word. -/
def bitWordWeight {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => b i = true).card

/-- Exact mode swap exchanging hole bit `k` with fresh radiation bit `k`. -/
def swapBitPair {n : ℕ} (k : Fin n) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (Function.update p.1 k (p.2 k), Function.update p.2 k (p.1 k))

private theorem swapBitPair_involutive {n : ℕ} (k : Fin n) :
    Function.Involutive (swapBitPair k) := by
  intro ⟨b, r⟩
  ext i <;> by_cases hi : i = k <;> simp [swapBitPair, hi]

/-- Permutation equivalence swapping hole mode `k` and radiation mode `k`. -/
def swapBitPairEquiv {n : ℕ} (k : Fin n) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
  (swapBitPair_involutive k).toPerm

private theorem swapBitPair_preserves_total_weight {n : ℕ} (k : Fin n)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    bitWordWeight (swapBitPair k p).1 + bitWordWeight (swapBitPair k p).2 =
      bitWordWeight p.1 + bitWordWeight p.2 := by
  rcases p with ⟨b, r⟩
  have hsum : ∀ f : Fin n → Bool,
      bitWordWeight f = ∑ i : Fin n, if f i = true then (1 : ℕ) else 0 := by
    intro f
    unfold bitWordWeight
    rw [Finset.card_filter]
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = k
  · subst hi; simp [swapBitPair, add_comm]
  · simp [swapBitPair, hi]

/-- Unitary permutation matrix swapping hole wire `k` with radiation wire `k`. -/
def swapModeMatrix {n : ℕ} (k : Fin n) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.of fun i j => if i = swapBitPair k j then 1 else 0

private theorem swapModeMatrix_mem_unitary {n : ℕ} (k : Fin n) :
    swapModeMatrix k ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, swapModeMatrix, Matrix.of_apply, Matrix.one_apply]
  have hinj : ∀ x, (i = swapBitPair k x) ↔ (x = swapBitPair k i) := fun x => by
    constructor <;> intro h
    · rw [h, swapBitPair_involutive k]
    · rw [h, swapBitPair_involutive k]
  calc ∑ x, (if i = swapBitPair k x then (1 : ℂ) else 0) *
        star (if j = swapBitPair k x then (1 : ℂ) else 0)
      = ∑ x, if x = swapBitPair k i then star (if j = swapBitPair k x then (1 : ℂ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : i = swapBitPair k x
          · have hx' : x = swapBitPair k i := (hinj x).mp hx
            rw [if_pos hx, if_pos hx', one_mul]
          · have hx' : x ≠ swapBitPair k i := fun h => hx ((hinj x).mpr h)
            rw [if_neg hx, if_neg hx', zero_mul]
    _ = star (if j = swapBitPair k (swapBitPair k i) then (1 : ℂ) else 0) := by simp
    _ = if i = j then 1 else 0 := by
          rw [swapBitPair_involutive k]
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]

/-- Diagonal free-energy Hamiltonian on hole modes (`ω_0` per excitation). -/
def holeFreeEnergy {n : ℕ} (ω0 : ℝ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.diagonal fun p => ((ω0 * (bitWordWeight p.1 : ℝ) : ℝ) : ℂ)

/-- Diagonal free-energy Hamiltonian on radiation modes (`ω_0` per excitation). -/
def radFreeEnergy {n : ℕ} (ω0 : ℝ) :
    Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
  Matrix.diagonal fun p => ((ω0 * (bitWordWeight p.2 : ℝ) : ℝ) : ℂ)

/-- Matrix expectation `⟨ψ, A ψ⟩ = ∑ i, star (ψ i) * (A *ᵥ ψ) i`. -/
def vecExpect {I : Type*} [Fintype I] (A : Matrix I I ℂ) (ψ : I → ℂ) : ℂ :=
  dotProduct (star ψ) (A *ᵥ ψ)

private theorem vecExpect_unitary_conj {I : Type*} [Fintype I] [DecidableEq I]
    (U A : Matrix I I ℂ) (ψ : I → ℂ) :
    vecExpect A (U *ᵥ ψ) = vecExpect (Uᴴ * A * U) ψ := by
  unfold vecExpect
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- Theorem 1 (`prop:emission` (i), driven native-source energy ledger with arbitrary references):
for any `n` equal-frequency (`ω0 > 0`) hole and radiation modes and ANY finite external reference `R`
(carrying both diary reference `Ref_D` and formation purifier `E_F`):
1. The lifted mode-swap unitary `U_k = 1_R ⊗ₖ swapModeMatrix k` is unitary and strictly commutes
   with the lifted total free energy `H_free = 1_R ⊗ₖ (H_hole + H_rad)`:
   `U_kᴴ * H_free * U_k = H_free`.
2. On EVERY state vector `ψ : R × ((Fin n → Bool) × (Fin n → Bool)) → ℂ`, radiation energy gained
   equals hole energy lost (`Δ⟨H_rad⟩ = -Δ⟨H_hole⟩`) with zero swap drive work.
3. For ANY preparation unitary `U_prep` on the system (lifted as `1_R ⊗ₖ U_prep`) followed by ANY
   finite sequence of mode swaps `ks : List (Fin n)`, total free energy after all swaps equals
   initial free energy plus preparation drive work `W_prep` (zero drive work during emission swaps),
   and the reduced reference density matrix on `R` is identically preserved. -/
theorem driven_native_swap_energy_ledger {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (ω0 : ℝ) :
    let H_hole : Matrix (R × ((Fin n → Bool) × (Fin n → Bool)))
        (R × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
      (1 : Matrix R R ℂ) ⊗ₖ holeFreeEnergy ω0
    let H_rad : Matrix (R × ((Fin n → Bool) × (Fin n → Bool)))
        (R × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
      (1 : Matrix R R ℂ) ⊗ₖ radFreeEnergy ω0
    let H_free := H_hole + H_rad
    let liftSwap (k : Fin n) : Matrix (R × ((Fin n → Bool) × (Fin n → Bool)))
        (R × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
      (1 : Matrix R R ℂ) ⊗ₖ swapModeMatrix k
    (∀ k : Fin n,
      (liftSwap k)ᴴ * (liftSwap k) = 1 ∧
      (liftSwap k) * (liftSwap k)ᴴ = 1 ∧
      (liftSwap k)ᴴ * H_free * (liftSwap k) = H_free) ∧
    (∀ (k : Fin n) (ψ : R × ((Fin n → Bool) × (Fin n → Bool)) → ℂ),
      vecExpect H_rad (liftSwap k *ᵥ ψ) - vecExpect H_rad ψ =
        -(vecExpect H_hole (liftSwap k *ᵥ ψ) - vecExpect H_hole ψ)) ∧
    (∀ (U_prep : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
       (_hU : U_prep ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ)
       (ks : List (Fin n)) (ψ0 : R × ((Fin n → Bool) × (Fin n → Bool)) → ℂ),
      let U_seq := (ks.map liftSwap).prod
      let ψ_prep := ((1 : Matrix R R ℂ) ⊗ₖ U_prep) *ᵥ ψ0
      let ψ_final := U_seq *ᵥ ψ_prep
      let W_prep := vecExpect H_free ψ_prep - vecExpect H_free ψ0
      vecExpect H_free ψ_final = vecExpect H_free ψ0 + W_prep ∧
      (∀ r s : R,
        (∑ p, ψ_final (r, p) * star (ψ_final (s, p))) =
          ∑ p, ψ0 (r, p) * star (ψ0 (s, p)))) := by
  intro H_hole H_rad H_free liftSwap
  have hswap_comm : ∀ k : Fin n,
      (swapModeMatrix k)ᴴ * (holeFreeEnergy ω0 + radFreeEnergy ω0) * (swapModeMatrix k) =
        holeFreeEnergy ω0 + radFreeEnergy ω0 := by
    intro k
    have hdiag : holeFreeEnergy ω0 + radFreeEnergy ω0 =
        Matrix.diagonal fun p : (Fin n → Bool) × (Fin n → Bool) =>
          ((ω0 * ((bitWordWeight p.1 + bitWordWeight p.2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [holeFreeEnergy, radFreeEnergy, Matrix.add_apply, Matrix.diagonal_apply_eq,
          Nat.cast_add, mul_add, Complex.ofReal_add]
      · simp [holeFreeEnergy, radFreeEnergy, hpq]
    rw [hdiag]
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      swapModeMatrix, Matrix.of_apply]
    have hinner : ∀ x,
        (∑ y, (if y = swapBitPair k p then (1 : ℂ) else 0) *
          (if y = x then ((ω0 * ((bitWordWeight y.1 + bitWordWeight y.2 : ℕ) : ℝ) : ℝ) : ℂ) else 0)) =
        if x = swapBitPair k p then
          ((ω0 * ((bitWordWeight (swapBitPair k p).1 + bitWordWeight (swapBitPair k p).2 : ℕ) : ℝ) : ℝ) : ℂ)
        else 0 := by
      intro x
      rw [Finset.sum_eq_single (swapBitPair k p)]
      · by_cases h : x = swapBitPair k p
        · subst h; simp
        · have h' : swapBitPair k p ≠ x := Ne.symm h
          simp [h, h']
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ∑ x, (∑ y, star (if y = swapBitPair k p then (1 : ℂ) else 0) *
            (if y = x then ((ω0 * ((bitWordWeight y.1 + bitWordWeight y.2 : ℕ) : ℝ) : ℝ) : ℂ) else 0)) *
            (if x = swapBitPair k q then 1 else 0)
        = ∑ x, (if x = swapBitPair k p then
            ((ω0 * ((bitWordWeight (swapBitPair k p).1 + bitWordWeight (swapBitPair k p).2 : ℕ) : ℝ) : ℝ) : ℂ)
            else 0) * (if x = swapBitPair k q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            convert hinner x using 2 with y
            split_ifs <;> simp
      _ = if swapBitPair k p = swapBitPair k q then
            ((ω0 * ((bitWordWeight (swapBitPair k p).1 + bitWordWeight (swapBitPair k p).2 : ℕ) : ℝ) : ℝ) : ℂ)
          else 0 := by
            rw [Finset.sum_eq_single (swapBitPair k p)]
            · simp
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = if p = q then
            ((ω0 * ((bitWordWeight p.1 + bitWordWeight p.2 : ℕ) : ℝ) : ℝ) : ℂ)
          else 0 := by
            rw [swapBitPair_preserves_total_weight k p]
            by_cases hpq : p = q
            · subst hpq; simp
            · have hne : swapBitPair k p ≠ swapBitPair k q :=
                fun h => hpq ((swapBitPair_involutive k).injective h)
              simp [hpq, hne]
  have hH_free_eq : H_free = (1 : Matrix R R ℂ) ⊗ₖ (holeFreeEnergy ω0 + radFreeEnergy ω0) := by
    ext ⟨r, p⟩ ⟨s, q⟩
    simp [H_free, H_hole, H_rad, Matrix.kroneckerMap_apply, mul_add]
  have hpart1 : ∀ k : Fin n,
      (liftSwap k)ᴴ * (liftSwap k) = 1 ∧
      (liftSwap k) * (liftSwap k)ᴴ = 1 ∧
      (liftSwap k)ᴴ * H_free * (liftSwap k) = H_free := by
    intro k
    have hUk : (swapModeMatrix k)ᴴ * swapModeMatrix k = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (swapModeMatrix_mem_unitary k)
    have hUk2 : swapModeMatrix k * (swapModeMatrix k)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (swapModeMatrix_mem_unitary k)
    refine ⟨?_, ?_, ?_⟩
    · dsimp [liftSwap]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hUk, Matrix.one_kronecker_one]
    · dsimp [liftSwap]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hUk2, Matrix.one_kronecker_one]
    · rw [hH_free_eq]
      dsimp [liftSwap]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hswap_comm k]
  have hpart2 : ∀ (k : Fin n) (ψ : R × ((Fin n → Bool) × (Fin n → Bool)) → ℂ),
      vecExpect H_rad (liftSwap k *ᵥ ψ) - vecExpect H_rad ψ =
        -(vecExpect H_hole (liftSwap k *ᵥ ψ) - vecExpect H_hole ψ) := by
    intro k ψ
    have htot : vecExpect H_free (liftSwap k *ᵥ ψ) = vecExpect H_free ψ := by
      rw [vecExpect_unitary_conj, (hpart1 k).2.2]
    have hsplit : ∀ φ, vecExpect H_free φ = vecExpect H_hole φ + vecExpect H_rad φ := by
      intro φ
      unfold vecExpect
      dsimp [H_free]
      rw [Matrix.add_mulVec, dotProduct_add]
    rw [hsplit, hsplit] at htot
    linear_combination htot
  have hpart3 : ∀ (U_prep : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
      (hU : U_prep ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ)
      (ks : List (Fin n)) (ψ0 : R × ((Fin n → Bool) × (Fin n → Bool)) → ℂ),
      let U_seq := (ks.map liftSwap).prod
      let ψ_prep := ((1 : Matrix R R ℂ) ⊗ₖ U_prep) *ᵥ ψ0
      let ψ_final := U_seq *ᵥ ψ_prep
      let W_prep := vecExpect H_free ψ_prep - vecExpect H_free ψ0
      vecExpect H_free ψ_final = vecExpect H_free ψ0 + W_prep ∧
      (∀ r s : R,
        (∑ p, ψ_final (r, p) * star (ψ_final (s, p))) =
          ∑ p, ψ0 (r, p) * star (ψ0 (s, p))) := by
    intro U_prep hU ks ψ0 U_seq ψ_prep ψ_final W_prep
    have hseq_comm : U_seqᴴ * H_free * U_seq = H_free := by
      dsimp [U_seq]
      induction ks with
      | nil => simp
      | cons k tl ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
        calc (tl.map liftSwap).prodᴴ * (liftSwap k)ᴴ * H_free * (liftSwap k * (tl.map liftSwap).prod)
            = (tl.map liftSwap).prodᴴ * ((liftSwap k)ᴴ * H_free * liftSwap k) * (tl.map liftSwap).prod := by
                simp only [Matrix.mul_assoc]
          _ = (tl.map liftSwap).prodᴴ * H_free * (tl.map liftSwap).prod := by rw [(hpart1 k).2.2]
          _ = H_free := ih
    have hE : vecExpect H_free ψ_final = vecExpect H_free ψ0 + W_prep := by
      dsimp [ψ_final, W_prep]
      rw [vecExpect_unitary_conj, hseq_comm]
      ring
    -- Reduced density on R preserved by any `1_R ⊗ₖ V` with `V` unitary
    have hseq_lift : ∃ V : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ,
        V ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ ∧
        U_seq * ((1 : Matrix R R ℂ) ⊗ₖ U_prep) = (1 : Matrix R R ℂ) ⊗ₖ V := by
      have hseq_all : ∀ l : List (Fin n),
          ∃ W : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ,
            W ∈ Matrix.unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ ∧
            (l.map liftSwap).prod = (1 : Matrix R R ℂ) ⊗ₖ W := by
        intro l
        induction l with
        | nil =>
          refine ⟨1, Submonoid.one_mem _, ?_⟩
          simp
        | cons k tl ih =>
          rcases ih with ⟨W, hW, hWeq⟩
          refine ⟨swapModeMatrix k * W, Submonoid.mul_mem _ (swapModeMatrix_mem_unitary k) hW, ?_⟩
          simp only [List.map_cons, List.prod_cons, hWeq, liftSwap, ← Matrix.mul_kronecker_mul,
            Matrix.one_mul]
      rcases hseq_all ks with ⟨W, hW, hWeq⟩
      refine ⟨W * U_prep, Submonoid.mul_mem _ hW hU, ?_⟩
      change (ks.map liftSwap).prod * ((1 : Matrix R R ℂ) ⊗ₖ U_prep) = _
      rw [hWeq, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have href : ∀ r s : R,
        (∑ p, ψ_final (r, p) * star (ψ_final (s, p))) =
          ∑ p, ψ0 (r, p) * star (ψ0 (s, p)) := by
      intro r s
      rcases hseq_lift with ⟨V, hV, hVeq⟩
      have hψf : ψ_final = ((1 : Matrix R R ℂ) ⊗ₖ V) *ᵥ ψ0 := by
        dsimp [ψ_final, ψ_prep]
        rw [Matrix.mulVec_mulVec, hVeq]
      rw [hψf]
      have hcoord : ∀ (u : R) (p : (Fin n → Bool) × (Fin n → Bool)),
          (((1 : Matrix R R ℂ) ⊗ₖ V) *ᵥ ψ0) (u, p) = ∑ q, V p q * ψ0 (u, q) := by
        intro u p
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        calc ∑ r' : R, ∑ q, (if u = r' then (1 : ℂ) else 0) * V p q * ψ0 (r', q)
            = ∑ r' : R, if r' = u then ∑ q, V p q * ψ0 (u, q) else 0 := by
                refine Finset.sum_congr rfl fun r' _ => ?_
                by_cases hru : r' = u
                · subst hru; simp
                · have hur : u ≠ r' := Ne.symm hru
                  simp [hru, hur]
          _ = ∑ q, V p q * ψ0 (u, q) := by simp
      have hVunit : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
      calc ∑ p, (((1 : Matrix R R ℂ) ⊗ₖ V) *ᵥ ψ0) (r, p) *
              star ((((1 : Matrix R R ℂ) ⊗ₖ V) *ᵥ ψ0) (s, p))
          = ∑ p, (∑ q1, V p q1 * ψ0 (r, q1)) * (∑ q2, star (V p q2) * star (ψ0 (s, q2))) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hcoord r p, hcoord s p, star_sum]
              congr 1
              refine Finset.sum_congr rfl fun q2 _ => ?_
              rw [StarMul.star_mul, mul_comm]
        _ = ∑ q1, ∑ q2, (∑ p, star (V p q2) * V p q1) * (ψ0 (r, q1) * star (ψ0 (s, q2))) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q1 _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q2 _ => ?_
              refine Finset.sum_congr rfl fun p _ => ?_
              ring
        _ = ∑ q1, ∑ q2, (if q2 = q1 then (1 : ℂ) else 0) * (ψ0 (r, q1) * star (ψ0 (s, q2))) := by
              refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun q2 _ => ?_
              congr 1
              have h := congrFun (congrFun hVunit q2) q1
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
        _ = ∑ q1, ψ0 (r, q1) * star (ψ0 (s, q1)) := by
              refine Finset.sum_congr rfl fun q1 _ => ?_
              simp
    exact ⟨hE, href⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Shell emission frequency gap `ω_j = M_{n-j} - M_{n-j-1}` at step `j : Fin n`. -/
def shellGap {n : ℕ} (M : Fin (n + 1) → ℝ) (j : Fin n) : ℝ :=
  M ⟨n - j.1, by omega⟩ - M ⟨n - j.1 - 1, by omega⟩

/-- Total microcanonical shell-plus-radiation energy at stage `j : Fin (n + 1)`. -/
def shellFockTotalEnergy {n : ℕ} (M : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  M ⟨n - j.1, by omega⟩ + ∑ i : Fin n, if i.1 < j.1 then shellGap M i else 0

/-- Genuine rectangular microcanonical shell-to-one-photon-polarization step isometry
mapping `(H_rem × Bool) × R` (body shell `n - j`, logical bit `b`, external reference `r`)
into the strictly larger space `(H_rem × Bool × Fin (n + 1)) × R` (body shell `n - (j + 1)`,
emitted photon polarization `b` at frequency `ω_j`, emission stage `j.succ`, external reference `r`). -/
def microcanonicalStepIsometry {n : ℕ} {H_rem R : Type*} [DecidableEq H_rem] [DecidableEq R]
    (j : Fin n) :
    Matrix ((H_rem × Bool × Fin (n + 1)) × R) ((H_rem × Bool) × R) ℂ :=
  fun ⟨⟨h', p', s'⟩, r'⟩ ⟨⟨h, b⟩, r⟩ =>
    if h' = h ∧ p' = b ∧ s' = j.succ ∧ r' = r then 1 else 0

/-- Theorem 2 (`prop:emission` (i), microcanonical shell/Fock exact energy conservation & isometric
polarization transport with arbitrary external references):
for ANY strictly increasing body shells `0 ≤ M 0 < M 1 < ... < M n`:
1. Every shell gap `ω_j = M_{n-j} - M_{n-j-1}` is strictly positive.
2. At every emission stage `j : Fin (n + 1)`, total energy `M_{n-j} + E_rad(j)` equals `M n`
   identically (zero drive work during emission), and the body mass drop `M n - M_{n-j}` equals
   the emitted photon energy `E_rad(j) = ∑_{i < j} ω_i`.
3. For ANY finite remaining-hole space `H_rem` and external reference `R`, the genuine rectangular
   step isometry `V = microcanonicalStepIsometry j : Matrix ((H_rem × Bool × Fin (n+1)) × R) ((H_rem × Bool) × R) ℂ`
   satisfies `Vᴴ * V = 1` (preserving all inner products and reference entanglement), strictly
   intertwines the diagonal shell-plus-photon Hamiltonians `H_out * V = V * H_in`, and preserves
   the reduced `R`-density matrix `Tr_{sys}(V ρ Vᴴ) = Tr_{sys}(ρ)` identically for every `ρ`. -/
theorem microcanonical_shell_fock_energy_conservation {n : ℕ} (M : Fin (n + 1) → ℝ)
    (hM_mono : ∀ i : Fin n, M i.castSucc < M i.succ) :
    (∀ j : Fin n, 0 < shellGap M j) ∧
    (∀ j : Fin (n + 1),
      shellFockTotalEnergy M j = M ⟨n, by omega⟩ ∧
      M ⟨n, by omega⟩ - M ⟨n - j.1, by omega⟩ =
        ∑ i : Fin n, if i.1 < j.1 then shellGap M i else 0) ∧
    (∀ {H_rem R : Type*} [Fintype H_rem] [DecidableEq H_rem] [Fintype R] [DecidableEq R]
       (j : Fin n),
      let V := microcanonicalStepIsometry (n := n) (H_rem := H_rem) (R := R) j
      let H_in : Matrix ((H_rem × Bool) × R) ((H_rem × Bool) × R) ℂ :=
        Matrix.diagonal (fun _ => ((shellFockTotalEnergy M j.castSucc : ℝ) : ℂ))
      let H_out : Matrix ((H_rem × Bool × Fin (n + 1)) × R) ((H_rem × Bool × Fin (n + 1)) × R) ℂ :=
        Matrix.diagonal (fun ⟨⟨_, _, s⟩, _⟩ => ((shellFockTotalEnergy M s : ℝ) : ℂ))
      Vᴴ * V = 1 ∧
      H_out * V = V * H_in ∧
      (∀ (ρ : Matrix ((H_rem × Bool) × R) ((H_rem × Bool) × R) ℂ) (r1 r2 : R),
        (∑ x : H_rem × Bool × Fin (n + 1), (V * ρ * Vᴴ) (x, r1) (x, r2)) =
          ∑ y : H_rem × Bool, ρ (y, r1) (y, r2))) := by
  have hgap_pos : ∀ j : Fin n, 0 < shellGap M j := by
    intro j
    unfold shellGap
    have hlt := hM_mono ⟨n - j.1 - 1, by omega⟩
    have heq1 : (⟨n - j.1 - 1, by omega⟩ : Fin n).castSucc = ⟨n - j.1 - 1, by omega⟩ := rfl
    have heq2 : (⟨n - j.1 - 1, by omega⟩ : Fin n).succ = ⟨n - j.1, by omega⟩ := by
      ext; dsimp; omega
    rw [heq1, heq2] at hlt
    linarith
  have hcons : ∀ j : Fin (n + 1),
      shellFockTotalEnergy M j = M ⟨n, by omega⟩ ∧
      M ⟨n, by omega⟩ - M ⟨n - j.1, by omega⟩ =
        ∑ i : Fin n, if i.1 < j.1 then shellGap M i else 0 := by
    have haux : ∀ k : ℕ, (hk : k ≤ n) →
        M ⟨n - k, by omega⟩ + (∑ i : Fin n, if i.1 < k then shellGap M i else 0) =
          M ⟨n, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hstep : (∑ i : Fin n, if i.1 < k + 1 then shellGap M i else 0) =
            (∑ i : Fin n, if i.1 < k then shellGap M i else 0) +
              shellGap M ⟨k, by omega⟩ := by
          have hsplit : ∀ i : Fin n,
              (if i.1 < k + 1 then shellGap M i else 0) =
                (if i.1 < k then shellGap M i else 0) +
                  (if i = ⟨k, by omega⟩ then shellGap M i else 0) := by
            intro i
            by_cases hlt : i.1 < k
            · have hne : i ≠ ⟨k, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hlt1 : i.1 < k + 1 := by omega
              simp [hlt, hlt1, hne]
            · by_cases heq : i.1 = k
              · have hieq : i = ⟨k, by omega⟩ := Fin.ext heq
                simp [hieq]
              · have hne : i ≠ ⟨k, by omega⟩ := fun h => heq (congrArg Fin.val h)
                have hge : ¬ i.1 < k + 1 := by omega
                simp [hlt, hge, hne]
          simp_rw [hsplit, Finset.sum_add_distrib]
          simp
        rw [hstep]
        have hprev := ih (by omega)
        have hgap_eq : shellGap M ⟨k, by omega⟩ =
            M ⟨n - k, by omega⟩ - M ⟨n - (k + 1), by omega⟩ := by
          unfold shellGap
          dsimp
          have hidx : (⟨n - k - 1, by omega⟩ : Fin (n + 1)) = ⟨n - (k + 1), by omega⟩ := by
            ext; dsimp; omega
          rw [hidx]
        linarith
    intro j
    have h1 := haux j.1 (by omega)
    refine ⟨h1, by linarith⟩
  refine ⟨hgap_pos, hcons, ?_⟩
  intro H_rem R _ _ _ _ j
  dsimp only
  set V := microcanonicalStepIsometry (n := n) (H_rem := H_rem) (R := R) j
  have hiso : Vᴴ * V = 1 := by
    ext ⟨⟨h1, b1⟩, r1⟩ ⟨⟨h2, b2⟩, r2⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V,
      microcanonicalStepIsometry]
    rw [Finset.sum_eq_single ((h1, b1, j.succ), r1)]
    · by_cases hc : ((h1, b1), r1) = ((h2, b2), r2)
      · rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩
        simp
      · rw [if_neg hc]
        have hnot : ¬ (h1 = h2 ∧ b1 = b2 ∧ r1 = r2) := fun ⟨hh, hb, hr⟩ =>
          hc (by subst hh hb hr; rfl)
        have h1' : (if h1 = h2 ∧ b1 = b2 ∧ j.succ = j.succ ∧ r1 = r2 then (1 : ℂ) else 0) = 0 :=
          if_neg (fun ⟨hh, hb, _, hr⟩ => hnot ⟨hh, hb, hr⟩)
        rw [h1', mul_zero]
    · intro ⟨⟨h', p', s'⟩, r'⟩ _ hne
      have hnot : ¬ (h' = h1 ∧ p' = b1 ∧ s' = j.succ ∧ r' = r1) := fun ⟨hh, hp, hs, hr⟩ =>
        hne (by subst hh hp hs hr; rfl)
      simp only [if_neg hnot, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinter :
      Matrix.diagonal (fun p : (H_rem × Bool × Fin (n + 1)) × R =>
        ((shellFockTotalEnergy M p.1.2.2 : ℝ) : ℂ)) * V =
      V * Matrix.diagonal (fun _ : (H_rem × Bool) × R =>
        ((shellFockTotalEnergy M j.castSucc : ℝ) : ℂ)) := by
    ext ⟨⟨h', p', s'⟩, r'⟩ ⟨⟨h, b⟩, r⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, V, microcanonicalStepIsometry]
    by_cases hc : h' = h ∧ p' = b ∧ s' = j.succ ∧ r' = r
    · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
      simp [(hcons j.succ).1, (hcons j.castSucc).1]
    · simp [hc]
  have hred : ∀ (ρ : Matrix ((H_rem × Bool) × R) ((H_rem × Bool) × R) ℂ) (r1 r2 : R),
      (∑ x : H_rem × Bool × Fin (n + 1), (V * ρ * Vᴴ) (x, r1) (x, r2)) =
        ∑ y : H_rem × Bool, ρ (y, r1) (y, r2) := by
    intro ρ r1 r2
    have hVrho : ∀ (h' : H_rem) (p' : Bool) (s' : Fin (n + 1)) (a : (H_rem × Bool) × R),
        (V * ρ) ((h', p', s'), r1) a =
          if s' = j.succ then ρ ((h', p'), r1) a else 0 := by
      intro h' p' s' a
      rw [Matrix.mul_apply]
      by_cases hs : s' = j.succ
      · subst hs
        rw [Finset.sum_eq_single ((h', p'), r1)]
        · simp [V, microcanonicalStepIsometry]
        · intro ⟨⟨h, b⟩, r⟩ _ hne
          have hnot : ¬ (h' = h ∧ p' = b ∧ j.succ = j.succ ∧ r1 = r) := fun ⟨hh, hp, _, hr⟩ =>
            hne (by subst hh hp hr; rfl)
          change (if h' = h ∧ p' = b ∧ j.succ = j.succ ∧ r1 = r then (1 : ℂ) else 0) * ρ ((h, b), r) a = 0
          rw [if_neg hnot, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun ⟨⟨h, b⟩, r⟩ _ => ?_
        simp [V, microcanonicalStepIsometry, hs]
    have hmul : ∀ (h' : H_rem) (p' : Bool) (s' : Fin (n + 1)),
        (V * ρ * Vᴴ) ((h', p', s'), r1) ((h', p', s'), r2) =
          if s' = j.succ then ρ ((h', p'), r1) ((h', p'), r2) else 0 := by
      intro h' p' s'
      rw [Matrix.mul_apply]
      by_cases hs : s' = j.succ
      · subst hs
        rw [if_pos rfl, Finset.sum_eq_single ((h', p'), r2)]
        · rw [hVrho]; simp [V, microcanonicalStepIsometry]
        · intro ⟨⟨h, b⟩, r⟩ _ hne
          have hnot : ¬ (h' = h ∧ p' = b ∧ j.succ = j.succ ∧ r2 = r) := fun ⟨hh, hp, _, hr⟩ =>
            hne (by subst hh hp hr; rfl)
          change (V * ρ) ((h', p', j.succ), r1) ((h, b), r) *
            star (if h' = h ∧ p' = b ∧ j.succ = j.succ ∧ r2 = r then (1 : ℂ) else 0) = 0
          rw [if_neg hnot, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hs]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hVrho, if_neg hs, zero_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp_rw [hmul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact ⟨hiso, hinter, hred⟩

/-! ### Part (ii): Autonomous Positive Full-Fock Hamiltonian & Hierarchical Cascade -/

/-- Occupation increment on lead `k`, mode `m` in the full multi-mode bosonic Fock space
`Fin N → Fin M_lead → ℕ` (no occupation cutoff). -/
def fockInc {N M_lead : ℕ} (occ : Fin N → Fin M_lead → ℕ) (k : Fin N) (m : Fin M_lead) :
    Fin N → Fin M_lead → ℕ :=
  fun k' m' => if k' = k ∧ m' = m then occ k' m' + 1 else occ k' m'

/-- Full bosonic Fock quadratic form `⟨ψ, H_full ψ⟩` on ANY finitely supported vector `ψ`
(arbitrary occupation numbers `occ : Fin N → Fin M_lead → ℕ`, no occupation cutoff, arbitrary
polarization/reference `PolRef`):
`H_full = H_body + ∑_{k,m} ω_{k,m} a†_{k,m} a_{k,m} + ∑_{k,m} (g_{k,m} |k+1⟩⟨k| a†_{k,m} + h.c.)`. -/
def fullFockQuadForm {N M_lead : ℕ} {PolRef : Type*} [Fintype PolRef]
    (E_body : Fin (N + 1) → ℝ) (ω : Fin N → Fin M_lead → ℝ) (g : Fin N → Fin M_lead → ℂ)
    (S : Finset (Fin N → Fin M_lead → ℕ))
    (ψ : Fin (N + 1) → (Fin N → Fin M_lead → ℕ) → PolRef → ℂ) : ℂ :=
  (∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef,
      ((E_body s + ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) : ℝ) : ℂ) *
        (star (ψ s occ r) * ψ s occ r)) +
  (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
      let fac : ℝ := Real.sqrt ((occ k m + 1 : ℕ) : ℝ)
      g k m * (fac : ℂ) * star (ψ k.succ (fockInc occ k m) r) * ψ k.castSucc occ r +
      star (g k m) * (fac : ℂ) * star (ψ k.castSucc occ r) * ψ k.succ (fockInc occ k m) r)

/-- Theorem 3 (`prop:emission` (ii), full-Fock Cauchy–Schwarz nonnegativity without cutoff):
for ANY stage energies `E_body : Fin (N + 1) → ℝ` with `0 ≤ E_body (Fin.last N)`, ANY positive
photon frequencies `ω k m > 0`, and ANY couplings `g k m : ℂ` obeying the lead-wise
Cauchy–Schwarz threshold `∑ m, ‖g k m‖^2 / ω k m ≤ E_body k.castSucc` (for every `k : Fin N`),
for EVERY finitely supported full-Fock state `ψ` (with support `S` such that `ψ s occ r = 0` for
`occ ∉ S`, across ALL occupation numbers `ℕ` and ANY finite polarization/reference space `PolRef`):
`fullFockQuadForm E_body ω g S ψ` is purely real (`Im = 0`) and nonnegative (`0 ≤ Re`). -/
theorem autonomous_full_fock_hamiltonian_nonneg {N M_lead : ℕ} {PolRef : Type*} [Fintype PolRef]
    (E_body : Fin (N + 1) → ℝ) (ω : Fin N → Fin M_lead → ℝ) (g : Fin N → Fin M_lead → ℂ)
    (hE_last : 0 ≤ E_body (Fin.last N))
    (hω_pos : ∀ k : Fin N, ∀ m : Fin M_lead, 0 < ω k m)
    (hCS : ∀ k : Fin N, (∑ m : Fin M_lead, ‖g k m‖ ^ 2 / ω k m) ≤ E_body k.castSucc)
    (S : Finset (Fin N → Fin M_lead → ℕ))
    (ψ : Fin (N + 1) → (Fin N → Fin M_lead → ℕ) → PolRef → ℂ)
    (hsupp : ∀ s occ r, occ ∉ S → ψ s occ r = 0) :
    (fullFockQuadForm E_body ω g S ψ).im = 0 ∧
    0 ≤ (fullFockQuadForm E_body ω g S ψ).re := by
  have hnorm_mul : ∀ z : ℂ, (star z * z).im = 0 ∧ (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
    exact ⟨rfl, rfl⟩
  -- Imaginary part vanishes identically
  have him : (fullFockQuadForm E_body ω g S ψ).im = 0 := by
    unfold fullFockQuadForm
    rw [Complex.add_im]
    have h1 : (∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef,
        ((E_body s + ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) : ℝ) : ℂ) *
          (star (ψ s occ r) * ψ s occ r)).im = 0 := by
      simp only [Complex.im_sum]
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun occ _ =>
        Finset.sum_eq_zero fun r _ => ?_
      rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, (hnorm_mul _).1, mul_zero]
    have h2 : (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
        (g k m * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          star (ψ k.succ (fockInc occ k m) r) * ψ k.castSucc occ r +
         star (g k m) * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          star (ψ k.castSucc occ r) * ψ k.succ (fockInc occ k m) r)).im = 0 := by
      simp only [Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ =>
        Finset.sum_eq_zero fun occ _ => Finset.sum_eq_zero fun r _ => ?_
      set z : ℂ := g k m * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        star (ψ k.succ (fockInc occ k m) r) * ψ k.castSucc occ r
      have hconj : star z = star (g k m) * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          star (ψ k.castSucc occ r) * ψ k.succ (fockInc occ k m) r := by
        simp only [z, StarMul.star_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
        ring
      rw [← hconj, Complex.add_im, Complex.star_def, Complex.conj_im]
      ring
    rw [h1, h2, add_zero]
  -- Real part is nonnegative by per-edge, per-mode Cauchy–Schwarz:
  -- 2 Re(g √(n+1) conj(ψ_{k+1}(occ+e_{km})) ψ_k(occ)) ≥ -(|g|^2 / ω_{km}) ‖ψ_k(occ)‖^2 - ω_{km} (n+1) ‖ψ_{k+1}(occ+e_{km})‖^2
  have hre : 0 ≤ (fullFockQuadForm E_body ω g S ψ).re := by
    unfold fullFockQuadForm
    rw [Complex.add_re]
    have hdiag_clean : (∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef,
        ((E_body s + ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) : ℝ) : ℂ) *
          (star (ψ s occ r) * ψ s occ r)).re =
        (∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef, E_body s * ‖ψ s occ r‖ ^ 2) +
        (∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef,
          ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) * ‖ψ s occ r‖ ^ 2) := by
      simp only [Complex.re_sum]
      have hpt : ∀ s occ r,
          (((E_body s + ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) : ℝ) : ℂ) *
            (star (ψ s occ r) * ψ s occ r)).re =
          E_body s * ‖ψ s occ r‖ ^ 2 +
            ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) * ‖ψ s occ r‖ ^ 2 := by
        intro s occ r
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          (hnorm_mul _).2, add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
      simp_rw [hpt, Finset.sum_add_distrib]
    -- Lower bound the interaction term by AM-GM / Cauchy-Schwarz on every (k, m, occ, r)
    have hint_lower :
        -(∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          ((‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2 +
           ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2)) ≤
        (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          (g k m * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            star (ψ k.succ (fockInc occ k m) r) * ψ k.castSucc occ r +
           star (g k m) * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            star (ψ k.castSucc occ r) * ψ k.succ (fockInc occ k m) r)).re := by
      simp only [Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun m _ =>
        Finset.sum_le_sum fun occ _ => Finset.sum_le_sum fun r _ => ?_
      set z : ℂ := g k m * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        star (ψ k.succ (fockInc occ k m) r) * ψ k.castSucc occ r
      have hconj : star z = star (g k m) * ((Real.sqrt ((occ k m + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          star (ψ k.castSucc occ r) * ψ k.succ (fockInc occ k m) r := by
        simp only [z, StarMul.star_mul, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]; ring
      rw [← hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
      have hre_le : -‖z‖ ≤ z.re := (neg_le_neg (Complex.abs_re_le_norm z)).trans (neg_abs_le z.re)
      have hz_norm : ‖z‖ = ‖g k m‖ * Real.sqrt ((occ k m + 1 : ℕ) : ℝ) *
          ‖ψ k.succ (fockInc occ k m) r‖ * ‖ψ k.castSucc occ r‖ := by
        dsimp [z]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_conj]
      have hω := hω_pos k m
      have hsq : 0 ≤ (‖g k m‖ / Real.sqrt (ω k m) * ‖ψ k.castSucc occ r‖ -
          Real.sqrt (ω k m) * Real.sqrt ((occ k m + 1 : ℕ) : ℝ) *
            ‖ψ k.succ (fockInc occ k m) r‖) ^ 2 := sq_nonneg _
      have hsqrt_ω : Real.sqrt (ω k m) ^ 2 = ω k m := Real.sq_sqrt hω.le
      have hsqrt_n : Real.sqrt ((occ k m + 1 : ℕ) : ℝ) ^ 2 = ((occ k m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      have hsqrt_ne : Real.sqrt (ω k m) ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
      have hamgm : 2 * ‖z‖ ≤ (‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2 +
          ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2 := by
        rw [hz_norm]
        have hexp : (‖g k m‖ / Real.sqrt (ω k m) * ‖ψ k.castSucc occ r‖ -
            Real.sqrt (ω k m) * Real.sqrt ((occ k m + 1 : ℕ) : ℝ) *
              ‖ψ k.succ (fockInc occ k m) r‖) ^ 2 =
            (‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2 +
            ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2 -
            2 * (‖g k m‖ * Real.sqrt ((occ k m + 1 : ℕ) : ℝ) *
              ‖ψ k.succ (fockInc occ k m) r‖ * ‖ψ k.castSucc occ r‖) := by
          rw [sub_sq, mul_pow, mul_pow, div_pow, mul_pow, hsqrt_ω, hsqrt_n]
          have hcross : 2 * (‖g k m‖ / Real.sqrt (ω k m) * ‖ψ k.castSucc occ r‖) *
              (Real.sqrt (ω k m) * Real.sqrt ((occ k m + 1 : ℕ) : ℝ) *
                ‖ψ k.succ (fockInc occ k m) r‖) =
              2 * (‖g k m‖ * Real.sqrt ((occ k m + 1 : ℕ) : ℝ) *
                ‖ψ k.succ (fockInc occ k m) r‖ * ‖ψ k.castSucc occ r‖) := by
            field_simp [hsqrt_ne]
          linarith
        linarith
      linarith
    -- Compare the two parts of the lower bound against H_body and H_lead respectively!
    -- Part A: body energy dominates ∑_k (∑_m ‖g k m‖^2 / ω k m) ‖ψ k.castSucc‖^2
    have hbody_dom :
        (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          (‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2) ≤
        ∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef, E_body s * ‖ψ s occ r‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast : 0 ≤ ∑ occ ∈ S, ∑ r : PolRef, E_body (Fin.last N) * ‖ψ (Fin.last N) occ r‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hE_last (sq_nonneg _)
      suffices hcast : (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
            (‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2) ≤
          ∑ k : Fin N, ∑ occ ∈ S, ∑ r : PolRef, E_body k.castSucc * ‖ψ k.castSucc occ r‖ ^ 2 by
        linarith
      refine Finset.sum_le_sum fun k _ => ?_
      have hswap : (∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
            (‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2) =
          ∑ occ ∈ S, ∑ r : PolRef,
            (∑ m : Fin M_lead, ‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun occ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul]
      rw [hswap]
      refine Finset.sum_le_sum fun occ _ => Finset.sum_le_sum fun r _ => ?_
      exact mul_le_mul_of_nonneg_right (hCS k) (sq_nonneg _)
    -- Part B: photon lead energy at stage k.succ dominates ∑_{occ ∈ S} ω k m (occ k m + 1) ‖ψ k.succ (fockInc occ k m) r‖^2
    have hlead_dom :
        (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2) ≤
        ∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef,
          ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) * ‖ψ s occ r‖ ^ 2 := by
      -- Drop s = 0, and on s = k.succ drop all (k', m') with k' ≠ k!
      rw [Fin.sum_univ_succ]
      have hs0 : 0 ≤ ∑ occ ∈ S, ∑ r : PolRef,
          ∑ k : Fin N, ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) * ‖ψ 0 occ r‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ =>
            mul_nonneg (mul_nonneg (hω_pos k m).le (Nat.cast_nonneg _)) (sq_nonneg _)
      suffices hsucc : (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
            ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2) ≤
          ∑ k : Fin N, ∑ occ ∈ S, ∑ r : PolRef,
            ∑ k' : Fin N, ∑ m : Fin M_lead, ω k' m * (occ k' m : ℝ) * ‖ψ k.succ occ r‖ ^ 2 by
        linarith
      refine Finset.sum_le_sum fun k _ => ?_
      -- On stage k.succ, retain only the term k' = k in the inner sum
      have hkeep_k : (∑ occ ∈ S, ∑ r : PolRef,
            ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) * ‖ψ k.succ occ r‖ ^ 2) ≤
          ∑ occ ∈ S, ∑ r : PolRef,
            ∑ k' : Fin N, ∑ m : Fin M_lead, ω k' m * (occ k' m : ℝ) * ‖ψ k.succ occ r‖ ^ 2 := by
        refine Finset.sum_le_sum fun occ _ => Finset.sum_le_sum fun r _ => ?_
        exact Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun m _ =>
          mul_nonneg (mul_nonneg (hω_pos k' m).le (Nat.cast_nonneg _)) (sq_nonneg _))
          (Finset.mem_univ k)
      refine le_trans ?_ hkeep_k
      have hreord2 : (∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
            ω k m * (occ k m : ℝ) * ‖ψ k.succ occ r‖ ^ 2) =
          ∑ occ ∈ S, ∑ r : PolRef,
            ∑ m : Fin M_lead, ω k m * (occ k m : ℝ) * ‖ψ k.succ occ r‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun occ _ => ?_
        rw [Finset.sum_comm]
      rw [← hreord2]
      refine Finset.sum_le_sum fun m _ => ?_
      -- Compare ∑_{occ ∈ S} f(fockInc occ k m) ≤ ∑_{occ' ∈ S} f(occ')
      -- since fockInc (·) k m is injective and terms with fockInc occ k m ∉ S are 0!
      have hinj : Function.Injective (fun occ : Fin N → Fin M_lead → ℕ => fockInc occ k m) := by
        intro o1 o2 h
        ext k' m'
        have hpt := congrFun (congrFun h k') m'
        by_cases hkm : k' = k ∧ m' = m
        · rcases hkm with ⟨rfl, rfl⟩
          simp [fockInc] at hpt
          exact hpt
        · simp [fockInc, hkm] at hpt
          exact hpt
      have hterm : ∀ occ ∈ S,
          (∑ r : PolRef, ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2) =
          ∑ r : PolRef, ω k m * ((fockInc occ k m k m : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2 := by
        intro occ _; simp [fockInc]
      rw [Finset.sum_congr rfl hterm]
      let g_fn : (Fin N → Fin M_lead → ℕ) → ℝ := fun occ' =>
        ∑ r : PolRef, ω k m * (occ' k m : ℝ) * ‖ψ k.succ occ' r‖ ^ 2
      have hmap : (∑ occ ∈ S, g_fn (fockInc occ k m)) =
          ∑ occ' ∈ S.image (fun occ => fockInc occ k m), g_fn occ' := by
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      change (∑ occ ∈ S, g_fn (fockInc occ k m)) ≤ ∑ occ' ∈ S, g_fn occ'
      rw [hmap]
      have hsub : (∑ occ' ∈ S.image (fun occ => fockInc occ k m), g_fn occ') =
          ∑ occ' ∈ (S.image (fun occ => fockInc occ k m)) ∩ S, g_fn occ' := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun occ' _ hnot => ?_
        have hnotS : occ' ∉ S := fun hS => hnot (Finset.mem_inter.mpr ⟨‹_›, hS⟩)
        dsimp [g_fn]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hsupp k.succ occ' r hnotS, norm_zero, zero_pow two_ne_zero, mul_zero]
      rw [hsub]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun occ' _ _ => ?_
      dsimp [g_fn]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (mul_nonneg (hω_pos k m).le (Nat.cast_nonneg _)) (sq_nonneg _)
    -- Combine hdiag_clean, hint_lower, hbody_dom, hlead_dom!
    have hsplit_int :
        (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          ((‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2 +
           ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2)) =
        (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          (‖g k m‖ ^ 2 / ω k m) * ‖ψ k.castSucc occ r‖ ^ 2) +
        (∑ k : Fin N, ∑ m : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
          ω k m * ((occ k m + 1 : ℕ) : ℝ) * ‖ψ k.succ (fockInc occ k m) r‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hdiag_clean]
    linarith [hint_lower, hsplit_int, hbody_dom, hlead_dom]
  exact ⟨him, hre⟩

/-- Universal sharpness theorem for Theorem 3 (`prop:emission` (ii)):
for ANY `N, M_lead : ℕ`, any nonempty finite polarization/reference space `PolRef`, any
parameters `(E_body, ω, g)` with `ω > 0`, and ANY edge `k : Fin N` with `0 ≤ E_body k.succ`
strictly violating the effective Schur-complement threshold
`E_body k.castSucc < ∑ m, ‖g k m‖^2 / (E_body k.succ + ω k m)` (which coincides with the
Cauchy–Schwarz threshold `∑ m, ‖g k m‖^2 / ω k m` whenever `E_body k.succ = 0`), there exists an
explicit finitely supported Fock state `ψ` achieving the exact negative energy expectation
`E_body k.castSucc - ∑ m, ‖g k m‖^2 / (E_body k.succ + ω k m) < 0`. -/
theorem autonomous_full_fock_threshold_sharp {N M_lead : ℕ} {PolRef : Type*}
    [Fintype PolRef] [DecidableEq PolRef] [Nonempty PolRef]
    (E_body : Fin (N + 1) → ℝ) (ω : Fin N → Fin M_lead → ℝ) (g : Fin N → Fin M_lead → ℂ)
    (k : Fin N)
    (hω_pos : ∀ k' m, 0 < ω k' m)
    (hE_succ : 0 ≤ E_body k.succ)
    (hviol : E_body k.castSucc < ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / (E_body k.succ + ω k m)) :
    ∃ (S : Finset (Fin N → Fin M_lead → ℕ))
      (ψ : Fin (N + 1) → (Fin N → Fin M_lead → ℕ) → PolRef → ℂ),
      (∀ s occ r, occ ∉ S → ψ s occ r = 0) ∧
      (fullFockQuadForm E_body ω g S ψ).re =
        E_body k.castSucc - ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / (E_body k.succ + ω k m) ∧
      (fullFockQuadForm E_body ω g S ψ).re < 0 := by
  let r0 : PolRef := Classical.arbitrary PolRef
  let occ0 : Fin N → Fin M_lead → ℕ := fun _ _ => 0
  let occ1 : Fin M_lead → (Fin N → Fin M_lead → ℕ) := fun m => fockInc occ0 k m
  let S : Finset (Fin N → Fin M_lead → ℕ) := insert occ0 (Finset.univ.image occ1)
  let a : Fin M_lead → ℝ := fun m => E_body k.succ + ω k m
  have ha_pos : ∀ m : Fin M_lead, 0 < a m := fun m => by
    dsimp [a]; linarith [hE_succ, hω_pos k m]
  have hocc1_ne0 : ∀ m : Fin M_lead, occ1 m ≠ occ0 := by
    intro m h
    have := congrFun (congrFun h k) m
    simp [occ0, occ1, fockInc] at this
  have hocc1_inj : Function.Injective occ1 := by
    intro m1 m2 h
    by_contra hne
    have := congrFun (congrFun h k) m1
    simp [occ0, occ1, fockInc, hne] at this
  have hk_ne : k.castSucc ≠ k.succ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let ψ : Fin (N + 1) → (Fin N → Fin M_lead → ℕ) → PolRef → ℂ := fun s occ r =>
    if r = r0 then
      if s = k.castSucc ∧ occ = occ0 then 1
      else if s = k.succ then
        ∑ m : Fin M_lead, if occ = occ1 m then -(g k m) / (a m : ℂ) else 0
      else 0
    else 0
  have hsupp : ∀ s occ r, occ ∉ S → ψ s occ r = 0 := by
    intro s occ r hnot
    have h0 : occ ≠ occ0 := fun h => hnot (by simp [S, h])
    have h1 : ∀ m : Fin M_lead, occ ≠ occ1 m := fun m h =>
      hnot (by simp [S, h])
    dsimp [ψ]
    split_ifs with hr hsc hs
    · exact absurd hsc.2 h0
    · exact Finset.sum_eq_zero fun m _ => by simp [h1 m]
    · rfl
    · rfl
  have hψ_occ0 : ∀ (s : Fin (N + 1)) (r : PolRef),
      ψ s occ0 r = if r = r0 ∧ s = k.castSucc then 1 else 0 := by
    intro s r
    dsimp [ψ]
    by_cases hr : r = r0
    · by_cases hs : s = k.castSucc
      · simp [hr, hs]
      · by_cases hs2 : s = k.succ
        · rw [if_pos hr, if_neg (fun h => hs h.1), if_pos hs2, if_neg (fun h => hs h.2)]
          exact Finset.sum_eq_zero fun m _ => if_neg (hocc1_ne0 m).symm
        · simp [hr, hs, hs2]
    · simp [hr]
  have hψ_occ1 : ∀ (s : Fin (N + 1)) (m : Fin M_lead) (r : PolRef),
      ψ s (occ1 m) r = if r = r0 ∧ s = k.succ then -(g k m) / (a m : ℂ) else 0 := by
    intro s m r
    dsimp [ψ]
    by_cases hr : r = r0
    · by_cases hs : s = k.succ
      · have hne' : ¬ (s = k.castSucc ∧ occ1 m = occ0) := fun h => hocc1_ne0 m h.2
        rw [if_pos hr, if_neg hne', if_pos hs, if_pos ⟨hr, hs⟩]
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'
          exact if_neg (fun h => hm' (hocc1_inj h).symm)
        · intro h; exact absurd (Finset.mem_univ m) h
      · have hne' : ¬ (s = k.castSucc ∧ occ1 m = occ0) := fun h => hocc1_ne0 m h.2
        rw [if_pos hr, if_neg hne', if_neg hs, if_neg (fun h => hs h.2)]
    · rw [if_neg hr, if_neg (fun h => hr h.1)]
  have hinc_occ1_ne : ∀ (m : Fin M_lead) (k' : Fin N) (m' : Fin M_lead) (m'' : Fin M_lead),
      fockInc (occ1 m) k' m' ≠ occ1 m'' := by
    intro m k' m' m'' h
    -- Total occupation of LHS is 2 while RHS has total occupation 1
    have hsum_eq : (∑ i : Fin N, ∑ j : Fin M_lead, fockInc (occ1 m) k' m' i j) =
        ∑ i : Fin N, ∑ j : Fin M_lead, occ1 m'' i j := by rw [h]
    have hsum_occ1 : ∀ m0 : Fin M_lead, (∑ i : Fin N, ∑ j : Fin M_lead, occ1 m0 i j) = 1 := by
      intro m0
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single m0]
        · simp [occ1, occ0, fockInc]
        · intro j _ hj; simp [occ1, occ0, fockInc, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [occ1, occ0, fockInc, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_inc : (∑ i : Fin N, ∑ j : Fin M_lead, fockInc (occ1 m) k' m' i j) =
        (∑ i : Fin N, ∑ j : Fin M_lead, occ1 m i j) + 1 := by
      have hpoint : ∀ (i : Fin N) (j : Fin M_lead),
          fockInc (occ1 m) k' m' i j = occ1 m i j + (if i = k' ∧ j = m' then 1 else 0) := by
        intro i j; unfold fockInc; split_ifs <;> omega
      simp_rw [hpoint, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k']
      · rw [Finset.sum_eq_single m']
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_inc, hsum_occ1 m, hsum_occ1 m''] at hsum_eq
    omega
  have hψ_inc_occ1 : ∀ (s : Fin (N + 1)) (m : Fin M_lead) (k' : Fin N) (m' : Fin M_lead) (r : PolRef),
      ψ s (fockInc (occ1 m) k' m') r = 0 := by
    intro s m k' m' r
    have hne0 : fockInc (occ1 m) k' m' ≠ occ0 := by
      intro h
      have := congrFun (congrFun h k') m'
      simp [occ0, fockInc] at this
    dsimp [ψ]
    split_ifs with hr hsc hs
    · exact absurd hsc.2 hne0
    · exact Finset.sum_eq_zero fun m'' _ => by simp [hinc_occ1_ne m k' m' m'']
    · rfl
    · rfl
  have hS_sum : ∀ (f : (Fin N → Fin M_lead → ℕ) → ℝ),
      (∑ occ ∈ S, f occ) = f occ0 + ∑ m : Fin M_lead, f (occ1 m) := by
    intro f
    have hnotmem : occ0 ∉ Finset.univ.image occ1 := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun m h => hocc1_ne0 m h
    dsimp [S]
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun x _ y _ h => hocc1_inj h)]
  have hquad : (fullFockQuadForm E_body ω g S ψ).re =
      E_body k.castSucc - ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / a m := by
    unfold fullFockQuadForm
    rw [Complex.add_re]
    -- Term 1: diagonal H_body + H_lead
    have h1 : (∑ s : Fin (N + 1), ∑ occ ∈ S, ∑ r : PolRef,
        ((E_body s + ∑ k' : Fin N, ∑ m' : Fin M_lead, ω k' m' * (occ k' m' : ℝ) : ℝ) : ℂ) *
          (star (ψ s occ r) * ψ s occ r)).re =
        E_body k.castSucc + ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / a m := by
      simp_rw [Complex.re_sum, hS_sum]
      rw [Finset.sum_add_distrib]
      have hterm0 : (∑ s : Fin (N + 1), ∑ r : PolRef,
          (((E_body s + ∑ k' : Fin N, ∑ m' : Fin M_lead, ω k' m' * (occ0 k' m' : ℝ) : ℝ) : ℂ) *
            (star (ψ s occ0 r) * ψ s occ0 r)).re) = E_body k.castSucc := by
        rw [Finset.sum_eq_single k.castSucc]
        · rw [Finset.sum_eq_single r0]
          · simp [hψ_occ0, occ0]
          · intro r _ hr; simp [hψ_occ0, hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro s _ hs
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [hψ_occ0, hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm1 : (∑ s : Fin (N + 1), ∑ m : Fin M_lead, ∑ r : PolRef,
          (((E_body s + ∑ k' : Fin N, ∑ m' : Fin M_lead, ω k' m' * (occ1 m k' m' : ℝ) : ℝ) : ℂ) *
            (star (ψ s (occ1 m) r) * ψ s (occ1 m) r)).re) =
          ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / a m := by
        rw [Finset.sum_eq_single k.succ]
        · refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single r0]
          · rw [hψ_occ1, if_pos ⟨rfl, rfl⟩]
            have hlead_m : (∑ k' : Fin N, ∑ m' : Fin M_lead, ω k' m' * (occ1 m k' m' : ℝ)) = ω k m := by
              rw [Finset.sum_eq_single k]
              · rw [Finset.sum_eq_single m]
                · simp [occ1, occ0, fockInc]
                · intro m' _ hm'; simp [occ1, occ0, fockInc, hm']
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro k' _ hk'
                refine Finset.sum_eq_zero fun m' _ => ?_
                simp [occ1, occ0, fockInc, hk']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hlead_m]
            have hstar : star (-(g k m) / (a m : ℂ)) * (-(g k m) / (a m : ℂ)) =
                ((‖g k m‖ ^ 2 / (a m) ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_div, norm_neg,
                Complex.norm_real, Real.norm_of_nonneg (ha_pos m).le, div_pow]
            rw [hstar, ← Complex.ofReal_mul, Complex.ofReal_re]
            have hane : a m ≠ 0 := (ha_pos m).ne'
            change a m * (‖g k m‖ ^ 2 / (a m) ^ 2) = ‖g k m‖ ^ 2 / a m
            field_simp [hane]
          · intro r _ hr; simp [hψ_occ1, hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro s _ hs
          refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ => ?_
          simp [hψ_occ1, hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm0, hterm1]
    -- Term 2: interaction H_int
    have h2 : (∑ k' : Fin N, ∑ m' : Fin M_lead, ∑ occ ∈ S, ∑ r : PolRef,
        (let fac : ℝ := Real.sqrt ((occ k' m' + 1 : ℕ) : ℝ)
         g k' m' * (fac : ℂ) * star (ψ k'.succ (fockInc occ k' m') r) * ψ k'.castSucc occ r +
         star (g k' m') * (fac : ℂ) * star (ψ k'.castSucc occ r) * ψ k'.succ (fockInc occ k' m') r)).re =
        -(2 : ℝ) * ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / a m := by
      simp_rw [Complex.re_sum, hS_sum]
      have h1zero : ∀ (k' : Fin N) (m' : Fin M_lead) (m : Fin M_lead) (r : PolRef),
          (g k' m' * ((Real.sqrt ((occ1 m k' m' + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            star (ψ k'.succ (fockInc (occ1 m) k' m') r) * ψ k'.castSucc (occ1 m) r +
           star (g k' m') * ((Real.sqrt ((occ1 m k' m' + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            star (ψ k'.castSucc (occ1 m) r) * ψ k'.succ (fockInc (occ1 m) k' m') r).re = 0 := by
        intro k' m' m r
        rw [hψ_inc_occ1]
        simp
      simp_rw [h1zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_eq_single r0]
        · have hinc_eq : fockInc occ0 k m' = occ1 m' := rfl
          rw [hinc_eq, hψ_occ0, hψ_occ1, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
          simp only [occ0, zero_add, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
            mul_one, star_one]
          have hconj1 : g k m' * star (-(g k m') / (a m' : ℂ)) =
              ((-(‖g k m'‖ ^ 2 / a m') : ℝ) : ℂ) := by
            rw [Complex.star_def, map_div₀, map_neg, Complex.conj_ofReal, mul_div_assoc',
              mul_neg, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_neg,
              ← Complex.ofReal_div]
            congr 1; ring
          have hconj2 : star (g k m') * (-(g k m') / (a m' : ℂ)) =
              ((-(‖g k m'‖ ^ 2 / a m') : ℝ) : ℂ) := by
            rw [mul_div_assoc', mul_neg, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_div]
            congr 1; ring
          rw [hconj1, hconj2, Complex.add_re, Complex.ofReal_re]
          ring
        · intro r _ hr; simp [hψ_occ0, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun r _ => ?_
        have hne : k'.castSucc ≠ k.castSucc := fun h => hk' (Fin.castSucc_injective N h)
        simp [hψ_occ0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    ring
  exact ⟨S, ψ, hsupp, hquad, by linarith⟩

/-- Theorem 4 (`prop:emission` (ii), autonomous chain decoupling & zero emission-drive work):
for ANY time-independent Hermitian chain Hamiltonian `H_chain` on `Stage` lifted trivially to
`Stage × PolRef` via `H = H_chain ⊗ₖ 1_{PolRef}`:
1. Unitary evolution factors identically: `exp(-i t H) = exp(-i t H_chain) ⊗ₖ 1_{PolRef}` for all `t : ℝ`,
   so the scalar chain dynamics does not touch polarization, input, or references.
2. Total energy expectation `⟨ψ(t), H ψ(t)⟩` is identically constant for all `t : ℝ` (emission-drive
   work is identically `0`). -/
theorem autonomous_chain_decoupling_and_zero_drive_work
    {Stage PolRef : Type*} [Fintype Stage] [DecidableEq Stage] [Fintype PolRef] [DecidableEq PolRef]
    (H_chain : Matrix Stage Stage ℂ) (hH : H_chain.IsHermitian) :
    let H : Matrix (Stage × PolRef) (Stage × PolRef) ℂ := H_chain ⊗ₖ (1 : Matrix PolRef PolRef ℂ)
    let U (t : ℝ) : Matrix (Stage × PolRef) (Stage × PolRef) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)
    let U_chain (t : ℝ) : Matrix Stage Stage ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_chain)
    (∀ t : ℝ, U t = U_chain t ⊗ₖ (1 : Matrix PolRef PolRef ℂ)) ∧
    (∀ (t : ℝ) (ψ : Stage × PolRef → ℂ),
      vecExpect H (U t *ᵥ ψ) = vecExpect H ψ) := by
  intro H U U_chain
  letI : NormedAlgebra ℚ (Matrix (Stage × PolRef) (Stage × PolRef) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hpow : ∀ (n : ℕ) (A : Matrix Stage Stage ℂ),
      (A ⊗ₖ (1 : Matrix PolRef PolRef ℂ)) ^ n = (A ^ n) ⊗ₖ (1 : Matrix PolRef PolRef ℂ) := by
    intro n A
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hfac : ∀ t : ℝ, U t = U_chain t ⊗ₖ (1 : Matrix PolRef PolRef ℂ) := by
    intro t
    let z : ℂ := -Complex.I * (t : ℂ)
    have hsmul : z • H = (z • H_chain) ⊗ₖ (1 : Matrix PolRef PolRef ℂ) := by
      ext ⟨s1, r1⟩ ⟨s2, r2⟩
      simp [H, Matrix.kroneckerMap_apply, mul_assoc]
    dsimp [U, U_chain]
    change NormedSpace.exp (z • H) = NormedSpace.exp (z • H_chain) ⊗ₖ (1 : Matrix PolRef PolRef ℂ)
    rw [hsmul, NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    let ΦLin : Matrix Stage Stage ℂ →ₗ[ℂ] Matrix (Stage × PolRef) (Stage × PolRef) ℂ :=
      { toFun := fun A => A ⊗ₖ (1 : Matrix PolRef PolRef ℂ)
        map_add' := fun A B => by
          ext ⟨s1, r1⟩ ⟨s2, r2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
        map_smul' := fun c A => by
          ext ⟨s1, r1⟩ ⟨s2, r2⟩; simp [Matrix.kroneckerMap_apply, mul_assoc] }
    let Φ : Matrix Stage Stage ℂ →L[ℂ] Matrix (Stage × PolRef) (Stage × PolRef) ℂ :=
      { toLinearMap := ΦLin, cont := LinearMap.continuous_of_finiteDimensional ΦLin }
    have hsum1 : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z • H_chain) ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) (z • H_chain)
    change (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • ((z • H_chain) ⊗ₖ (1 : Matrix PolRef PolRef ℂ)) ^ n) =
      Φ (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (z • H_chain) ^ n)
    rw [Φ.map_tsum hsum1]
    congr 1; funext n
    change (n.factorial : ℂ)⁻¹ • ((z • H_chain) ⊗ₖ (1 : Matrix PolRef PolRef ℂ)) ^ n =
      Φ ((n.factorial : ℂ)⁻¹ • (z • H_chain) ^ n)
    rw [map_smul, hpow]; rfl
  have hwork : ∀ (t : ℝ) (ψ : Stage × PolRef → ℂ),
      vecExpect H (U t *ᵥ ψ) = vecExpect H ψ := by
    intro t ψ
    rw [vecExpect_unitary_conj]
    have hH_herm : H.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hH.eq]
    have hU_conj : (U t)ᴴ = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
      dsimp [U]
      rw [NormedSpace.exp_eq_tsum ℂ]
      let adjLin : Matrix (Stage × PolRef) (Stage × PolRef) ℂ →ₗ[ℝ]
          Matrix (Stage × PolRef) (Stage × PolRef) ℂ :=
        { toFun := fun A => Aᴴ
          map_add' := fun A B => Matrix.conjTranspose_add A B
          map_smul' := fun (r : ℝ) A => by
            ext i j; simp [Matrix.conjTranspose_apply, Complex.conj_ofReal] }
      let adj : Matrix (Stage × PolRef) (Stage × PolRef) ℂ →L[ℝ]
          Matrix (Stage × PolRef) (Stage × PolRef) ℂ :=
        { toLinearMap := adjLin, cont := LinearMap.continuous_of_finiteDimensional adjLin }
      have hsum1 : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • ((-Complex.I * (t : ℂ)) • H) ^ n) := by
        simpa only [NormedSpace.expSeries_apply_eq] using
          NormedSpace.expSeries_summable (𝕂 := ℂ) ((-Complex.I * (t : ℂ)) • H)
      change adj (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • ((-Complex.I * (t : ℂ)) • H) ^ n) =
        ∑' n : ℕ, (n.factorial : ℂ)⁻¹ • ((Complex.I * (t : ℂ)) • H) ^ n
      rw [adj.map_tsum hsum1]
      congr 1; funext n
      change ((n.factorial : ℂ)⁻¹ • ((-Complex.I * (t : ℂ)) • H) ^ n)ᴴ = _
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, Matrix.conjTranspose_smul, hH_herm.eq]
      have hfac_c : star ((n.factorial : ℂ)⁻¹) = (n.factorial : ℂ)⁻¹ := by
        simp
      have hz_c : star (-Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by
        simp
      rw [hfac_c, hz_c]
    have hcomm_U : Commute H (U t) := by
      dsimp [U]
      exact (Commute.refl H).smul_right (-Complex.I * (t : ℂ)) |>.exp_right
    have hUU : (U t)ᴴ * U t = 1 := by
      rw [hU_conj]
      dsimp [U]
      have hcomm_ex : Commute ((Complex.I * (t : ℂ)) • H) ((-Complex.I * (t : ℂ)) • H) :=
        ((Commute.refl H).smul_left _).smul_right _
      rw [← NormedSpace.exp_add_of_commute hcomm_ex]
      have hzero : (Complex.I * (t : ℂ)) • H + (-Complex.I * (t : ℂ)) • H = 0 := by
        rw [← add_smul]; simp
      rw [hzero, NormedSpace.exp_zero]
    have hconj_eq : (U t)ᴴ * H * U t = H := by
      calc (U t)ᴴ * H * U t = (U t)ᴴ * (H * U t) := by rw [Matrix.mul_assoc]
        _ = (U t)ᴴ * (U t * H) := by rw [hcomm_U.eq]
        _ = ((U t)ᴴ * U t) * H := by rw [Matrix.mul_assoc]
        _ = 1 * H := by rw [hUU]
        _ = H := Matrix.one_mul H
    rw [hconj_eq]
  exact ⟨hfac, hwork⟩

/-- Recursive construction of descending cascade rates `Γ_k > 0` and increasing marks `0 < t_1 < ... < t_N`
so that every incomplete-arrival sum `∑_{k<j} exp(-Γ_k (t_{k+1} - t_k)) ≤ δ / 3` and every
premature-leakage error `Γ_j * t_j ≤ δ / 3` (leaving `δ / 3` for any third error sum). -/
def cascadeSchedule (N : ℕ) (δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let prev := cascadeSchedule N δ k
    let t_next := prev.1 + Real.log (3 * (N : ℝ) / δ) / prev.2
    let Γ_next := δ / (3 * t_next)
    (t_next, Γ_next)

/-- Lower-bidiagonal continuous-time Markov generator `Q` of the `N`-stage autonomous cascade
with positive stage-to-stage transition rates `Γ : Fin N → ℝ`. -/
def cascadeGenerator {N : ℕ} (Γ : Fin N → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if h : j.1 < N then
      if i = j then -(Γ ⟨j.1, h⟩)
      else if i = ⟨j.1 + 1, by omega⟩ then Γ ⟨j.1, h⟩
      else 0
    else 0

/-- Kernel-verified matrix-exponential non-vacuity witness for the `N`-stage cascade ODE:
for ANY `N ≥ 1` and ANY positive rates `Γ : Fin N → ℝ`, `p j t := (exp (t • Q)) j 0` satisfies
all six initial-value, nonnegativity, probability-conservation, and differential-equation
hypotheses of `autonomous_hierarchical_cascade_marks`. -/
private theorem cascade_ode_matrix_exp_witness {N : ℕ} (hN : 1 ≤ N)
    (Γ : Fin N → ℝ) (hΓ_pos : ∀ k : Fin N, 0 < Γ k) :
    ∃ (p : Fin (N + 1) → ℝ → ℝ),
      p 0 0 = 1 ∧
      (∀ j : Fin (N + 1), j ≠ 0 → p j 0 = 0) ∧
      (∀ t, 0 ≤ t → ∀ j, 0 ≤ p j t) ∧
      (∀ t, 0 ≤ t → (∑ j : Fin (N + 1), p j t) = 1) ∧
      (∀ t, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 t) t) ∧
      (∀ (k : Fin N) (t : ℝ),
        HasDerivAt (p k.succ)
          (Γ k * p k.castSucc t -
            (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0)) t) := by
  letI : NormedAlgebra ℚ (Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := cascadeGenerator Γ
  let E : ℝ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun t => NormedSpace.exp (t • Q)
  let p : Fin (N + 1) → ℝ → ℝ := fun j t => E t j 0
  have hE0 : E 0 = 1 := by simp [E]
  have hp0 : p 0 0 = 1 := by simp [p, hE0]
  have hp_other : ∀ j : Fin (N + 1), j ≠ 0 → p j 0 = 0 := by
    intro j hj; simp [p, hE0, hj]
  have hcomm_exp : ∀ t : ℝ, NormedSpace.exp (t • Q) * Q = Q * NormedSpace.exp (t • Q) := by
    intro t
    have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • Q) ^ n) (NormedSpace.exp (t • Q)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • Q)).hasSum
    have hL := hsum.mul_right Q
    have hR := hsum.mul_left Q
    have hterm (n : ℕ) : ((n.factorial : ℝ)⁻¹ • (t • Q) ^ n) * Q =
        Q * ((n.factorial : ℝ)⁻¹ • (t • Q) ^ n) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_pow]
      congr 2
      exact Commute.pow_left rfl n
    simp_rw [hterm] at hL
    exact hL.unique hR
  have hentry_deriv : ∀ (j : Fin (N + 1)) (t : ℝ),
      HasDerivAt (p j) ((Q * E t) j 0) t := by
    intro j t
    have h1 : HasDerivAt E (Q * E t) t := by
      have hraw := hasDerivAt_exp_smul_const Q t
      rwa [hcomm_exp t] at hraw
    exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp h1) j)) 0
  have hQ_row0 : ∀ t : ℝ, (Q * E t) 0 0 = -(Γ ⟨0, by omega⟩) * p 0 t := by
    intro t
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · have hlt : (0 : ℕ) < N := by omega
      simp [Q, cascadeGenerator, p, hlt]
    · intro l _ hl
      dsimp [Q, cascadeGenerator]
      by_cases hlt : l.1 < N
      · rw [dif_pos hlt, if_neg (Ne.symm hl)]
        simp
      · rw [dif_neg hlt, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_rowk : ∀ (k : Fin N) (t : ℝ),
      (Q * E t) k.succ 0 =
        Γ k * p k.castSucc t -
          (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0) := by
    intro k t
    rw [Matrix.mul_apply]
    have hterm : ∀ l : Fin (N + 1),
        Q k.succ l * E t l 0 =
          (if l = k.castSucc then Γ k * p k.castSucc t else 0) +
          (if l = k.succ then
            -(if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0) else 0) := by
      intro l
      dsimp [Q, cascadeGenerator, p]
      by_cases hl1 : l = k.castSucc
      · subst hl1
        have hlt : k.castSucc.1 < N := k.2
        have hne : k.succ ≠ k.castSucc := fun h => by
          have := congrArg Fin.val h; simp at this
        have heq_succ : k.succ = ⟨k.castSucc.1 + 1, by omega⟩ := by ext; simp
        have hkeq : (⟨k.castSucc.1, hlt⟩ : Fin N) = k := by ext; rfl
        rw [dif_pos hlt, if_neg hne, if_pos heq_succ, hkeq, if_pos rfl, if_neg hne.symm, add_zero]
      · by_cases hl2 : l = k.succ
        · subst hl2
          by_cases hk : k.1 + 1 < N
          · have hlt : k.succ.1 < N := hk
            have hkeq : (⟨k.succ.1, hlt⟩ : Fin N) = ⟨k.1 + 1, hk⟩ := by ext; rfl
            rw [dif_pos hlt, if_pos rfl, hkeq, if_neg hl1, if_pos rfl, zero_add, dif_pos hk, neg_mul]
          · have hnot : ¬ k.succ.1 < N := hk
            rw [dif_neg hnot, zero_mul, if_neg hl1, if_pos rfl, zero_add, dif_neg hk, neg_zero]
        · rw [if_neg hl1, if_neg hl2, add_zero]
          by_cases h1 : l.1 < N
          · rw [dif_pos h1, if_neg (Ne.symm hl2)]
            have hne3 : k.succ ≠ ⟨l.1 + 1, by omega⟩ := by
              intro h3; apply hl1; ext
              have hval := congrArg Fin.val h3
              simp at hval ⊢
              omega
            rw [if_neg hne3, zero_mul]
          · rw [dif_neg h1, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hd0 : ∀ t : ℝ, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 t) t := fun t => by
    rw [← hQ_row0 t]; exact hentry_deriv 0 t
  have hds : ∀ (k : Fin N) (t : ℝ),
      HasDerivAt (p k.succ)
        (Γ k * p k.castSucc t -
          (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0)) t := fun k t => by
    rw [← hQ_rowk k t]; exact hentry_deriv k.succ t
  have hcol_sum : ∀ l : Fin (N + 1), (∑ j : Fin (N + 1), Q j l) = 0 := by
    intro l
    dsimp [Q, cascadeGenerator]
    by_cases hl : l.1 < N
    · simp only [hl, ↓reduceDIte]
      have hne : l ≠ ⟨l.1 + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsplit : ∀ j : Fin (N + 1),
          (if j = l then -(Γ ⟨l.1, hl⟩)
           else if j = ⟨l.1 + 1, by omega⟩ then Γ ⟨l.1, hl⟩ else 0) =
          (if j = l then -(Γ ⟨l.1, hl⟩) else 0) +
          (if j = ⟨l.1 + 1, by omega⟩ then Γ ⟨l.1, hl⟩ else 0) := by
        intro j; split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hne
        · ring
        · ring
        · ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    · simp [hl]
  have hp_sum : ∀ t : ℝ, 0 ≤ t → (∑ j : Fin (N + 1), p j t) = 1 := by
    intro t _
    have hderiv_sum : ∀ s : ℝ, HasDerivAt (fun u => ∑ j : Fin (N + 1), p j u) 0 s := by
      intro s
      have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry_deriv j s)
      have hzero : (∑ j : Fin (N + 1), (Q * E s) j 0) = 0 := by
        simp_rw [Matrix.mul_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [← Finset.sum_mul, hcol_sum l, zero_mul]
      simpa [hzero] using hd
    have hconst : (∑ j : Fin (N + 1), p j t) = ∑ j : Fin (N + 1), p j 0 :=
      is_const_of_deriv_eq_zero (fun s => (hderiv_sum s).differentiableAt)
        (fun s => (hderiv_sum s).deriv) t 0
    rw [hconst, Finset.sum_eq_single 0]
    · exact hp0
    · intro j _ hj; exact hp_other j hj
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hp_nonneg : ∀ t : ℝ, 0 ≤ t → ∀ j : Fin (N + 1), 0 ≤ p j t := by
    intro t ht j
    let lam : ℝ := ∑ k : Fin N, Γ k
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Q + lam • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    have hM_nn : ∀ a b : Fin (N + 1), 0 ≤ M a b := by
      intro a b
      dsimp [M, Q, cascadeGenerator, lam]
      by_cases hb : b.1 < N
      · simp only [hb, ↓reduceDIte, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, mul_one]
          have hle : Γ ⟨a.1, hb⟩ ≤ ∑ k : Fin N, Γ k :=
            Finset.single_le_sum (fun k _ => (hΓ_pos k).le) (Finset.mem_univ (⟨a.1, hb⟩ : Fin N))
          linarith
        · split_ifs
          · linarith [hΓ_pos ⟨b.1, hb⟩]
          · norm_num
      · simp only [hb, ↓reduceDIte, Matrix.one_apply, zero_add]
        split_ifs
        · rw [mul_one]; exact Finset.sum_nonneg fun k _ => (hΓ_pos k).le
        · simp
    have hpow_nn : ∀ (m : ℕ) (a b : Fin (N + 1)), 0 ≤ ((t • M) ^ m) a b := by
      intro m
      induction m with
      | zero =>
        intro a b
        simp only [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      | succ m ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun c _ =>
          mul_nonneg (ih a c) (mul_nonneg ht (hM_nn c b))
    have hdecomp : t • Q = (-(lam * t)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + t • M := by
      dsimp [M]
      rw [smul_add, smul_smul]
      ext a b
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    have hcomm : Commute ((-(lam * t)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) (t • M) :=
      (Commute.one_left (t • M)).smul_left (-(lam * t))
    have hexp_fac : E t = Real.exp (-(lam * t)) • NormedSpace.exp (t • M) := by
      dsimp [E]
      rw [hdecomp, NormedSpace.exp_add_of_commute hcomm]
      have hscalar : NormedSpace.exp ((-(lam * t)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) =
          (Real.exp (-(lam * t))) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) := by
        let φLin : ℝ →ₗ[ℝ] Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
          { toFun := fun c => c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
            map_add' := fun a b => add_smul a b 1
            map_smul' := fun a b => mul_smul a b 1 }
        let φ : ℝ →L[ℝ] Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
          { toLinearMap := φLin, cont := LinearMap.continuous_of_finiteDimensional φLin }
        have hsumR : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (-(lam * t)) ^ n) := by
          simpa only [NormedSpace.expSeries_apply_eq] using
            NormedSpace.expSeries_summable (𝕂 := ℝ) (-(lam * t))
        rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        change (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ((-(lam * t)) • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) ^ n) =
          φ (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (-(lam * t)) ^ n)
        rw [φ.map_tsum hsumR]
        congr 1; funext n
        rw [smul_pow, one_pow, smul_smul]
        rfl
      rw [hscalar, smul_mul_assoc, one_mul]
    dsimp [p]
    rw [hexp_fac, Matrix.smul_apply, smul_eq_mul]
    refine mul_nonneg (Real.exp_pos _).le ?_
    let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => A j 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Lc : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →L[ℝ] ℝ :=
      { toLinearMap := L, cont := LinearMap.continuous_of_finiteDimensional L }
    have hsum : Summable (fun m : ℕ => (m.factorial : ℝ)⁻¹ • (t • M) ^ m) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • M)
    change 0 ≤ Lc (NormedSpace.exp (t • M))
    rw [NormedSpace.exp_eq_tsum ℝ, Lc.map_tsum hsum]
    exact tsum_nonneg fun m => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow_nn m j 0)
  exact ⟨p, hp0, hp_other, hp_nonneg, hp_sum, hd0, hds⟩

/-- Theorem 5 (`prop:emission` (ii), autonomous hierarchical cascade hitting every stage mark with
quadratic accuracy & terminal permanence, plus kernel-verified matrix-exponential non-vacuity):
for ANY number of stages `N ≥ 1` and ANY accuracy target `ε_acc ∈ (0, 1]`, there exist explicit
positive transition rates `Γ : Fin N → ℝ` and strictly increasing mark times `t_mark : Fin (N+1) → ℝ`
with `t_mark 0 = 0` such that:
0. (Non-vacuity) The explicit matrix-exponential solution `p(j, t) = (exp(t Q))_{j, 0}` satisfies
   all six cascade ODE hypotheses (initial delta at stage `0`, nonnegativity, probability
   conservation, and exact ODE derivatives).
1. For EVERY nonnegative probability-conserving solution of the `N`-stage cascade ODE and EVERY
   stage `j ≥ 1`, `1 - p j (t_mark j) ≤ (2 / 3) * ε_acc ^ 2 ≤ ε_acc ^ 2` (sum of lagging-tail
   error `≤ (1 / 3) * ε_acc ^ 2` plus premature-leakage error `≤ (1 / 3) * ε_acc ^ 2`).
2. At the terminal mark `j = Fin.last N` and for EVERY later time `t ≥ t_mark (Fin.last N)`,
   `1 - p (Fin.last N) t ≤ (1 / 3) * ε_acc ^ 2 ≤ ε_acc ^ 2`. -/
theorem autonomous_hierarchical_cascade_marks {N : ℕ} (hN : 1 ≤ N) {ε_acc : ℝ}
    (hε_pos : 0 < ε_acc) (hε_le : ε_acc ≤ 1) :
    ∃ (Γ : Fin N → ℝ) (t_mark : Fin (N + 1) → ℝ),
      (∀ k : Fin N, 0 < Γ k) ∧
      t_mark 0 = 0 ∧
      StrictMono t_mark ∧
      (∃ (p : Fin (N + 1) → ℝ → ℝ),
        p 0 0 = 1 ∧
        (∀ j : Fin (N + 1), j ≠ 0 → p j 0 = 0) ∧
        (∀ t, 0 ≤ t → ∀ j, 0 ≤ p j t) ∧
        (∀ t, 0 ≤ t → (∑ j : Fin (N + 1), p j t) = 1) ∧
        (∀ t, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 t) t) ∧
        (∀ (k : Fin N) (t : ℝ),
          HasDerivAt (p k.succ)
            (Γ k * p k.castSucc t -
              (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0)) t)) ∧
      (∀ (p : Fin (N + 1) → ℝ → ℝ),
        p 0 0 = 1 →
        (∀ j : Fin (N + 1), j ≠ 0 → p j 0 = 0) →
        (∀ t, 0 ≤ t → ∀ j, 0 ≤ p j t) →
        (∀ t, 0 ≤ t → (∑ j : Fin (N + 1), p j t) = 1) →
        (∀ t, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 t) t) →
        (∀ (k : Fin N) (t : ℝ),
          HasDerivAt (p k.succ)
            (Γ k * p k.castSucc t -
              (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0)) t) →
        (∀ j : Fin (N + 1), 1 ≤ j.1 →
          1 - p j (t_mark j) ≤ (2 / 3 : ℝ) * ε_acc ^ 2 ∧
          1 - p j (t_mark j) ≤ ε_acc ^ 2) ∧
        (∀ t : ℝ, t_mark (Fin.last N) ≤ t →
          1 - p (Fin.last N) t ≤ (1 / 3 : ℝ) * ε_acc ^ 2 ∧
          1 - p (Fin.last N) t ≤ ε_acc ^ 2)) := by
  set δ : ℝ := ε_acc ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hε_pos
  have hδ_le : δ ≤ 1 := by
    have : ε_acc ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
    simpa [δ] using this
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hratio_gt : 1 < 3 * (N : ℝ) / δ := by
    rw [one_lt_div hδ_pos]; linarith
  have hlog_pos : 0 < Real.log (3 * (N : ℝ) / δ) := Real.log_pos hratio_gt
  have hsched_pos : ∀ k : ℕ, 0 < (cascadeSchedule N δ k).2 ∧
      (1 ≤ k → 0 < (cascadeSchedule N δ k).1) ∧
      (cascadeSchedule N δ k).1 < (cascadeSchedule N δ (k + 1)).1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [cascadeSchedule], fun h => by omega, ?_⟩
      simp only [cascadeSchedule, zero_add, div_one]
      exact hlog_pos
    | succ k ih =>
      rcases ih with ⟨hΓk, htk, hlt_prev⟩
      have ht_succ_pos : 0 < (cascadeSchedule N δ (k + 1)).1 := by
        have h0 : 0 ≤ (cascadeSchedule N δ k).1 := by
          cases k with
          | zero => simp [cascadeSchedule]
          | succ m => exact (htk (by omega)).le
        linarith
      have hΓ_succ_pos : 0 < (cascadeSchedule N δ (k + 1)).2 := by
        simp only [cascadeSchedule]
        have htn : 0 < (cascadeSchedule N δ k).1 + Real.log (3 * (N : ℝ) / δ) / (cascadeSchedule N δ k).2 :=
          ht_succ_pos
        positivity
      refine ⟨hΓ_succ_pos, fun _ => ht_succ_pos, ?_⟩
      change (cascadeSchedule N δ (k + 1)).1 <
        (cascadeSchedule N δ (k + 1)).1 + Real.log (3 * (N : ℝ) / δ) / (cascadeSchedule N δ (k + 1)).2
      have hdiv_pos : 0 < Real.log (3 * (N : ℝ) / δ) / (cascadeSchedule N δ (k + 1)).2 :=
        div_pos hlog_pos hΓ_succ_pos
      linarith
  let Γ : Fin N → ℝ := fun k => (cascadeSchedule N δ k.1).2
  let t_mark : Fin (N + 1) → ℝ := fun j => (cascadeSchedule N δ j.1).1
  have hΓ_pos : ∀ k : Fin N, 0 < Γ k := fun k => (hsched_pos k.1).1
  have ht0 : t_mark 0 = 0 := rfl
  have ht_mono : StrictMono t_mark := by
    have hnat : StrictMono (fun k : ℕ => (cascadeSchedule N δ k).1) :=
      strictMono_nat_of_lt_succ fun k => (hsched_pos k).2.2
    intro a b hab
    exact hnat hab
  have ht_nonneg : ∀ j : Fin (N + 1), 0 ≤ t_mark j := fun j => by
    have := ht_mono.monotone (Fin.zero_le j)
    rwa [ht0] at this
  refine ⟨Γ, t_mark, hΓ_pos, ht0, ht_mono, cascade_ode_matrix_exp_witness hN Γ hΓ_pos, ?_⟩
  intro p hp0 hp_other hp_nonneg hp_sum hd0 hds
  -- Cumulative survival up to stage m: S m t = ∑_{i ≤ m} p i t
  let S : Fin (N + 1) → ℝ → ℝ := fun m t => ∑ i : Fin (N + 1), if i ≤ m then p i t else 0
  have hS_deriv : ∀ (k : Fin N) (t : ℝ),
      HasDerivAt (S k.castSucc) (-(Γ k) * p k.castSucc t) t := by
    intro k t
    -- Induction on k.1 showing the telescoping derivative of S
    have haux : ∀ m : ℕ, (hm : m < N) →
        HasDerivAt (S ⟨m, by omega⟩) (-(Γ ⟨m, hm⟩) * p ⟨m, by omega⟩ t) t := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hSeq : S ⟨0, by omega⟩ = p 0 := by
          ext s
          dsimp [S]
          simp
        rw [hSeq]
        exact hd0 t
      | succ m ih =>
        intro hm
        have hsplit : S ⟨m + 1, by omega⟩ = fun s => S ⟨m, by omega⟩ s + p ⟨m + 1, by omega⟩ s := by
          ext s
          dsimp [S]
          have hpt : ∀ i : Fin (N + 1),
              (if i ≤ ⟨m + 1, by omega⟩ then p i s else 0) =
                (if i ≤ ⟨m, by omega⟩ then p i s else 0) +
                  (if i = ⟨m + 1, by omega⟩ then p i s else 0) := by
            intro i
            by_cases h1 : i.1 ≤ m
            · have h2 : i.1 ≤ m + 1 := by omega
              have hne : i ≠ ⟨m + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [Fin.le_iff_val_le_val, h1, h2, hne]
            · by_cases h2 : i.1 = m + 1
              · have heq : i = ⟨m + 1, by omega⟩ := Fin.ext h2
                simp [Fin.le_iff_val_le_val, heq]
              · have hne : i ≠ ⟨m + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                have hnot : ¬ i.1 ≤ m + 1 := by omega
                simp [Fin.le_iff_val_le_val, h1, hnot, hne]
          simp_rw [hpt, Finset.sum_add_distrib]
          simp
        rw [hsplit]
        have hprev := ih (by omega)
        have hcur := hds ⟨m, by omega⟩ t
        have hcur' : HasDerivAt (p ⟨m + 1, by omega⟩)
            (Γ ⟨m, by omega⟩ * p ⟨m, by omega⟩ t - Γ ⟨m + 1, hm⟩ * p ⟨m + 1, by omega⟩ t) t := by
          simpa [hm] using hcur
        have hadd := hprev.add hcur'
        refine hadd.congr_deriv ?_
        ring
    exact haux k.1 k.2
  -- Key property 1: S k.castSucc is antitone on [0, ∞) and bounded above by 1
  have hS_le_one : ∀ (m : Fin (N + 1)) (t : ℝ), 0 ≤ t → S m t ≤ 1 := by
    intro m t ht
    rw [← hp_sum t ht]
    dsimp [S]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact hp_nonneg t ht i
  have hS_anti : ∀ (k : Fin N), AntitoneOn (S k.castSucc) (Set.Ici 0) := by
    intro k
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hS_deriv k t).continuousAt.continuousWithinAt)
      (fun t _ => (hS_deriv k t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hS_deriv k t).deriv]
    have ht0 : 0 ≤ t := (interior_subset ht)
    have h1 := hΓ_pos k
    have h2 := hp_nonneg t ht0 k.castSucc
    nlinarith
  -- Key property 2: premature leakage `1 - S k.castSucc t ≤ Γ k * t` for all t ≥ 0
  have hS_leak : ∀ (k : Fin N) (t : ℝ), 0 ≤ t → 1 - S k.castSucc t ≤ Γ k * t := by
    intro k t ht
    let g : ℝ → ℝ := fun s => S k.castSucc s + Γ k * s
    have hg_deriv : ∀ s, HasDerivAt g (-(Γ k) * p k.castSucc s + Γ k) s := fun s => by
      have h1 := hS_deriv k s
      have h2 : HasDerivAt (fun x : ℝ => Γ k * x) (Γ k) s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul (Γ k)
      exact h1.add h2
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      rw [(hg_deriv s).deriv]
      have hs0 : 0 ≤ s := interior_subset hs
      have hp_le1 : p k.castSucc s ≤ 1 := by
        rw [← hp_sum s hs0]
        exact Finset.single_le_sum (fun i _ => hp_nonneg s hs0 i) (Finset.mem_univ _)
      have hΓ := hΓ_pos k
      nlinarith
    have hg0 : g 0 = 1 := by
      dsimp [g, S]
      have hsum0 : (∑ i : Fin (N + 1), if i ≤ k.castSucc then p i 0 else 0) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · simp [hp0]
        · intro i _ hi; simp [hp_other i hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    have hge := hg_mono (Set.self_mem_Ici) ht ht
    rw [hg0] at hge
    dsimp [g] at hge
    linarith
  -- Key property 3: incomplete-arrival recursion `S k.castSucc t ≤ (k.1 + 1) * (δ / (3 * N))` for all `t ≥ t_mark k.succ`
  have hS_arrive : ∀ k : Fin N, ∀ t : ℝ, t_mark k.succ ≤ t →
      S k.castSucc t ≤ ((k.1 + 1 : ℕ) : ℝ) * (δ / (3 * (N : ℝ))) := by
    have haux : ∀ m : ℕ, (hm : m < N) → ∀ t : ℝ,
        t_mark ⟨m + 1, by omega⟩ ≤ t →
        S ⟨m, by omega⟩ t ≤ ((m + 1 : ℕ) : ℝ) * (δ / (3 * (N : ℝ))) := by
      intro m
      induction m with
      | zero =>
        intro hm t ht
        -- S 0 t = p 0 t = exp(-Γ 0 * t) ≤ exp(-Γ 0 * t_mark 1) = δ / (3 * N)
        let k0 : Fin N := ⟨0, hm⟩
        have hS0 : S ⟨0, by omega⟩ = p 0 := by
          ext s; dsimp [S]; simp
        let f : ℝ → ℝ := fun s => Real.exp (Γ k0 * s) * p 0 s
        have hf_deriv : ∀ s, HasDerivAt f 0 s := fun s => by
          have hexp : HasDerivAt (fun x => Real.exp (Γ k0 * x)) (Real.exp (Γ k0 * s) * Γ k0) s := by
            simpa [mul_one] using ((hasDerivAt_id s).const_mul (Γ k0)).exp
          have hprod := hexp.mul (hd0 s)
          refine hprod.congr_deriv ?_; ring
        have hf_const : f t = f 0 :=
          is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
            (fun s => (hf_deriv s).deriv) t 0
        have hp_eq : p 0 t = Real.exp (-(Γ k0 * t)) := by
          dsimp [f] at hf_const
          rw [mul_zero, Real.exp_zero, one_mul, hp0] at hf_const
          rw [Real.exp_neg]
          exact eq_inv_of_mul_eq_one_right hf_const
        rw [hS0, hp_eq]
        have ht1_eq : t_mark ⟨1, by omega⟩ = Real.log (3 * (N : ℝ) / δ) / Γ k0 := by
          simp [t_mark, Γ, k0, cascadeSchedule]
        have harg : Real.log (3 * (N : ℝ) / δ) ≤ Γ k0 * t := by
          have hΓ0 := hΓ_pos k0
          have := mul_le_mul_of_nonneg_left ht hΓ0.le
          rw [ht1_eq, mul_div_cancel₀ _ hΓ0.ne'] at this
          exact this
        have hexp_le : Real.exp (-(Γ k0 * t)) ≤ Real.exp (-Real.log (3 * (N : ℝ) / δ)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hval : Real.exp (-Real.log (3 * (N : ℝ) / δ)) = δ / (3 * (N : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        simpa using hexp_le.trans_eq hval
      | succ m ih =>
        intro hm t ht
        let km : Fin N := ⟨m + 1, hm⟩
        let t_prev : ℝ := t_mark ⟨m + 1, by omega⟩
        have ht_prev_le : t_prev ≤ t :=
          (ht_mono (show (⟨m + 1, by omega⟩ : Fin (N + 1)) < ⟨m + 2, by omega⟩ from Nat.lt_succ_self _)).le.trans ht
        have ht_prev_nonneg : 0 ≤ t_prev := ht_nonneg ⟨m + 1, by omega⟩
        -- Bound S_{m+1}(t) using d/ds (e^{Γ_{m+1} s} S_{m+1}(s)) = Γ_{m+1} e^{Γ_{m+1} s} S_m(s)
        -- and S_m(s) ≤ (m + 1) * (δ / (3 N)) for all s ≥ t_prev!
        set B : ℝ := ((m + 1 : ℕ) : ℝ) * (δ / (3 * (N : ℝ)))
        let h : ℝ → ℝ := fun s => Real.exp (Γ km * s) * (S ⟨m + 1, by omega⟩ s - B)
        have hS_split : ∀ s, p ⟨m + 1, by omega⟩ s = S ⟨m + 1, by omega⟩ s - S ⟨m, by omega⟩ s := by
          intro s
          have h1 : S ⟨m + 1, by omega⟩ s = S ⟨m, by omega⟩ s + p ⟨m + 1, by omega⟩ s := by
            dsimp [S]
            have hpt : ∀ i : Fin (N + 1),
                (if i ≤ ⟨m + 1, by omega⟩ then p i s else 0) =
                  (if i ≤ ⟨m, by omega⟩ then p i s else 0) +
                    (if i = ⟨m + 1, by omega⟩ then p i s else 0) := by
              intro i
              by_cases h1 : i.1 ≤ m
              · have h2 : i.1 ≤ m + 1 := by omega
                have hne : i ≠ ⟨m + 1, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [Fin.le_iff_val_le_val, h1, h2, hne]
              · by_cases h2 : i.1 = m + 1
                · have heq : i = ⟨m + 1, by omega⟩ := Fin.ext h2
                  simp [Fin.le_iff_val_le_val, heq]
                · have hne : i ≠ ⟨m + 1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
                  have hnot : ¬ i.1 ≤ m + 1 := by omega
                  simp [Fin.le_iff_val_le_val, h1, hnot, hne]
            simp_rw [hpt, Finset.sum_add_distrib]; simp
          linarith
        have hh_deriv : ∀ s, HasDerivAt h
            (Γ km * Real.exp (Γ km * s) * (S ⟨m, by omega⟩ s - B)) s := fun s => by
          have hexp : HasDerivAt (fun x => Real.exp (Γ km * x)) (Real.exp (Γ km * s) * Γ km) s := by
            simpa [mul_one] using ((hasDerivAt_id s).const_mul (Γ km)).exp
          have hprod := hexp.mul ((hS_deriv km s).sub_const B)
          refine hprod.congr_deriv ?_
          have hSkm : S km.castSucc s = S ⟨m + 1, by omega⟩ s := rfl
          rw [hSkm, show p km.castSucc s = S ⟨m + 1, by omega⟩ s - S ⟨m, by omega⟩ s from hS_split s]
          ring
        have hh_anti : AntitoneOn h (Set.Ici t_prev) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici t_prev)
            (fun s _ => (hh_deriv s).continuousAt.continuousWithinAt)
            (fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt) ?_
          intro s hs
          rw [(hh_deriv s).deriv]
          have hs_ge : t_prev ≤ s := interior_subset hs
          have hSm_le : S ⟨m, by omega⟩ s ≤ B := ih (by omega) s hs_ge
          have hΓm := hΓ_pos km
          have hexp_pos := Real.exp_pos (Γ km * s)
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hΓm.le hexp_pos.le) (sub_nonpos.mpr hSm_le)
        have hh_le : h t ≤ h t_prev := hh_anti Set.self_mem_Ici ht_prev_le ht_prev_le
        have hS_prev_le : S ⟨m + 1, by omega⟩ t_prev ≤ 1 := hS_le_one _ t_prev ht_prev_nonneg
        have hB_nonneg : 0 ≤ B := by positivity
        have hdiff_le : S ⟨m + 1, by omega⟩ t - B ≤ Real.exp (-(Γ km * (t - t_prev))) := by
          dsimp [h] at hh_le
          have hexp_t := Real.exp_pos (Γ km * t)
          have h1 : Real.exp (Γ km * t) * (S ⟨m + 1, by omega⟩ t - B) ≤
              Real.exp (Γ km * t_prev) * 1 := by
            have hle1 : S ⟨m + 1, by omega⟩ t_prev - B ≤ 1 := by linarith
            exact hh_le.trans (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le)
          rw [mul_one] at h1
          have hdiv : S ⟨m + 1, by omega⟩ t - B ≤
              Real.exp (Γ km * t_prev) / Real.exp (Γ km * t) :=
            (le_div_iff₀ hexp_t).mpr (by linarith)
          have hexp_eq : Real.exp (Γ km * t_prev) / Real.exp (Γ km * t) =
              Real.exp (-(Γ km * (t - t_prev))) := by
            rw [← Real.exp_sub]; congr 1; ring
          rwa [hexp_eq] at hdiv
        have hstep_gap : t_mark ⟨m + 2, by omega⟩ - t_prev = Real.log (3 * (N : ℝ) / δ) / Γ km := by
          dsimp [t_prev, t_mark, Γ, km, cascadeSchedule]
          ring
        have hgap_le : Real.log (3 * (N : ℝ) / δ) ≤ Γ km * (t - t_prev) := by
          have hΓm := hΓ_pos km
          have hsub : t_mark ⟨m + 2, by omega⟩ - t_prev ≤ t - t_prev := by linarith
          have := mul_le_mul_of_nonneg_left hsub hΓm.le
          rwa [hstep_gap, mul_div_cancel₀ _ hΓm.ne'] at this
        have hexp_bound : Real.exp (-(Γ km * (t - t_prev))) ≤ δ / (3 * (N : ℝ)) := by
          calc Real.exp (-(Γ km * (t - t_prev)))
              ≤ Real.exp (-Real.log (3 * (N : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
            _ = δ / (3 * (N : ℝ)) := by
                rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
        have hfinal : S ⟨m + 1, by omega⟩ t ≤ B + δ / (3 * (N : ℝ)) := by linarith
        convert hfinal using 1
        dsimp [B]; push_cast; ring
    intro k t ht
    exact haux k.1 k.2 t ht
  -- Now finish both parts of the theorem!
  have hterm : ∀ t : ℝ, t_mark (Fin.last N) ≤ t →
      1 - p (Fin.last N) t ≤ (1 / 3 : ℝ) * ε_acc ^ 2 ∧
      1 - p (Fin.last N) t ≤ ε_acc ^ 2 := by
    intro t ht
    have ht0' : 0 ≤ t := (ht_nonneg (Fin.last N)).trans ht
    have hp_eq : 1 - p (Fin.last N) t = S ⟨N - 1, by omega⟩ t := by
      have hsum := hp_sum t ht0'
      rw [Fin.sum_univ_castSucc] at hsum
      have hS_eq : S ⟨N - 1, by omega⟩ t = ∑ i : Fin N, p i.castSucc t := by
        dsimp [S]
        rw [Fin.sum_univ_castSucc]
        have hlast_not : ¬ (Fin.last N ≤ (⟨N - 1, by omega⟩ : Fin (N + 1))) := by
          simp only [Fin.le_iff_val_le_val, Fin.val_last]; omega
        rw [if_neg hlast_not, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle : i.castSucc ≤ (⟨N - 1, by omega⟩ : Fin (N + 1)) := by
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega
        rw [if_pos hle]
      linarith
    rw [hp_eq]
    have hidx : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    have hbound := hS_arrive ⟨N - 1, by omega⟩ t (by rwa [hidx])
    have hcast : ((N - 1 + 1 : ℕ) : ℝ) * (δ / (3 * (N : ℝ))) = (1 / 3 : ℝ) * δ := by
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hnat : N - 1 + 1 = N := by omega
      rw [hnat]
      field_simp [hNne]
    rw [hcast] at hbound
    exact ⟨hbound, by dsimp [δ] at hbound ⊢; linarith [hδ_pos]⟩
  refine ⟨?_, hterm⟩
  intro j hj1
  by_cases hlast : j.1 = N
  · have hjeq : j = Fin.last N := Fin.ext hlast
    subst hjeq
    have h := hterm (t_mark (Fin.last N)) le_rfl
    exact ⟨by linarith [h.1, sq_nonneg ε_acc], h.2⟩
  · have hjlt : j.1 < N := by omega
    let kj : Fin N := ⟨j.1, hjlt⟩
    let kprev : Fin N := ⟨j.1 - 1, by omega⟩
    have hp_decomp : 1 - p j (t_mark j) =
        S kprev.castSucc (t_mark j) + (1 - S kj.castSucc (t_mark j)) := by
      have hsplit : S kj.castSucc (t_mark j) = S kprev.castSucc (t_mark j) + p j (t_mark j) := by
        dsimp [S]
        have hpt : ∀ i : Fin (N + 1),
            (if i ≤ kj.castSucc then p i (t_mark j) else 0) =
              (if i ≤ kprev.castSucc then p i (t_mark j) else 0) +
                (if i = j then p i (t_mark j) else 0) := by
          intro i
          by_cases h1 : i.1 ≤ j.1 - 1
          · have h2 : i.1 ≤ j.1 := by omega
            have hne : i ≠ j := fun h => by subst h; omega
            simp [Fin.le_iff_val_le_val, kj, kprev, h1, h2, hne]
          · by_cases h2 : i.1 = j.1
            · have heq : i = j := Fin.ext h2
              subst heq
              have hnot : ¬ (i.1 ≤ i.1 - 1) := by omega
              simp [Fin.le_iff_val_le_val, kj, kprev, hnot]
            · have hne : i ≠ j := fun h => h2 (congrArg Fin.val h)
              have hnot : ¬ i.1 ≤ j.1 := by omega
              simp [Fin.le_iff_val_le_val, kj, kprev, h1, hnot, hne]
        simp_rw [hpt, Finset.sum_add_distrib]; simp
      linarith
    rw [hp_decomp]
    have hidx_prev : kprev.succ = j := by
      ext; simp only [kprev, Fin.val_succ]; omega
    have harr := hS_arrive kprev (t_mark j) (by rw [hidx_prev])
    have harr_le : S kprev.castSucc (t_mark j) ≤ (1 / 3 : ℝ) * δ := by
      refine harr.trans ?_
      have hk_le : ((kprev.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show kprev.1 + 1 ≤ N by omega)
      have hNne : (N : ℝ) ≠ 0 := by positivity
      calc ((kprev.1 + 1 : ℕ) : ℝ) * (δ / (3 * (N : ℝ)))
          ≤ (N : ℝ) * (δ / (3 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hk_le (by positivity)
        _ = (1 / 3 : ℝ) * δ := by field_simp [hNne]
    have hleak := hS_leak kj (t_mark j) (ht_nonneg j)
    have hprod_eq : Γ kj * t_mark j = (1 / 3 : ℝ) * δ := by
      have htpos : 0 < t_mark j := (hsched_pos j.1).2.1 hj1
      have hΓ_def : Γ kj = δ / (3 * t_mark j) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0) with ⟨m, hm⟩
        change (cascadeSchedule N δ j.1).2 = δ / (3 * (cascadeSchedule N δ j.1).1)
        rw [hm]
        rfl
      rw [hΓ_def]
      field_simp [htpos.ne']
    rw [hprod_eq] at hleak
    exact ⟨by dsimp [δ] at harr_le hleak ⊢; linarith,
      by dsimp [δ] at harr_le hleak ⊢; linarith [hδ_pos]⟩

/-! ### Part (iii): Orthogonal-Stage Purity, Bin-Margin Invariance, & Quadratic Flagged Half-Diamond -/

/-- Block-diagonal radiation density across orthogonal progress/photon-number stages `j : J`,
where within stage `j` the pure multifrequency photon wavepacket `φ j` is input-independent
and `ρ j` is the original cut-`j` polarization density. -/
def blockStageRadiationDensity {J W P : Type*} [Fintype J] [DecidableEq J]
    [Fintype W] [Fintype P]
    (p : J → ℝ) (φ : J → W → ℂ) (ρ : J → Matrix P P ℂ) :
    Matrix (J × (W × P)) (J × (W × P)) ℂ :=
  Matrix.of fun ⟨j1, w1, a1⟩ ⟨j2, w2, a2⟩ =>
    if j1 = j2 then (p j1 : ℂ) * (φ j1 w1 * star (φ j1 w2)) * ρ j1 a1 a2 else 0

/-- Theorem 6 (`prop:emission` (iii), exact orthogonal-stage radiation purity identity):
for ANY stage weights `p : J → ℝ`, ANY normalized pure multifrequency photon states
`∑ w, ‖φ j w‖^2 = 1`, and ANY polarization matrices `ρ j`,
`Tr(ρ_rad^2) = ∑ j, (p j)^2 * Tr((ρ j)^2)`. -/
theorem orthogonal_stage_radiation_purity_identity {J W P : Type*}
    [Fintype J] [DecidableEq J] [Fintype W] [Fintype P]
    (p : J → ℝ) (φ : J → W → ℂ) (hφ : ∀ j, (∑ w : W, star (φ j w) * φ j w) = 1)
    (ρ : J → Matrix P P ℂ) :
    let ρ_rad := blockStageRadiationDensity p φ ρ
    (ρ_rad * ρ_rad).trace = ∑ j : J, ((p j : ℂ) ^ 2) * (ρ j * ρ j).trace := by
  intro ρ_rad
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have hdiag : ∀ w a,
      (ρ_rad * ρ_rad) (j, w, a) (j, w, a) =
        ((p j : ℂ) ^ 2) * (φ j w * star (φ j w)) * (ρ j * ρ j) a a := by
    intro w a
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsingle : ∀ j' : J,
        (∑ x : W × P, ρ_rad (j, w, a) (j', x) * ρ_rad (j', x) (j, w, a)) =
          if j' = j then
            ∑ w' : W, ∑ a' : P,
              ((p j : ℂ) * (φ j w * star (φ j w')) * ρ j a a') *
                ((p j : ℂ) * (φ j w' * star (φ j w)) * ρ j a' a)
          else 0 := by
      intro j'
      by_cases hjj' : j' = j
      · subst hjj'
        rw [if_pos rfl, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun a' _ => ?_
        simp [ρ_rad, blockStageRadiationDensity]
      · rw [if_neg hjj']
        have hne : j ≠ j' := Ne.symm hjj'
        refine Finset.sum_eq_zero fun ⟨w', a'⟩ _ => ?_
        simp [ρ_rad, blockStageRadiationDensity, hne]
    simp_rw [hsingle]
    rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    calc ∑ w' : W, ∑ a' : P,
          ((p j : ℂ) * (φ j w * star (φ j w')) * ρ j a a') *
            ((p j : ℂ) * (φ j w' * star (φ j w)) * ρ j a' a)
        = (p j : ℂ) ^ 2 * (φ j w * star (φ j w)) *
            (∑ w' : W, star (φ j w') * φ j w') *
            (∑ a' : P, ρ j a a' * ρ j a' a) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun w' _ => ?_
            ring
      _ = (p j : ℂ) ^ 2 * (φ j w * star (φ j w)) * (ρ j * ρ j) a a := by
            rw [hφ j, mul_one, Matrix.mul_apply]
  simp_rw [hdiag]
  calc ∑ w : W, ∑ a : P, (p j : ℂ) ^ 2 * (φ j w * star (φ j w)) * (ρ j * ρ j) a a
      = (p j : ℂ) ^ 2 * (∑ w : W, star (φ j w) * φ j w) * (∑ a : P, (ρ j * ρ j) a a) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          ring
    _ = (p j : ℂ) ^ 2 * (ρ j * ρ j).trace := by
          rw [hφ j, mul_one]; rfl

/-- Theorem 7 (`prop:emission` (iii), Pythagorean stage-error floor & exact purity shift bounds):
1. **Pythagorean quadratic probability floor:** On ANY inner-product space `E`, if unit vector
   `Ψ_target` lies in the range of an orthogonal projection `P_k` (`P_k Ψ_target = Ψ_target`,
   `P_k` idempotent & self-adjoint, `‖Ψ‖ = 1`), and `‖Ψ - Ψ_target‖ ≤ ε_acc`, then
   `1 - ‖P_k Ψ‖^2 ≤ ε_acc^2`.
2. **Exact purity fall/rise bounds:** For ANY stage probabilities `p : J → ℝ` (`p_j ≥ 0`, `∑ p_j = 1`),
   ANY stage purities `q : J → ℝ` (`0 ≤ q_j ≤ 1`), and ANY target stage `k : J` with
   `1 - p k ≤ ε_acc^2`:
   - `q k - (1 - (p k)^2) ≤ ∑ j, (p j)^2 * q j` with `1 - (p k)^2 ≤ 2 * ε_acc^2`;
   - `∑ j, (p j)^2 * q j ≤ q k + (1 - p k)^2` with `(1 - p k)^2 ≤ ε_acc^4`. -/
theorem stage_amplitude_error_to_purity_bounds :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
       (P_k : E →L[ℂ] E) (Ψ Ψ_target : E) (ε_acc : ℝ),
      (∀ x, P_k (P_k x) = P_k x) →
      (∀ x y, inner ℂ (P_k x) y = inner ℂ x (P_k y)) →
      P_k Ψ_target = Ψ_target →
      ‖Ψ‖ = 1 →
      ‖Ψ - Ψ_target‖ ≤ ε_acc →
      1 - ‖P_k Ψ‖ ^ 2 ≤ ε_acc ^ 2) ∧
    (∀ {J : Type*} [Fintype J] [DecidableEq J]
       (p q : J → ℝ) (k : J) (ε_acc : ℝ),
      (∀ j, 0 ≤ p j) →
      (∑ j, p j) = 1 →
      (∀ j, 0 ≤ q j ∧ q j ≤ 1) →
      1 - p k ≤ ε_acc ^ 2 →
      q k - (1 - (p k) ^ 2) ≤ (∑ j, (p j) ^ 2 * q j) ∧
      1 - (p k) ^ 2 ≤ 2 * ε_acc ^ 2 ∧
      (∑ j, (p j) ^ 2 * q j) ≤ q k + (1 - p k) ^ 2 ∧
      (1 - p k) ^ 2 ≤ ε_acc ^ 4) := by
  refine ⟨?_, ?_⟩
  · intro E _ _ P_k Ψ Ψ_target ε_acc hidem hself hfix hnorm hdist
    -- Pythagoras: ‖Ψ‖^2 = ‖P_k Ψ‖^2 + ‖Ψ - P_k Ψ‖^2
    have horth : inner ℂ (P_k Ψ) (Ψ - P_k Ψ) = 0 := by
      rw [inner_sub_right, ← hself (P_k Ψ) Ψ, hidem Ψ, sub_self]
    have hpyth : ‖P_k Ψ‖ ^ 2 + ‖Ψ - P_k Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P_k Ψ) (Ψ - P_k Ψ) horth
      rw [add_sub_cancel] at h
      linarith
    -- (1 - P_k)(Ψ - Ψ_target) = Ψ - P_k Ψ, and ‖(1 - P_k) v‖ ≤ ‖v‖
    have hres_eq : (Ψ - Ψ_target) - P_k (Ψ - Ψ_target) = Ψ - P_k Ψ := by
      rw [map_sub, hfix]; abel
    have horth2 : inner ℂ (P_k (Ψ - Ψ_target)) ((Ψ - Ψ_target) - P_k (Ψ - Ψ_target)) = 0 := by
      rw [inner_sub_right, ← hself (P_k (Ψ - Ψ_target)) (Ψ - Ψ_target), hidem, sub_self]
    have hpyth2 : ‖P_k (Ψ - Ψ_target)‖ ^ 2 + ‖Ψ - P_k Ψ‖ ^ 2 = ‖Ψ - Ψ_target‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (P_k (Ψ - Ψ_target)) ((Ψ - Ψ_target) - P_k (Ψ - Ψ_target)) horth2
      rw [add_sub_cancel, hres_eq] at h
      linarith
    have hle : ‖Ψ - P_k Ψ‖ ^ 2 ≤ ‖Ψ - Ψ_target‖ ^ 2 := by linarith [sq_nonneg ‖P_k (Ψ - Ψ_target)‖]
    have hε_nonneg : 0 ≤ ε_acc := (norm_nonneg _).trans hdist
    have hsq : ‖Ψ - Ψ_target‖ ^ 2 ≤ ε_acc ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [hnorm, one_pow] at hpyth
    linarith
  · intro J _ _ p q k ε_acc hp_nonneg hp_sum hq h1p
    have hpk_le : p k ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun j _ => hp_nonneg j) (Finset.mem_univ k)
    have hpk_nonneg : 0 ≤ p k := hp_nonneg k
    have hlow : q k - (1 - (p k) ^ 2) ≤ ∑ j, (p j) ^ 2 * q j := by
      have hsingle : (p k) ^ 2 * q k ≤ ∑ j, (p j) ^ 2 * q j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (hq j).1) (Finset.mem_univ k)
      have hq_le1 : q k ≤ 1 := (hq k).2
      have h1pk2 : 0 ≤ 1 - (p k) ^ 2 := by nlinarith
      nlinarith
    have hfall : 1 - (p k) ^ 2 ≤ 2 * ε_acc ^ 2 := by
      have : 1 - (p k) ^ 2 = (1 - p k) * (1 + p k) := by ring
      nlinarith
    have hsum_erase : (∑ j ∈ Finset.univ.erase k, p j) = 1 - p k := by
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
      linarith
    have hsq_sum_le : (∑ j ∈ Finset.univ.erase k, (p j) ^ 2) ≤ (1 - p k) ^ 2 := by
      rw [← hsum_erase]
      have hle : ∀ s : Finset J, (∀ j ∈ s, 0 ≤ p j) →
          (∑ j ∈ s, (p j) ^ 2) ≤ (∑ j ∈ s, p j) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have ha0 : 0 ≤ p a := hs a (Finset.mem_insert_self a s)
          have hs0 : 0 ≤ ∑ j ∈ s, p j :=
            Finset.sum_nonneg fun j hj => hs j (Finset.mem_insert_of_mem hj)
          have hih := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
          nlinarith
      exact hle _ fun j _ => hp_nonneg j
    have hhigh : (∑ j, (p j) ^ 2 * q j) ≤ q k + (1 - p k) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h1 : (p k) ^ 2 * q k ≤ q k := by
        have : (p k) ^ 2 ≤ 1 := by nlinarith
        nlinarith [(hq k).1]
      have h2 : (∑ j ∈ Finset.univ.erase k, (p j) ^ 2 * q j) ≤
          ∑ j ∈ Finset.univ.erase k, (p j) ^ 2 :=
        Finset.sum_le_sum fun j _ => by nlinarith [(hq j).2, sq_nonneg (p j)]
      linarith
    have hrise : (1 - p k) ^ 2 ≤ ε_acc ^ 4 := by
      have h0 : 0 ≤ 1 - p k := by linarith
      calc (1 - p k) ^ 2 ≤ (ε_acc ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1p 2
        _ = ε_acc ^ 4 := by ring
    exact ⟨hlow, hfall, hhigh, hrise⟩

/-- Theorem 8 (`prop:emission` (iii), multi-mark certified bin-margin invariance of full joint path
laws, conditioning denominators, and conditional transition rows):
for ANY finite set of emission marks `Mark` and ANY finite prior `μ` on histories `W`, if
`ε_acc ∈ [0, 1]` satisfies `2 * ε_acc^2 < margin w m` at every supported `(w, m)`, then the
autonomous purity `q_auto w m` lands in the exact same bin as `q_orig w m` simultaneously at every
mark `m`, hence:
1. every full multi-mark joint trajectory probability is identically unchanged;
2. for every conditioning mark `m_cond` and next mark `m_next`, the autonomous conditioning
   denominator equals the original conditioning denominator (`denom_auto = denom_orig`), AND the
   two-mark conditional transition row `P_auto(Y_{m_next} = a_next | Y_{m_cond} = a_cond)` equals
   `P_orig(Y_{m_next} = a_next | Y_{m_cond} = a_cond)` identically. -/
theorem bin_margin_invariance_joint_laws {W Mark α : Type*} [Fintype W] [Fintype Mark]
    [DecidableEq Mark] [DecidableEq α]
    (bin : ℝ → α) (μ : W → ℝ) (q_orig q_auto : W → Mark → ℝ) (margin : W → Mark → ℝ)
    (ε_acc : ℝ) (hε0 : 0 ≤ ε_acc) (hε1 : ε_acc ≤ 1)
    (hcert : ∀ w, μ w ≠ 0 → ∀ m : Mark, ∀ x : ℝ, |x - q_orig w m| < margin w m →
      bin x = bin (q_orig w m))
    (hshift : ∀ w, μ w ≠ 0 → ∀ m : Mark,
      q_orig w m - 2 * ε_acc ^ 2 ≤ q_auto w m ∧ q_auto w m ≤ q_orig w m + ε_acc ^ 4)
    (hgap : ∀ w, μ w ≠ 0 → ∀ m : Mark, 2 * ε_acc ^ 2 < margin w m) :
    (∀ w, μ w ≠ 0 → ∀ m : Mark, bin (q_auto w m) = bin (q_orig w m)) ∧
    (∀ a : Mark → α,
      (∑ w : W, if (fun m => bin (q_auto w m)) = a then μ w else 0) =
        ∑ w : W, if (fun m => bin (q_orig w m)) = a then μ w else 0) ∧
    (∀ (m_cond m_next : Mark) (a_cond a_next : α),
      let denom_auto := ∑ w : W, if bin (q_auto w m_cond) = a_cond then μ w else 0
      let denom_orig := ∑ w : W, if bin (q_orig w m_cond) = a_cond then μ w else 0
      denom_auto = denom_orig ∧
      (∑ w : W, if bin (q_auto w m_next) = a_next ∧ bin (q_auto w m_cond) = a_cond then μ w else 0) /
          denom_auto =
        (∑ w : W, if bin (q_orig w m_next) = a_next ∧ bin (q_orig w m_cond) = a_cond then μ w else 0) /
          denom_orig) := by
  have hbin : ∀ w, μ w ≠ 0 → ∀ m : Mark, bin (q_auto w m) = bin (q_orig w m) := by
    intro w hw m
    refine hcert w hw m (q_auto w m) ?_
    have ⟨hlo, hhi⟩ := hshift w hw m
    have hm := hgap w hw m
    have h4 : ε_acc ^ 4 ≤ 2 * ε_acc ^ 2 := by
      have : ε_acc ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε_acc]
    rw [abs_lt]
    constructor <;> linarith
  have hjoint : ∀ a : Mark → α,
      (∑ w : W, if (fun m => bin (q_auto w m)) = a then μ w else 0) =
        ∑ w : W, if (fun m => bin (q_orig w m)) = a then μ w else 0 := by
    intro a
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : μ w = 0
    · simp [hw]
    · have hfun : (fun m => bin (q_auto w m)) = (fun m => bin (q_orig w m)) :=
        funext fun m => hbin w hw m
      rw [hfun]
  refine ⟨hbin, hjoint, fun m_cond m_next a_cond a_next => ?_⟩
  have hdenom :
      (∑ w : W, if bin (q_auto w m_cond) = a_cond then μ w else 0) =
        ∑ w : W, if bin (q_orig w m_cond) = a_cond then μ w else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : μ w = 0
    · simp [hw]
    · rw [hbin w hw m_cond]
  have hnum :
      (∑ w : W, if bin (q_auto w m_next) = a_next ∧ bin (q_auto w m_cond) = a_cond then μ w else 0) =
        ∑ w : W, if bin (q_orig w m_next) = a_next ∧ bin (q_orig w m_cond) = a_cond then μ w else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : μ w = 0
    · simp [hw]
    · rw [hbin w hw m_next, hbin w hw m_cond]
  exact ⟨hdenom, by rw [hnum, hdenom]⟩

/-- Coordinate norm bound `‖v i‖ ≤ ‖v‖` on `EuclideanSpace ℂ I`. -/
private theorem l2_coord_norm_le {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) (i : I) :
    ‖v i‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le (p := 2) v i

/-- Matrix entry norm bounded by L2 operator norm (`‖A i j‖ ≤ ‖A‖`). -/
private theorem matrix_entry_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : CMatrix I I) (i j : I) : ‖A i j‖ ≤ ‖A‖ := by
  let e := EuclideanSpace.single j (1 : ℂ)
  have h := (PiLp.norm_apply_le (p := 2) ((EuclideanSpace.equiv I ℂ).symm (A *ᵥ e)) i).trans
    (A.l2_opNorm_mulVec e)
  simpa [e, EuclideanSpace.norm_single, EuclideanSpace.single_apply, Matrix.mulVec,
    dotProduct, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using h

/-- Zero matrix has zero trace norm. -/
private theorem traceNorm_zero_eq {I : Type*} [Fintype I] [DecidableEq I] :
    traceNorm (0 : CMatrix I I) = 0 := by
  apply le_antisymm _ (traceNorm_nonneg_all 0)
  obtain ⟨T, _, hT_att⟩ := traceNorm_attained (0 : CMatrix I I)
  rw [← hT_att, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Trace norm scales homogeneously under real scalars `c • X` (`c : ℝ`). -/
private theorem traceNorm_real_smul_le {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (X : CMatrix I I) :
    traceNorm ((r : ℂ) • X) ≤ |r| * traceNorm X := by
  obtain ⟨T, hT, hT_att⟩ := traceNorm_attained ((r : ℂ) • X)
  rw [← hT_att, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left
      ((trace_pair_le_traceNorm T X).trans (mul_le_of_le_one_left (traceNorm_nonneg_all X) hT)) hr
  · push_neg at hr
    rw [abs_of_neg hr]
    have hneg : ‖-T‖ ≤ 1 := by simpa [norm_neg] using hT
    have h1 : (Matrix.trace ((-T) * X)).re ≤ traceNorm X :=
      (trace_pair_le_traceNorm (-T) X).trans (mul_le_of_le_one_left (traceNorm_nonneg_all X) hneg)
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re] at h1
    have h2 : (-r) * (-(Matrix.trace (T * X)).re) ≤ (-r) * traceNorm X :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith

/-- Matrix unit `|a⟩⟨b|` on `C`. -/
def stdUnit {C : Type*} [DecidableEq C] (a b : C) : Matrix C C ℂ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

/-- Flag projector `|f⟩⟨f|` on the binary success/failure flag register `Fin 2`. -/
def flagProj (f : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  stdUnit f f

/-- Theorem 9 (`prop:emission` (iii), exact quadratic flagged terminal half-diamond bound `≤ ε_acc^2`):
for ANY finite logical/polarization input `D_in`, ANY finite external reference `R` (covering
`Ref_D × E_F`), ANY input-independent success probability `p_succ ∈ [0, 1]` with
`1 - p_succ ≤ ε_acc^2`, and ANY CPTP failure channel `Λ_fail : KrausFamily D_in D_in K_fail`:
the flagged terminal channel
`Φ_actual(X) = p_succ (|0⟩⟨0| ⊗ X) + (1 - p_succ) (|1⟩⟨1| ⊗ (Λ_fail ⊗ id_R)(X))`
differs from the ideal flagged channel `Φ_ideal(X) = |0⟩⟨0| ⊗ X` in arbitrary-reference half-trace
norm (hence half-diamond norm) by at most `(1 - p_succ) * traceNorm X ≤ ε_acc^2 * traceNorm X`. -/
theorem flagged_terminal_channel_half_diamond_bound
    {D_in R K_fail : Type*} [Fintype D_in] [DecidableEq D_in]
    [Fintype R] [DecidableEq R] [Fintype K_fail] [DecidableEq K_fail]
    (p_succ ε_acc : ℝ) (_hp0 : 0 ≤ p_succ) (hp1 : p_succ ≤ 1) (hsucc : 1 - p_succ ≤ ε_acc ^ 2)
    (Λ_fail : KrausFamily D_in D_in K_fail) (X : Matrix (R × D_in) (R × D_in) ℂ) :
    let Φ_ideal : Matrix (Fin 2 × (R × D_in)) (Fin 2 × (R × D_in)) ℂ := flagProj 0 ⊗ₖ X
    let Φ_actual : Matrix (Fin 2 × (R × D_in)) (Fin 2 × (R × D_in)) ℂ :=
      (p_succ : ℂ) • (flagProj 0 ⊗ₖ X) +
        ((1 - p_succ : ℝ) : ℂ) • (flagProj 1 ⊗ₖ krausMap (Λ_fail.withReference R).op X)
    (1 / 2 : ℝ) * traceNorm (Φ_actual - Φ_ideal) ≤ (1 - p_succ) * traceNorm X ∧
    (1 / 2 : ℝ) * traceNorm (Φ_actual - Φ_ideal) ≤ ε_acc ^ 2 * traceNorm X := by
  intro Φ_ideal Φ_actual
  have hdiff : Φ_actual - Φ_ideal =
      ((1 - p_succ : ℝ) : ℂ) • (flagProj 1 ⊗ₖ krausMap (Λ_fail.withReference R).op X) +
      ((-(1 - p_succ) : ℝ) : ℂ) • (flagProj 0 ⊗ₖ X) := by
    dsimp [Φ_actual, Φ_ideal]
    ext ⟨f1, r1, d1⟩ ⟨f2, r2, d2⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hflag_tn : ∀ f : Fin 2, traceNorm (flagProj f) ≤ 1 := by
    intro f
    obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (flagProj f)
    rw [← hT_att]
    have htr : Matrix.trace (T * flagProj f) = T f f := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, flagProj, stdUnit, Matrix.of_apply]
      have hinner : ∀ i : Fin 2, (∑ j : Fin 2, T i j * (if j = f ∧ i = f then (1 : ℂ) else 0)) =
          if i = f then T f f else 0 := by
        intro i
        by_cases hif : i = f
        · subst hif
          rw [if_pos rfl, Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hif]
          exact Finset.sum_eq_zero fun j _ => by simp [hif]
      simp_rw [hinner]
      simp
    rw [htr]
    exact (Complex.re_le_norm (T f f)).trans ((matrix_entry_norm_le T f f).trans hT)
  have hΛ_contr : traceNorm (krausMap (Λ_fail.withReference R).op X) ≤ traceNorm X := by
    have hGram : (∑ k, ((Λ_fail.withReference R).op k)ᴴ * (Λ_fail.withReference R).op k) ≤
        (1 : ℝ) • (1 : Matrix (R × D_in) (R × D_in) ℂ) := by
      rw [(Λ_fail.withReference R).complete, one_smul]
    simpa [one_mul] using bohr_rectangular_kraus_trace_norm_bound
      (Λ_fail.withReference R).op (by norm_num : (0 : ℝ) ≤ 1) hGram X
  have h1p_nonneg : 0 ≤ 1 - p_succ := sub_nonneg.mpr hp1
  have htn : traceNorm (Φ_actual - Φ_ideal) ≤ 2 * (1 - p_succ) * traceNorm X := by
    rw [hdiff]
    refine (traceNorm_add_le _ _).trans ?_
    have hterm1 := traceNorm_real_smul_le (1 - p_succ)
      (flagProj 1 ⊗ₖ krausMap (Λ_fail.withReference R).op X)
    have hterm2 := traceNorm_real_smul_le (-(1 - p_succ)) (flagProj 0 ⊗ₖ X)
    rw [abs_of_nonneg h1p_nonneg] at hterm1
    rw [abs_neg, abs_of_nonneg h1p_nonneg] at hterm2
    have hk1 : traceNorm (flagProj 1 ⊗ₖ krausMap (Λ_fail.withReference R).op X) ≤ traceNorm X :=
      (SixBirdsBH.Access.ThermalHeatAlignedBranch.thermal_traceNorm_kronecker_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hflag_tn 1) (traceNorm_nonneg_all _)).trans
          (by simpa using hΛ_contr))
    have hk0 : traceNorm (flagProj 0 ⊗ₖ X) ≤ traceNorm X :=
      (SixBirdsBH.Access.ThermalHeatAlignedBranch.thermal_traceNorm_kronecker_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hflag_tn 0) (traceNorm_nonneg_all _)).trans
          (by simp))
    nlinarith
  have hhalf : (1 / 2 : ℝ) * traceNorm (Φ_actual - Φ_ideal) ≤ (1 - p_succ) * traceNorm X := by
    linarith
  exact ⟨hhalf, hhalf.trans (mul_le_mul_of_nonneg_right hsucc (traceNorm_nonneg_all X))⟩

/-! ### Part (iv): Pauli–Fierz Spectator Invariance & Finite-Code Strong→Norm Channel Transfer -/

/-- Theorem 10 (`prop:emission` (iv), uncoupled spectator-reservoir dynamics invariance):
for ANY physical Hamiltonian `H_phys` on `Phys`, ANY uncoupled spectator Hamiltonian `H_spec` on
`Spec` with invariant vacuum `vac : Spec → ℂ` (`H_spec *ᵥ vac = 0`, `∑ s, ‖vac s‖^2 = 1`),
ANY finite external reference `R`, and ALL `t : ℝ`:
1. The extended unitary `exp(-i t (H_phys ⊗ 1 + 1 ⊗ H_spec))` equals
   `exp(-i t H_phys) ⊗ exp(-i t H_spec)`.
2. `exp(-i t H_spec) *ᵥ vac = vac`, so on `Phys × Spec` the spectator stays in `vac` and the
   physical evolution is identically unchanged.
3. With arbitrary retained reference `R`, tracing out `Spec` from the evolved joint state returns
   the exact physical evolved state `(1_R ⊗ exp(-i t H_phys)) ρ (1_R ⊗ exp(-i t H_phys))ᴴ`. -/
theorem spectator_reservoir_dynamics_invariance
    {Phys Spec R : Type*} [Fintype Phys] [DecidableEq Phys]
    [Fintype Spec] [DecidableEq Spec] [Fintype R] [DecidableEq R]
    (H_phys : Matrix Phys Phys ℂ) (H_spec : Matrix Spec Spec ℂ)
    (vac : Spec → ℂ) (hvac : H_spec *ᵥ vac = 0) (hvac_norm : (∑ s : Spec, vac s * star (vac s)) = 1) :
    let H_ext : Matrix (Phys × Spec) (Phys × Spec) ℂ :=
      H_phys ⊗ₖ (1 : Matrix Spec Spec ℂ) + (1 : Matrix Phys Phys ℂ) ⊗ₖ H_spec
    let U_ext (t : ℝ) := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_ext)
    let U_phys (t : ℝ) := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_phys)
    let U_spec (t : ℝ) := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_spec)
    (∀ t : ℝ, U_ext t = U_phys t ⊗ₖ U_spec t) ∧
    (∀ t : ℝ, U_spec t *ᵥ vac = vac) ∧
    (∀ (t : ℝ) (ψ : R × Phys → ℂ) (r1 r2 : R) (p1 p2 : Phys),
      let ψ_ext : (R × Phys) × Spec → ℂ := fun ⟨⟨r, p⟩, s⟩ => ψ (r, p) * vac s
      let ψ_ev : R × (Phys × Spec) → ℂ :=
        ((1 : Matrix R R ℂ) ⊗ₖ U_ext t) *ᵥ (fun ⟨r, p, s⟩ => ψ_ext ((r, p), s))
      let ψ_ph : R × Phys → ℂ := ((1 : Matrix R R ℂ) ⊗ₖ U_phys t) *ᵥ ψ
      (∑ s : Spec, ψ_ev (r1, p1, s) * star (ψ_ev (r2, p2, s))) =
        ψ_ph (r1, p1) * star (ψ_ph (r2, p2))) := by
  intro H_ext U_ext U_phys U_spec
  letI : NormedAlgebra ℚ (Matrix (Phys × Spec) (Phys × Spec) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hpow_left : ∀ (n : ℕ) (A : Matrix Phys Phys ℂ),
      (A ⊗ₖ (1 : Matrix Spec Spec ℂ)) ^ n = (A ^ n) ⊗ₖ (1 : Matrix Spec Spec ℂ) := by
    intro n A; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hpow_right : ∀ (n : ℕ) (B : Matrix Spec Spec ℂ),
      ((1 : Matrix Phys Phys ℂ) ⊗ₖ B) ^ n = (1 : Matrix Phys Phys ℂ) ⊗ₖ (B ^ n) := by
    intro n B; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hexp_left : ∀ A : Matrix Phys Phys ℂ,
      NormedSpace.exp (A ⊗ₖ (1 : Matrix Spec Spec ℂ)) =
        NormedSpace.exp A ⊗ₖ (1 : Matrix Spec Spec ℂ) := by
    intro A
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    let ΦLin : Matrix Phys Phys ℂ →ₗ[ℂ] Matrix (Phys × Spec) (Phys × Spec) ℂ :=
      { toFun := fun M => M ⊗ₖ (1 : Matrix Spec Spec ℂ)
        map_add' := fun M1 M2 => by ext ⟨p1, s1⟩ ⟨p2, s2⟩; simp [Matrix.kroneckerMap_apply, add_mul]
        map_smul' := fun c M => by ext ⟨p1, s1⟩ ⟨p2, s2⟩; simp [Matrix.kroneckerMap_apply, mul_assoc] }
    let Φ : Matrix Phys Phys ℂ →L[ℂ] Matrix (Phys × Spec) (Phys × Spec) ℂ :=
      { toLinearMap := ΦLin, cont := LinearMap.continuous_of_finiteDimensional ΦLin }
    have hsum1 : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • A ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) A
    change (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (A ⊗ₖ (1 : Matrix Spec Spec ℂ)) ^ n) =
      Φ (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • A ^ n)
    rw [Φ.map_tsum hsum1]
    congr 1; funext n
    change (n.factorial : ℂ)⁻¹ • (A ⊗ₖ (1 : Matrix Spec Spec ℂ)) ^ n =
      Φ ((n.factorial : ℂ)⁻¹ • A ^ n)
    rw [map_smul, hpow_left]; rfl
  have hexp_right : ∀ B : Matrix Spec Spec ℂ,
      NormedSpace.exp ((1 : Matrix Phys Phys ℂ) ⊗ₖ B) =
        (1 : Matrix Phys Phys ℂ) ⊗ₖ NormedSpace.exp B := by
    intro B
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    let ΨLin : Matrix Spec Spec ℂ →ₗ[ℂ] Matrix (Phys × Spec) (Phys × Spec) ℂ :=
      { toFun := fun M => (1 : Matrix Phys Phys ℂ) ⊗ₖ M
        map_add' := fun M1 M2 => by ext ⟨p1, s1⟩ ⟨p2, s2⟩; simp [Matrix.kroneckerMap_apply, mul_add]
        map_smul' := fun c M => by ext ⟨p1, s1⟩ ⟨p2, s2⟩; simp [Matrix.kroneckerMap_apply]; ring }
    let Ψ : Matrix Spec Spec ℂ →L[ℂ] Matrix (Phys × Spec) (Phys × Spec) ℂ :=
      { toLinearMap := ΨLin, cont := LinearMap.continuous_of_finiteDimensional ΨLin }
    have hsum1 : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • B ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) B
    change (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • ((1 : Matrix Phys Phys ℂ) ⊗ₖ B) ^ n) =
      Ψ (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • B ^ n)
    rw [Ψ.map_tsum hsum1]
    congr 1; funext n
    change (n.factorial : ℂ)⁻¹ • ((1 : Matrix Phys Phys ℂ) ⊗ₖ B) ^ n =
      Ψ ((n.factorial : ℂ)⁻¹ • B ^ n)
    rw [map_smul, hpow_right]; rfl
  have hfac : ∀ t : ℝ, U_ext t = U_phys t ⊗ₖ U_spec t := by
    intro t
    let z : ℂ := -Complex.I * (t : ℂ)
    have hsmul : z • H_ext = (z • H_phys) ⊗ₖ (1 : Matrix Spec Spec ℂ) +
        (1 : Matrix Phys Phys ℂ) ⊗ₖ (z • H_spec) := by
      ext ⟨p1, s1⟩ ⟨p2, s2⟩
      simp only [H_ext, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    have hcomm : Commute ((z • H_phys) ⊗ₖ (1 : Matrix Spec Spec ℂ))
        ((1 : Matrix Phys Phys ℂ) ⊗ₖ (z • H_spec)) := by
      unfold Commute SemiconjBy
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.one_mul]
    dsimp [U_ext, U_phys, U_spec]
    change NormedSpace.exp (z • H_ext) = NormedSpace.exp (z • H_phys) ⊗ₖ NormedSpace.exp (z • H_spec)
    rw [hsmul, NormedSpace.exp_add_of_commute hcomm, hexp_left, hexp_right,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hvac_inv : ∀ t : ℝ, U_spec t *ᵥ vac = vac := by
    intro t
    let z : ℂ := -Complex.I * (t : ℂ)
    dsimp [U_spec]
    change NormedSpace.exp (z • H_spec) *ᵥ vac = vac
    rw [NormedSpace.exp_eq_tsum ℂ]
    let evLin : Matrix Spec Spec ℂ →ₗ[ℂ] (Spec → ℂ) :=
      { toFun := fun M => M *ᵥ vac
        map_add' := fun M1 M2 => Matrix.add_mulVec M1 M2 vac
        map_smul' := fun c M => Matrix.smul_mulVec c M vac }
    let ev : Matrix Spec Spec ℂ →L[ℂ] (Spec → ℂ) :=
      { toLinearMap := evLin, cont := LinearMap.continuous_of_finiteDimensional evLin }
    have hsum1 : Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ • (z • H_spec) ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) (z • H_spec)
    change ev (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • (z • H_spec) ^ n) = vac
    rw [ev.map_tsum hsum1]
    have hzero_term : ∀ n : ℕ, n ≠ 0 → ev ((n.factorial : ℂ)⁻¹ • (z • H_spec) ^ n) = 0 := by
      intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
      dsimp only [ev, evLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hvac,
        smul_zero, Matrix.mulVec_zero, smul_zero]
    rw [tsum_eq_single 0 hzero_term]
    dsimp only [ev, evLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    simp
  refine ⟨hfac, hvac_inv, ?_⟩
  intro t ψ r1 r2 p1 p2 ψ_ext ψ_ev ψ_ph
  have hcoord : ∀ r p s, ψ_ev (r, p, s) = ψ_ph (r, p) * vac s := by
    intro r p s
    dsimp [ψ_ev, ψ_ph, ψ_ext]
    rw [hfac t]
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ r' : R,
        (∑ x : Phys × Spec,
          (if r = r' then (1 : ℂ) else 0) * (U_phys t p x.1 * U_spec t s x.2) * (ψ (r', x.1) * vac x.2)) =
        if r' = r then
          (∑ p' : Phys, U_phys t p p' * ψ (r, p')) * (∑ s' : Spec, U_spec t s s' * vac s')
        else 0 := by
      intro r'
      by_cases hrr' : r' = r
      · subst hrr'
        simp only [↓reduceIte, one_mul]
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        ring
      · have hne : r ≠ r' := Ne.symm hrr'
        rw [if_neg hrr']
        exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
    have hvs : (∑ s' : Spec, U_spec t s s' * vac s') = vac s :=
      congrFun (hvac_inv t) s
    rw [hvs]
    congr 1
    rw [Fintype.sum_prod_type]
    have hinner2 : ∀ r' : R,
        (∑ p' : Phys, (if r = r' then (1 : ℂ) else 0) * U_phys t p p' * ψ (r', p')) =
        if r' = r then ∑ p' : Phys, U_phys t p p' * ψ (r, p') else 0 := by
      intro r'
      by_cases hrr' : r' = r
      · subst hrr'; simp
      · have hne : r ≠ r' := Ne.symm hrr'
        rw [if_neg hrr']; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    simp_rw [hinner2]
    rw [Finset.sum_ite_eq' Finset.univ r, if_pos (Finset.mem_univ r)]
  calc ∑ s : Spec, ψ_ev (r1, p1, s) * star (ψ_ev (r2, p2, s))
      = ∑ s : Spec, (ψ_ph (r1, p1) * star (ψ_ph (r2, p2))) * (vac s * star (vac s)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hcoord r1 p1 s, hcoord r2 p2 s, StarMul.star_mul]; ring
    _ = (ψ_ph (r1, p1) * star (ψ_ph (r2, p2))) * ∑ s : Spec, vac s * star (vac s) := by
          rw [← Finset.mul_sum]
    _ = ψ_ph (r1, p1) * star (ψ_ph (r2, p2)) := by rw [hvac_norm, mul_one]

private theorem strong_to_norm_aux
    {ι B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {l : Filter ι}
    (M : ι → Matrix B C ℂ) (M0 : Matrix B C ℂ)
    (hM : ∀ v : EuclideanSpace ℂ C,
      Tendsto (fun i => ‖WithLp.toLp 2 ((M i - M0) *ᵥ v.ofLp)‖) l (𝓝 0)) :
    Tendsto (fun i => ‖M i - M0‖) l (𝓝 0) := by
  have hcol_sq_lim : ∀ c : C,
      Tendsto (fun i => ‖WithLp.toLp 2 ((M i - M0) *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2) l (𝓝 0) := by
    intro c
    let ec : EuclideanSpace ℂ C := WithLp.toLp 2 (Pi.single c (1 : ℂ))
    simpa [ec] using (hM ec).pow 2
  have hsum_lim : Tendsto (fun i =>
      Real.sqrt (∑ c : C, ‖WithLp.toLp 2 ((M i - M0) *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2))
      l (𝓝 0) := by
    have hs : Tendsto (fun i =>
        ∑ c : C, ‖WithLp.toLp 2 ((M i - M0) *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2) l (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ fun c _ => hcol_sq_lim c
    simpa using hs.sqrt
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hsum_lim
  set A : Matrix B C ℂ := M i - M0
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  change ‖Matrix.toLpLin 2 2 A v‖ ≤
    Real.sqrt (∑ c : C, ‖WithLp.toLp 2 (A *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2) * ‖v‖
  rw [Matrix.toLpLin_apply]
  have hsq : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤
      (∑ c : C, ‖WithLp.toLp 2 (A *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcol_norm : ∀ c : C, ‖WithLp.toLp 2 (A *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2 =
        ∑ b : B, ‖A b c‖ ^ 2 := by
      intro c
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [Pi.single_eq_of_ne hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcol_norm]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have htri : ‖(A *ᵥ v.ofLp) b‖ ≤ ∑ c : C, ‖A b c‖ * ‖v c‖ := by
      calc ‖(A *ᵥ v.ofLp) b‖
          = ‖∑ c : C, A b c * v c‖ := rfl
        _ ≤ ∑ c : C, ‖A b c * v c‖ := norm_sum_le _ _
        _ = ∑ c : C, ‖A b c‖ * ‖v c‖ := Finset.sum_congr rfl fun c _ => norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun c : C => ‖A b c‖) (fun c : C => ‖v c‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hrhs_nn : 0 ≤ Real.sqrt (∑ c : C, ‖WithLp.toLp 2 (A *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2) * ‖v‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hsq2 : ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ^ 2 ≤
      (Real.sqrt (∑ c : C, ‖WithLp.toLp 2 (A *ᵥ (Pi.single c (1 : ℂ)))‖ ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hsq
  nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ v.ofLp))]

/-- Theorem 11 (`prop:emission` (iv), strong-to-norm convergence on finite codes & vanishing
nonresonant leakage):
on ANY finite code space `C` and finite output `D`, pointwise (strong) convergence of a family
of matrices `T : ι → Matrix D C ℂ` to `T_lim` along ANY filter `l` implies operator-norm
convergence `‖T i - T_lim‖ → 0`. In particular, strong convergence of partial-isometry initial
projections `P i = (V i)ᴴ * V i → 1` yields uniform operator-norm convergence `‖1 - P i‖ → 0`
and vanishing nonresonant leakage across the entire finite code. -/
theorem finite_code_strong_to_norm_partial_isometry
    {ι C D : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {l : Filter ι}
    (T : ι → Matrix D C ℂ) (T_lim : Matrix D C ℂ)
    (hstrong : ∀ v : EuclideanSpace ℂ C,
      Tendsto (fun i => ‖WithLp.toLp 2 ((T i - T_lim) *ᵥ v.ofLp)‖) l (𝓝 0)) :
    Tendsto (fun i => ‖T i - T_lim‖) l (𝓝 0) ∧
    (∀ (V : ι → Matrix D C ℂ),
      (∀ v : EuclideanSpace ℂ C,
        Tendsto (fun i => ‖WithLp.toLp 2 ((((V i)ᴴ * V i) - (1 : Matrix C C ℂ)) *ᵥ v.ofLp)‖) l (𝓝 0)) →
      Tendsto (fun i => ‖(1 : Matrix C C ℂ) - (V i)ᴴ * V i‖) l (𝓝 0)) := by
  refine ⟨strong_to_norm_aux T T_lim hstrong, fun V hV => ?_⟩
  have h1 := strong_to_norm_aux (fun i => (V i)ᴴ * V i) (1 : Matrix C C ℂ) hV
  refine h1.congr fun i => ?_
  rw [norm_sub_rev]

/-- Linear reference extension `(id_R ⊗ Φ)(X)` of a finite-code linear map
`Φ : Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ` to `R × C → R × O`. -/
def extendWithReference {C O R : Type*} [Fintype C] [DecidableEq C] [Fintype R]
    (Φ : Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ) (X : Matrix (R × C) (R × C) ℂ) :
    Matrix (R × O) (R × O) ℂ :=
  ∑ a : C, ∑ b : C,
    (Matrix.of fun r s : R => X (r, a) (s, b)) ⊗ₖ Φ (stdUnit a b)

/-- Theorem 12 (`prop:emission` (iv), reference-dimension-independent finite-code channel transfer):
for ANY finite code `C`, finite output `O`, and ANY family of channels
`Φ : ι → Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ` converging strongly (pointwise in operator norm on every
code matrix) to the Dereziński–De Roeck weak-coupling limit `Φ_ideal` along `l`:
1. For EVERY finite external reference `R` and EVERY joint matrix `X : Matrix (R × C) (R × C) ℂ`,
   `traceNorm (extendWithReference (Φ i) X - extendWithReference Φ_ideal X) ≤
     (∑ a : C, ∑ b : C, traceNorm (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b))) * traceNorm X`,
   with the prefactor completely independent of `R` (uniform diamond-norm bound!).
2. That uniform diamond-norm prefactor tends to `0` along `l`, giving full arbitrary-reference
   state-level convergence at finite code size and fixed rescaled time. -/
theorem pauli_fierz_finite_code_reference_channel_transfer
    {ι C O : Type*} [Fintype C] [DecidableEq C] [Fintype O] [DecidableEq O]
    {l : Filter ι}
    (Φ : ι → Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ) (Φ_ideal : Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ)
    (hstrong : ∀ A : Matrix C C ℂ, Tendsto (fun i => ‖Φ i A - Φ_ideal A‖) l (𝓝 0)) :
    let err (i : ι) : ℝ :=
      ∑ a : C, ∑ b : C,
        traceNorm (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b))
    (∀ {R : Type*} [Fintype R] [DecidableEq R] (i : ι) (X : Matrix (R × C) (R × C) ℂ),
      traceNorm (extendWithReference (Φ i) X - extendWithReference Φ_ideal X) ≤
        err i * traceNorm X) ∧
    Tendsto err l (𝓝 0) := by
  intro err
  refine ⟨?_, ?_⟩
  · intro R _ _ i X
    -- Each reference block X_{ab} = P_a * X * P_bᴴ satisfies traceNorm X_{ab} ≤ traceNorm X
    have hblock : ∀ a b : C,
        traceNorm (Matrix.of fun r s : R => X (r, a) (s, b)) ≤ traceNorm X := by
      intro a b
      let P (c : C) : Matrix R (R × C) ℂ :=
        Matrix.of fun r p => if p = (r, c) then 1 else 0
      have hP_norm : ∀ c : C, ‖P c‖ ≤ 1 := by
        intro c
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        change ‖Matrix.toLpLin 2 2 (P c) v‖ ≤ ‖v‖
        rw [Matrix.toLpLin_apply]
        have hsq : ‖WithLp.toLp 2 (P c *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hcoord : ∀ r : R, (P c *ᵥ v.ofLp) r = v (r, c) := by
            intro r
            simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
            rw [Finset.sum_eq_single (r, c)]
            · simp
            · intro p _ hp; simp [hp]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hcoord]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun r _ => ?_
          exact Finset.single_le_sum (fun c' _ => sq_nonneg ‖v (r, c')‖) (Finset.mem_univ c)
        nlinarith [norm_nonneg (WithLp.toLp 2 (P c *ᵥ v.ofLp)), norm_nonneg v]
      have hXab : (Matrix.of fun r s : R => X (r, a) (s, b)) = P a * X * (P b)ᴴ := by
        ext r s
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P]
        have hleft : ∀ p, (∑ q, (if q = (r, a) then (1 : ℂ) else 0) * X q p) = X (r, a) p := by
          intro p
          rw [Finset.sum_eq_single (r, a)]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hleft]
        rw [Finset.sum_eq_single (s, b)]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hXab]
      obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (P a * X * (P b)ᴴ)
      rw [← hT_att]
      have htr : Matrix.trace (T * (P a * X * (P b)ᴴ)) =
          Matrix.trace (((P b)ᴴ * T * P a) * X) := by
        calc Matrix.trace (T * (P a * X * (P b)ᴴ))
            = Matrix.trace ((T * P a * X) * (P b)ᴴ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((P b)ᴴ * (T * P a * X)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (((P b)ᴴ * T * P a) * X) := by simp only [Matrix.mul_assoc]
      rw [htr]
      have hnorm_conj : ‖(P b)ᴴ * T * P a‖ ≤ 1 := by
        calc ‖(P b)ᴴ * T * P a‖
            ≤ ‖(P b)ᴴ * T‖ * ‖P a‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖(P b)ᴴ‖ * ‖T‖) * ‖P a‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * 1 := by
              rw [Matrix.l2_opNorm_conjTranspose]
              exact mul_le_mul (mul_le_mul (hP_norm b) hT (norm_nonneg _) zero_le_one)
                (hP_norm a) (norm_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      exact (trace_pair_le_traceNorm _ _).trans
        (mul_le_of_le_one_left (traceNorm_nonneg_all X) hnorm_conj)
    have hsub : extendWithReference (Φ i) X - extendWithReference Φ_ideal X =
        ∑ a : C, ∑ b : C,
          (Matrix.of fun r s : R => X (r, a) (s, b)) ⊗ₖ
            (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)) := by
      unfold extendWithReference
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ext ⟨r1, o1⟩ ⟨r2, o2⟩
      simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hsub]
    have htn_sum : ∀ (s : Finset C) (f : C → Matrix (R × O) (R × O) ℂ),
        traceNorm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, traceNorm (f x) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [traceNorm_zero_eq]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
    let term (a b : C) : Matrix (R × O) (R × O) ℂ :=
      (Matrix.of fun r s : R => X (r, a) (s, b)) ⊗ₖ
        (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b))
    refine (htn_sum Finset.univ (fun a => ∑ b : C, term a b)).trans ?_
    dsimp [err]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    refine (htn_sum Finset.univ (fun b => term a b)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    calc traceNorm (term a b)
        ≤ traceNorm (Matrix.of fun r s : R => X (r, a) (s, b)) *
            traceNorm (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)) :=
          SixBirdsBH.Access.ThermalHeatAlignedBranch.thermal_traceNorm_kronecker_le _ _
      _ ≤ traceNorm X *
            traceNorm (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)) :=
          mul_le_mul_of_nonneg_right (hblock a b) (traceNorm_nonneg_all _)
      _ = traceNorm (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)) *
            traceNorm X := mul_comm _ _
  · -- Now prove err i → 0 along l using traceNorm M ≤ (card O)^2 * ‖M‖!
    have hpt : ∀ a b : C,
        Tendsto (fun i =>
          traceNorm (Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)))
          l (𝓝 0) := by
      intro a b
      have hnorm_lim : Tendsto (fun i => ‖Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)‖) l (𝓝 0) :=
        hstrong (stdUnit a b)
      have hscaled_lim : Tendsto (fun i =>
          ((Fintype.card O : ℝ) * (Fintype.card O : ℝ)) *
            ‖Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)‖) l (𝓝 0) := by
        simpa using hnorm_lim.const_mul ((Fintype.card O : ℝ) * (Fintype.card O : ℝ))
      refine squeeze_zero (fun i => traceNorm_nonneg_all _) (fun i => ?_) hscaled_lim
      set M : Matrix O O ℂ := Φ i (stdUnit a b) - Φ_ideal (stdUnit a b)
      obtain ⟨T, hT, hT_att⟩ := traceNorm_attained M
      rw [← hT_att]
      calc (Matrix.trace (T * M)).re
          ≤ ‖Matrix.trace (T * M)‖ := Complex.re_le_norm _
        _ = ‖∑ o2 : O, ∑ o1 : O, T o2 o1 * M o1 o2‖ := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        _ ≤ ∑ o2 : O, ∑ o1 : O, ‖T o2 o1 * M o1 o2‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ _o2 : O, ∑ _o1 : O, ‖M‖ :=
            Finset.sum_le_sum fun o2 _ => Finset.sum_le_sum fun o1 _ => by
              rw [norm_mul]
              exact (mul_le_mul ((matrix_entry_norm_le T o2 o1).trans hT)
                (matrix_entry_norm_le M o1 o2) (norm_nonneg _) zero_le_one).trans (by simp)
        _ = ((Fintype.card O : ℝ) * (Fintype.card O : ℝ)) * ‖M‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    dsimp [err]
    simpa using tendsto_finset_sum Finset.univ fun a _ =>
      tendsto_finset_sum Finset.univ fun b _ => hpt a b

/-- Theorem 13 (`prop:emission` (i)–(iv) selected-conjunct master bundle):
joins selected headline conclusions from all four parts of `prop:emission` (i)–(iv) in one public
declaration (while chain decoupling `autonomous_chain_decoupling_and_zero_drive_work` and
orthogonal-stage purity `orthogonal_stage_radiation_purity_identity` /
`stage_amplitude_error_to_purity_bounds` are exported as separate audited theorems above):
- **(i) Driven swap & microcanonical shell/Fock energy conservation:** equal-frequency swap
  unitarity and free-energy commutation (`driven_native_swap_energy_ledger`), and microcanonical
  shell energy conservation + rectangular `microcanonicalStepIsometry` (`Vᴴ * V = 1`, reduced-`R`
  invariance);
- **(ii) Autonomous positive full-Fock Hamiltonian & hierarchical cascade:** full-Fock nonnegativity
  below threshold (`autonomous_full_fock_hamiltonian_nonneg`), universal sharpness above threshold
  (`autonomous_full_fock_threshold_sharp`), and hierarchical cascade marks with matrix-exponential
  non-vacuity (`autonomous_hierarchical_cascade_marks`);
- **(iii) Multi-mark bin-margin invariance & quadratic flagged half-diamond:**
  multi-mark `bin_margin_invariance_joint_laws`, and `flagged_terminal_channel_half_diamond_bound`
  (`≤ ε_acc^2 * traceNorm X` for arbitrary `R`);
- **(iv) Pauli–Fierz spectator invariance & fixed-finite-output channel transfer:**
  `spectator_reservoir_dynamics_invariance` and `pauli_fierz_finite_code_reference_channel_transfer`
  (upgrading supplied pointwise channel convergence into a fixed finite output `O` to
  reference-dimension-independent transfer; the continuum trace-class outgoing-state bridge from
  infinite-dimensional photon leads remains in `app_d.tex`). -/
theorem logical_emission_master_return {N : ℕ} (hN : 1 ≤ N) {ε_acc : ℝ}
    (hε_pos : 0 < ε_acc) (hε_le : ε_acc ≤ 1)
    (M : Fin (N + 1) → ℝ) (hM_mono : ∀ i : Fin N, M i.castSucc < M i.succ) :
    -- (i) Driven swap ledger + microcanonical shell/Fock conservation & rectangular step isometry
    ((∀ (ω₀ : ℝ) {R : Type} [Fintype R] [DecidableEq R] (k : Fin N),
        let liftSwap := (1 : Matrix R R ℂ) ⊗ₖ swapModeMatrix (n := N) k
        let H_free := (1 : Matrix R R ℂ) ⊗ₖ holeFreeEnergy (n := N) ω₀ +
          (1 : Matrix R R ℂ) ⊗ₖ radFreeEnergy (n := N) ω₀
        liftSwapᴴ * liftSwap = 1 ∧
        liftSwapᴴ * H_free * liftSwap = H_free) ∧
     (∀ j : Fin (N + 1), shellFockTotalEnergy M j = M ⟨N, by omega⟩) ∧
     (∀ {H_rem R : Type} [Fintype H_rem] [DecidableEq H_rem] [Fintype R] [DecidableEq R]
        (j : Fin N),
        let V := microcanonicalStepIsometry (n := N) (H_rem := H_rem) (R := R) j
        Vᴴ * V = 1 ∧
        (∀ (ρ : Matrix ((H_rem × Bool) × R) ((H_rem × Bool) × R) ℂ) (r1 r2 : R),
          (∑ x : H_rem × Bool × Fin (N + 1), (V * ρ * Vᴴ) (x, r1) (x, r2)) =
            ∑ y : H_rem × Bool, ρ (y, r1) (y, r2)))) ∧
    -- (ii) Full-Fock positivity, universal sharpness, chain decoupling, & hierarchical cascade with witness
    ((∀ {M_lead : ℕ} {PolRef : Type} [Fintype PolRef]
        (E_body : Fin (N + 1) → ℝ) (ω : Fin N → Fin M_lead → ℝ) (g : Fin N → Fin M_lead → ℂ)
        (S : Finset (Fin N → Fin M_lead → ℕ))
        (ψ : Fin (N + 1) → (Fin N → Fin M_lead → ℕ) → PolRef → ℂ),
        0 ≤ E_body (Fin.last N) →
        (∀ k m, 0 < ω k m) →
        (∀ k : Fin N, (∑ m : Fin M_lead, ‖g k m‖ ^ 2 / ω k m) ≤ E_body k.castSucc) →
        (∀ s occ r, occ ∉ S → ψ s occ r = 0) →
        (fullFockQuadForm E_body ω g S ψ).im = 0 ∧
        0 ≤ (fullFockQuadForm E_body ω g S ψ).re) ∧
     (∀ {M_lead : ℕ} {PolRef : Type} [Fintype PolRef] [DecidableEq PolRef] [Nonempty PolRef]
        (E_body : Fin (N + 1) → ℝ) (ω : Fin N → Fin M_lead → ℝ) (g : Fin N → Fin M_lead → ℂ)
        (k : Fin N),
        (∀ k' m, 0 < ω k' m) → 0 ≤ E_body k.succ →
        E_body k.castSucc < ∑ m : Fin M_lead, ‖g k m‖ ^ 2 / (E_body k.succ + ω k m) →
        ∃ (S : Finset (Fin N → Fin M_lead → ℕ))
          (ψ : Fin (N + 1) → (Fin N → Fin M_lead → ℕ) → PolRef → ℂ),
          (∀ s occ r, occ ∉ S → ψ s occ r = 0) ∧
          (fullFockQuadForm E_body ω g S ψ).re < 0) ∧
     (∃ (Γ : Fin N → ℝ) (t_mark : Fin (N + 1) → ℝ),
        (∀ k : Fin N, 0 < Γ k) ∧ t_mark 0 = 0 ∧ StrictMono t_mark ∧
        (∃ (p : Fin (N + 1) → ℝ → ℝ),
          p 0 0 = 1 ∧ (∀ j, j ≠ 0 → p j 0 = 0) ∧
          (∀ t, 0 ≤ t → ∀ j, 0 ≤ p j t) ∧ (∀ t, 0 ≤ t → (∑ j, p j t) = 1) ∧
          (∀ t, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 t) t) ∧
          (∀ (k : Fin N) (t : ℝ),
            HasDerivAt (p k.succ)
              (Γ k * p k.castSucc t -
                (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0)) t)) ∧
        ∀ (p : Fin (N + 1) → ℝ → ℝ),
          p 0 0 = 1 → (∀ j, j ≠ 0 → p j 0 = 0) →
          (∀ t, 0 ≤ t → ∀ j, 0 ≤ p j t) → (∀ t, 0 ≤ t → (∑ j, p j t) = 1) →
          (∀ t, HasDerivAt (p 0) (-(Γ ⟨0, by omega⟩) * p 0 t) t) →
          (∀ (k : Fin N) (t : ℝ),
            HasDerivAt (p k.succ)
              (Γ k * p k.castSucc t -
                (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p k.succ t else 0)) t) →
          (∀ j : Fin (N + 1), 1 ≤ j.1 → 1 - p j (t_mark j) ≤ ε_acc ^ 2) ∧
          (∀ t : ℝ, t_mark (Fin.last N) ≤ t → 1 - p (Fin.last N) t ≤ ε_acc ^ 2))) ∧
    -- (iii) Quadratic purity shift, multi-mark bin-margin invariance, & flagged half-diamond bound
    ((∀ {W Mark α : Type} [Fintype W] [Fintype Mark] [DecidableEq Mark] [DecidableEq α]
        (bin : ℝ → α) (μ : W → ℝ) (q_orig q_auto : W → Mark → ℝ) (margin : W → Mark → ℝ),
        (∀ w, μ w ≠ 0 → ∀ m, ∀ x : ℝ, |x - q_orig w m| < margin w m → bin x = bin (q_orig w m)) →
        (∀ w, μ w ≠ 0 → ∀ m,
          q_orig w m - 2 * ε_acc ^ 2 ≤ q_auto w m ∧ q_auto w m ≤ q_orig w m + ε_acc ^ 4) →
        (∀ w, μ w ≠ 0 → ∀ m, 2 * ε_acc ^ 2 < margin w m) →
        (∀ a : Mark → α,
          (∑ w : W, if (fun m => bin (q_auto w m)) = a then μ w else 0) =
            ∑ w : W, if (fun m => bin (q_orig w m)) = a then μ w else 0)) ∧
     (∀ {D_in R K_fail : Type} [Fintype D_in] [DecidableEq D_in]
        [Fintype R] [DecidableEq R] [Fintype K_fail] [DecidableEq K_fail]
        (p_succ : ℝ), 0 ≤ p_succ → p_succ ≤ 1 → 1 - p_succ ≤ ε_acc ^ 2 →
        ∀ (Λ_fail : KrausFamily D_in D_in K_fail) (X : Matrix (R × D_in) (R × D_in) ℂ),
        (1 / 2 : ℝ) * traceNorm
          (((p_succ : ℂ) • (flagProj 0 ⊗ₖ X) +
            ((1 - p_succ : ℝ) : ℂ) • (flagProj 1 ⊗ₖ krausMap (Λ_fail.withReference R).op X)) -
           (flagProj 0 ⊗ₖ X)) ≤ ε_acc ^ 2 * traceNorm X)) ∧
    -- (iv) Spectator-reservoir invariance & Pauli–Fierz finite-code strong→norm channel transfer
    ((∀ {Phys Spec R : Type} [Fintype Phys] [DecidableEq Phys]
        [Fintype Spec] [DecidableEq Spec] [Fintype R] [DecidableEq R]
        (H_phys : Matrix Phys Phys ℂ) (H_spec : Matrix Spec Spec ℂ)
        (vac : Spec → ℂ) (_hvac : H_spec *ᵥ vac = 0)
        (_hvac_norm : (∑ s : Spec, vac s * star (vac s)) = 1)
        (t : ℝ) (ψ : R × Phys → ℂ) (r1 r2 : R) (p1 p2 : Phys),
        let H_ext := H_phys ⊗ₖ (1 : Matrix Spec Spec ℂ) + (1 : Matrix Phys Phys ℂ) ⊗ₖ H_spec
        let U_ext := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_ext)
        let U_phys := NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_phys)
        let ψ_ev : R × (Phys × Spec) → ℂ :=
          ((1 : Matrix R R ℂ) ⊗ₖ U_ext) *ᵥ (fun ⟨r, p, s⟩ => ψ (r, p) * vac s)
        let ψ_ph : R × Phys → ℂ := ((1 : Matrix R R ℂ) ⊗ₖ U_phys) *ᵥ ψ
        (∑ s : Spec, ψ_ev (r1, p1, s) * star (ψ_ev (r2, p2, s))) =
          ψ_ph (r1, p1) * star (ψ_ph (r2, p2))) ∧
     (∀ {I O ι : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
        (l : Filter ι) (Φ : ι → Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ)
        (Φ_ideal : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ),
        (∀ A : Matrix I I ℂ, Tendsto (fun i => ‖Φ i A - Φ_ideal A‖) l (𝓝 0)) →
        ∃ err : ι → ℝ,
          Tendsto err l (𝓝 0) ∧
          (∀ {R : Type} [Fintype R] [DecidableEq R] (i : ι) (X : Matrix (R × I) (R × I) ℂ),
            traceNorm (extendWithReference (Φ i) X - extendWithReference Φ_ideal X) ≤
              err i * traceNorm X))) := by
  have hmc := microcanonical_shell_fock_energy_conservation.{0, 0} M hM_mono
  refine ⟨⟨?_, fun j => (hmc.2.1 j).1, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro ω₀ R _ _ k
    have hdrv := (@driven_native_swap_energy_ledger N R _ _ ω₀).1 k
    exact ⟨hdrv.1, hdrv.2.2⟩
  · intro H_rem R _ _ _ _ j
    have hstep := hmc.2.2 (H_rem := H_rem) (R := R) j
    exact ⟨hstep.1, hstep.2.2⟩
  · intro M_lead PolRef _ E_body ω g S ψ hEl hω hcs hsupp
    exact autonomous_full_fock_hamiltonian_nonneg E_body ω g hEl hω hcs S ψ hsupp
  · intro M_lead PolRef _ _ _ E_body ω g k hω hEs hviol
    obtain ⟨S, ψ, hsupp, _, hlt⟩ :=
      autonomous_full_fock_threshold_sharp (PolRef := PolRef) E_body ω g k hω hEs hviol
    exact ⟨S, ψ, hsupp, hlt⟩
  · obtain ⟨Γ, t_mark, hΓ, ht0, htm, hwit, hode⟩ :=
      autonomous_hierarchical_cascade_marks hN hε_pos hε_le
    refine ⟨Γ, t_mark, hΓ, ht0, htm, hwit, fun p hp0 hpo hpn hps hd0 hds => ?_⟩
    have h := hode p hp0 hpo hpn hps hd0 hds
    exact ⟨fun j hj => (h.1 j hj).2, fun t ht => (h.2 t ht).2⟩
  · intro W Mark α _ _ _ _ bin μ q_orig q_auto margin hcert hshift hgap
    exact (bin_margin_invariance_joint_laws bin μ q_orig q_auto margin ε_acc
      hε_pos.le hε_le hcert hshift hgap).2.1
  · intro D_in R K_fail _ _ _ _ _ _ p_succ hp0 hp1 hsucc Λ_fail X
    exact (flagged_terminal_channel_half_diamond_bound p_succ ε_acc hp0 hp1 hsucc Λ_fail X).2
  · intro Phys Spec R _ _ _ _ _ _ H_phys H_spec vac hvac hvac_norm t ψ r1 r2 p1 p2
    exact (spectator_reservoir_dynamics_invariance (R := R) H_phys H_spec vac hvac hvac_norm).2.2
      t ψ r1 r2 p1 p2
  · intro I O ι _ _ _ _ l Φ Φ_ideal hstrong
    have htr := pauli_fierz_finite_code_reference_channel_transfer.{0, 0, 0, 0} Φ Φ_ideal hstrong
    exact ⟨_, htr.2, fun {R} _ _ i X => htr.1 i X⟩

#print axioms driven_native_swap_energy_ledger
#print axioms microcanonical_shell_fock_energy_conservation
#print axioms autonomous_full_fock_hamiltonian_nonneg
#print axioms autonomous_full_fock_threshold_sharp
#print axioms autonomous_chain_decoupling_and_zero_drive_work
#print axioms autonomous_hierarchical_cascade_marks
#print axioms orthogonal_stage_radiation_purity_identity
#print axioms stage_amplitude_error_to_purity_bounds
#print axioms bin_margin_invariance_joint_laws
#print axioms flagged_terminal_channel_half_diamond_bound
#print axioms spectator_reservoir_dynamics_invariance
#print axioms finite_code_strong_to_norm_partial_isometry
#print axioms pauli_fierz_finite_code_reference_channel_transfer
#print axioms logical_emission_master_return

end SixBirdsBH.Replica.Gravitational.LogicalEmission
