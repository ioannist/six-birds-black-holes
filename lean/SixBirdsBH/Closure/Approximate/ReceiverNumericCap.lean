import SixBirdsBH.Closure.Approximate.PolarReceiverNativeSynth
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Real.Sqrt

/-! Explicit zero-existential numerical gate cap `G_h(δ)` on `2h + 4` wires (`256` wires at
`h = 126`, `δ = 1/1024`), exact finite-dimensional receiver controls, and `1+1`-dimensional
receiver drive/chronology/error-budget algebra for the 127-qubit approximate-closure instance.

What is proved unconditionally in Lean 4 (standard axioms `[propext, Classical.choice, Quot.sound]`
only, zero `sorry`, zero existential Solovay–Kitaev constant `C`):
1. **Explicit one-qubit `{H, T}` synthesis (`L_1(η)`):** Using `R = exp(3πi/8) H T ∈ SU(2)`, an
   elementary `2`-adic Chebyshev Diophantine floor `‖z^m - 1‖ ≥ 2^{-(m+2)} ≥ 2^{-(8m+7)}` (`m ≥ 1`),
   pigeonhole circle meshing, and an exact 7-rotation two-axis `SU(2)` decomposition along the axes
   of `R` and `H R H` (`cos β_ax = (3 + 8√2)/17`, `π/6 < β_ax < π/3`), every `U ∈ U(2)` is
   approximated up to global phase to operator norm `< η` by a literal `{H, T}` word (explicitly
   proved to satisfy `∀ g ∈ w, isHTLetter g`, using no `S` letters) of length at most
   `L_1(η) = 2^20 · Q(η) · 2^(8 Q(η))` with `Q(η) = ⌈128π / η⌉`.
2. **Exact `2h + 4`-wire compilation with verbatim cap `G_h(δ)`, admitted word-pool cardinality, and
   127-qubit calibrated receiver:** Sharpening Gray-path swaps to zero-arbitrary-slot multi-controlled
   `X` blocks gives at most `4 · 4^h` arbitrary one-qubit slots and at most `320 h^2 · 4^h` fixed
   strict `{H, S, T, CX}` gates on `Fin h ⊕ Fin (h + 4)` (`2h + 4` wires), yielding a strict
   `{H, S, T, CX}` word of length and `T`-count at most
   `G_h(δ) = 4^h (2^14 (h + 1)^2 + 6 L_1(δ / (12 · 4^h)))` with full arbitrary-reference trace-norm
   error `≤ δ · ‖X‖_1`. Summing `NativeWordSource.native_word_card` over lengths `0..G` proves the
   exact admitted word-pool cardinality bound `Fintype.card (AdmittedNativePool W G) ≤ (G + 1) A_m^G`.
   Specializing to `h = 126`, `δ = 1/1024` compiles the actual 127-qubit `calibratedReceiver x` into
   an element of `AdmittedNativePool (ReceiverWorkSpace 126) (G_126(1/1024))` on `256` wires within
   `admittedPoolCardBound 256 (G_126(1/1024))`, giving compiled-receiver Bell YES probability
   `≥ 767/1024` in the ideal operation model (whereas the ideal diary comparison `idealReceiverOutput`
   scores identically `1`) and completed Bell YES probability `≥ 383/512 > 7/10` under any separate
   physical Bell-YES error `≤ 1/1024`.
3. **Occupied-cell `H, S, T, CX` positive Hermitian generators & matrix exponentials:** On `Fin 3`
   (`|vac⟩, |0_occ⟩, |1_occ⟩`) and `Fin 3 × Fin 3`, each generator `A = π a P` with
   `a ∈ {1, 3/2, 7/4} ⊂ (0, 2]` has Hermitian idempotent `P` supported on the occupied sector,
   separate local occupation conservation for `CX`, and exact matrix exponential `exp(-i π a P)`
   unitary on the entire cell and intertwining the occupied embedding with the literal native gate.
4. **Prescribed two-EPR 16-Kraus fine Bell readout circuit & exact resource counts:** Explicit
   `NativeLetter` circuits (`fineBankPrepWord`, `fineParityCouplingWord`, `fineBasisChangeWord`)
   realizing the bank preparation, 4-wire parity coupling, and Hadamard basis change, proving all 16
   visible Kraus operators `K_ξ = (1/2) P_Bell`, Kraus completeness, aggregate YES projector
   `|Φ⁺⟩⟨Φ⁺|`, exact resource counts (`16` visible records, `4` YES records, `2` private EPR pairs,
   `4` private pointer qubits, `12` native gate calls, `4` local `Z` reads), and unit ideal diary
   isometry score (`= 1`) with arbitrary finite reference `R`.
5. **Smooth bump drive cap, early-slot reservation, alphabet/pool counts & error propagation:**
   Lebesgue integral and supremum ratio `< 8` for `b(x) = exp(-1/(x(1-x)))` on `(0, 1)`, proper
   drive norm cap `16π G / Δτ`, early-slot coordinate reservation `M / 2^16 < M / 10000`, positive
   lapse scaling, exact finite-type alphabet and admitted word-pool cardinality bounds
   `Fintype.card (NativeLetter W) = m^2 + 2m = 3m + m(m-1)` and
   `Fintype.card (AdmittedNativePool W G) ≤ (G + 1) (m^2 + 2m)^G` (plus companion definitions
   `fixedProgramGateCap`, `fixedProgramAncillaCap`), and exact K9 budget propagation
   (`767/1024` compiled ideal-operation floor, `383/512 > 7/10` with margin `+123/2560`).

What remains open outside this finite-dimensional Lean module:
- Continuum `1+1`-dimensional curved-spacetime QFT/field-operator realization and material
  actuator/stress-tensor derivation establishing the separate `≤ 1/1024` physical-operation
  allowance, as well as the CQ classical-header compiler derivation of `(G_prog, a_prog)`, remain in
  the manuscript's written analysis. -/

noncomputable section
open Matrix Finset MeasureTheory
open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Closure.Approximate.NativeLaw
open SixBirdsBH.Closure.Approximate.SelectedEntropy127
open SixBirdsBH.Closure.Approximate.PolarReceiverAlignment
open SixBirdsBH.Closure.Approximate.PolarReceiverSpectrum
open SixBirdsBH.Closure.Approximate.PolarReceiverChannel
open SixBirdsBH.Closure.Approximate.PolarReceiverMetric
open SixBirdsBH.Closure.Approximate.PolarReceiverCalibration
open SixBirdsBH.Closure.Approximate.PolarReceiverNativeSynth
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Closure.Approximate.ReceiverNumericCap

/-! ## Section 1: Explicit One-Qubit `{H, T}` Synthesis Cap `L_1(η)` -/

/-- Explicit integer mesh parameter `Q(η) = ⌈128π / η⌉`. -/
def receiverQ (η : ℝ) : ℕ :=
  Nat.ceil (128 * Real.pi / η)

/-- Explicit one-qubit `{H, T}` synthesis length cap `L_1(η) = 2^20 · Q(η) · 2^(8 Q(η))`. -/
def receiverL1 (η : ℝ) : ℕ :=
  2 ^ 20 * receiverQ η * 2 ^ (8 * receiverQ η)

/-- Explicit written numerical gate cap `G_h(δ) = 4^h [2^14 (h + 1)^2 + 6 L_1(δ / (12 · 4^h))]`
on `2h + 4` wires (`h` data wires + `h + 4` fresh-zero work wires). -/
def receiverGateCap (h : ℕ) (δ : ℝ) : ℕ :=
  4 ^ h * (2 ^ 14 * (h + 1) ^ 2 + 6 * receiverL1 (δ / (12 * (4 ^ h : ℝ))))

/-- `2`-adic Chebyshev integer pair `(a_k, b_k)` encoding `2^k · (2 cos(2k θ_1)) = a_k + b_k √2`
and its Galois conjugate `2^k · (2 cos(2k θ_2)) = a_k - b_k √2`. -/
private def chebPair : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | 1 => (-2, -1)
  | k + 2 =>
    let p1 := chebPair (k + 1)
    let p0 := chebPair k
    (-2 * p1.1 - 2 * p1.2 - 4 * p0.1, -p1.1 - 2 * p1.2 - 4 * p0.2)

/-- Eigenangle `θ_1 ∈ (0, π/2)` of `R = exp(3πi/8) H T`, satisfying `2 cos θ_1 = √(1 - 1/√2)`. -/
def htAngle : ℝ :=
  Real.arccos (Real.sqrt (1 - 1 / Real.sqrt 2) / 2)

/-- Conjugate eigenangle `θ_2 ∈ (0, π/2)` satisfying `2 cos θ_2 = √(1 + 1/√2)`. -/
private def htConjAngle : ℝ :=
  Real.arccos (Real.sqrt (1 + 1 / Real.sqrt 2) / 2)

/-- Unit-modulus eigenvalue `z = exp(i θ_1)` of `R = exp(3πi/8) H T`. -/
def htEigenvalue : ℂ :=
  Complex.exp (Complex.I * (htAngle : ℂ))

private theorem sqrt2_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem htAngle_cos : Real.cos htAngle = Real.sqrt (1 - 1 / Real.sqrt 2) / 2 := by
  unfold htAngle
  apply Real.cos_arccos
  · have h0 : 0 ≤ Real.sqrt (1 - 1 / Real.sqrt 2) := Real.sqrt_nonneg _
    linarith
  · have hs : 1 / Real.sqrt 2 > 0 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
    have h1 : Real.sqrt (1 - 1 / Real.sqrt 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    linarith

private theorem htConjAngle_cos : Real.cos htConjAngle = Real.sqrt (1 + 1 / Real.sqrt 2) / 2 := by
  unfold htConjAngle
  apply Real.cos_arccos
  · have h0 : 0 ≤ Real.sqrt (1 + 1 / Real.sqrt 2) := Real.sqrt_nonneg _
    linarith
  · have hs : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      exact sqrt2_bounds.1
    have h1 : Real.sqrt (1 + 1 / Real.sqrt 2) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith

private theorem htAngle_cos_two : 2 * Real.cos (2 * htAngle) = -1 - 1 / Real.sqrt 2 := by
  rw [Real.cos_two_mul, htAngle_cos]
  have hnonneg : 0 ≤ 1 - 1 / Real.sqrt 2 := by
    have : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact sqrt2_bounds.1.le
    linarith
  have hsq : (Real.sqrt (1 - 1 / Real.sqrt 2) / 2) ^ 2 = (1 - 1 / Real.sqrt 2) / 4 := by
    rw [div_pow, Real.sq_sqrt hnonneg]; norm_num
  rw [hsq]; ring

private theorem htConjAngle_cos_two : 2 * Real.cos (2 * htConjAngle) = -1 + 1 / Real.sqrt 2 := by
  rw [Real.cos_two_mul, htConjAngle_cos]
  have hnonneg : 0 ≤ 1 + 1 / Real.sqrt 2 := by positivity
  have hsq : (Real.sqrt (1 + 1 / Real.sqrt 2) / 2) ^ 2 = (1 + 1 / Real.sqrt 2) / 4 := by
    rw [div_pow, Real.sq_sqrt hnonneg]; norm_num
  rw [hsq]; ring

private theorem chebPair_eval (k : ℕ) :
    ((chebPair k).1 : ℝ) + ((chebPair k).2 : ℝ) * Real.sqrt 2 =
      (2 : ℝ) ^ k * (2 * Real.cos (2 * (k : ℝ) * htAngle)) ∧
    ((chebPair k).1 : ℝ) - ((chebPair k).2 : ℝ) * Real.sqrt 2 =
      (2 : ℝ) ^ k * (2 * Real.cos (2 * (k : ℝ) * htConjAngle)) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_inv : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpos]; linarith [hs2]
  have hrec (φ : ℝ) (n : ℕ) :
      2 * Real.cos (2 * ((n + 2 : ℕ) : ℝ) * φ) =
        (2 * Real.cos (2 * φ)) * (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * φ)) -
          2 * Real.cos (2 * (n : ℝ) * φ) := by
    have h1 : 2 * ((n + 2 : ℕ) : ℝ) * φ = 2 * ((n + 1 : ℕ) : ℝ) * φ + 2 * φ := by push_cast; ring
    have h2 : 2 * (n : ℝ) * φ = 2 * ((n + 1 : ℕ) : ℝ) * φ - 2 * φ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebPair]
    | 1 =>
      simp only [chebPair, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Nat.cast_one, pow_one,
        mul_one]
      rw [htAngle_cos_two, htConjAngle_cos_two]
      constructor <;> linarith [hs2_inv]
    | n + 2 =>
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      simp only [chebPair, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      constructor
      · have hr := hrec htAngle n
        rw [htAngle_cos_two] at hr
        have hstep : (2 : ℝ) ^ (n + 2) * (2 * Real.cos (2 * ((n + 2 : ℕ) : ℝ) * htAngle)) =
            (-2 - Real.sqrt 2) * ((2 : ℝ) ^ (n + 1) * (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * htAngle))) -
              4 * ((2 : ℝ) ^ n * (2 * Real.cos (2 * (n : ℝ) * htAngle))) := by
          rw [hr, pow_succ, pow_succ]
          have h2u : 2 * (-1 - 1 / Real.sqrt 2) = -2 - Real.sqrt 2 := by linarith [hs2_inv]
          calc
            (2 : ℝ) ^ n * 2 * 2 * ((-1 - 1 / Real.sqrt 2) *
                (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * htAngle)) -
                2 * Real.cos (2 * (n : ℝ) * htAngle))
              = (2 * (-1 - 1 / Real.sqrt 2)) *
                  ((2 : ℝ) ^ n * 2 * (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * htAngle))) -
                4 * ((2 : ℝ) ^ n * (2 * Real.cos (2 * (n : ℝ) * htAngle))) := by ring
            _ = _ := by rw [h2u]
        rw [hstep, ← ih1.1, ← ih0.1]
        linear_combination ((chebPair (n + 1)).2 : ℝ) * hs2
      · have hr := hrec htConjAngle n
        rw [htConjAngle_cos_two] at hr
        have hstep : (2 : ℝ) ^ (n + 2) * (2 * Real.cos (2 * ((n + 2 : ℕ) : ℝ) * htConjAngle)) =
            (-2 + Real.sqrt 2) * ((2 : ℝ) ^ (n + 1) * (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * htConjAngle))) -
              4 * ((2 : ℝ) ^ n * (2 * Real.cos (2 * (n : ℝ) * htConjAngle))) := by
          rw [hr, pow_succ, pow_succ]
          have h2u : 2 * (-1 + 1 / Real.sqrt 2) = -2 + Real.sqrt 2 := by linarith [hs2_inv]
          calc
            (2 : ℝ) ^ n * 2 * 2 * ((-1 + 1 / Real.sqrt 2) *
                (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * htConjAngle)) -
                2 * Real.cos (2 * (n : ℝ) * htConjAngle))
              = (2 * (-1 + 1 / Real.sqrt 2)) *
                  ((2 : ℝ) ^ n * 2 * (2 * Real.cos (2 * ((n + 1 : ℕ) : ℝ) * htConjAngle))) -
                4 * ((2 : ℝ) ^ n * (2 * Real.cos (2 * (n : ℝ) * htConjAngle))) := by ring
            _ = _ := by rw [h2u]
        rw [hstep, ← ih1.2, ← ih0.2]
        linear_combination ((chebPair (n + 1)).2 : ℝ) * hs2

private theorem chebPair_two_adic (j : ℕ) :
    (∃ p q : ℤ, (chebPair (2 * j + 1)).1 = 2 ^ (j + 1) * p ∧
        (chebPair (2 * j + 1)).2 = 2 ^ j * q ∧ q % 2 = 1) ∧
    (∃ r s : ℤ, (chebPair (2 * j + 2)).1 = 2 ^ (j + 1) * r ∧ r % 2 = 1 ∧
        (chebPair (2 * j + 2)).2 = 2 ^ (j + 1) * s) := by
  induction j with
  | zero =>
    refine ⟨⟨-1, -1, by decide, by decide, by decide⟩, ⟨-1, 2, by decide, by decide, by decide⟩⟩
  | succ j ih =>
    obtain ⟨⟨p, q, hp, hq, hqo⟩, ⟨r, s, hr, hro, hs⟩⟩ := ih
    have h1 : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    have h2 : 2 * (j + 1) + 2 = (2 * j + 2) + 2 := by omega
    have hstep1 : chebPair (2 * (j + 1) + 1) =
        (-2 * (chebPair (2 * j + 2)).1 - 2 * (chebPair (2 * j + 2)).2 - 4 * (chebPair (2 * j + 1)).1,
         -(chebPair (2 * j + 2)).1 - 2 * (chebPair (2 * j + 2)).2 - 4 * (chebPair (2 * j + 1)).2) := by
      rw [h1]; rfl
    have ha3 : (chebPair (2 * (j + 1) + 1)).1 = 2 ^ (j + 2) * (-r - s - 2 * p) := by
      rw [hstep1]; dsimp only; rw [hr, hs, hp, pow_succ]; ring
    have hb3 : (chebPair (2 * (j + 1) + 1)).2 = 2 ^ (j + 1) * (-r - 2 * s - 2 * q) := by
      rw [hstep1]; dsimp only; rw [hr, hs, hq, pow_succ]; ring
    have hq3o : (-r - 2 * s - 2 * q) % 2 = 1 := by omega
    have hstep2 : chebPair (2 * (j + 1) + 2) =
        (-2 * (chebPair (2 * (j + 1) + 1)).1 - 2 * (chebPair (2 * (j + 1) + 1)).2 -
            4 * (chebPair (2 * j + 2)).1,
         -(chebPair (2 * (j + 1) + 1)).1 - 2 * (chebPair (2 * (j + 1) + 1)).2 -
            4 * (chebPair (2 * j + 2)).2) := by
      rw [h2]; rfl
    have ha4 : (chebPair (2 * (j + 1) + 2)).1 =
        2 ^ (j + 2) * (-2 * (-r - s - 2 * p) - (-r - 2 * s - 2 * q) - 2 * r) := by
      rw [hstep2]; dsimp only; rw [ha3, hb3, hr, pow_succ]; ring
    have hb4 : (chebPair (2 * (j + 1) + 2)).2 =
        2 ^ (j + 2) * (-(-r - s - 2 * p) - (-r - 2 * s - 2 * q) - 2 * s) := by
      rw [hstep2]; dsimp only; rw [ha3, hb3, hs, pow_succ]; ring
    have hr4o : (-2 * (-r - s - 2 * p) - (-r - 2 * s - 2 * q) - 2 * r) % 2 = 1 := by omega
    exact ⟨⟨_, _, ha3, hb3, hq3o⟩, ⟨_, _, ha4, hr4o, hb4⟩⟩

private theorem chebPair_norm_ne_zero (k : ℕ) (hk : 1 ≤ k) :
    ((2 : ℤ) ^ (k + 1) - (chebPair k).1) ^ 2 - 2 * (chebPair k).2 ^ 2 ≠ 0 := by
  intro heq
  have hsq : (((2 : ℤ) ^ (k + 1) - (chebPair k).1 : ℤ) : ℝ) ^ 2 =
      2 * ((chebPair k).2 : ℝ) ^ 2 := by
    have : (((2 : ℤ) ^ (k + 1) - (chebPair k).1) ^ 2 : ℤ) = 2 * (chebPair k).2 ^ 2 := by omega
    exact_mod_cast this
  have hb0 : (chebPair k).2 = 0 := by
    by_contra hne
    have hneR : ((chebPair k).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
    have hrat : ((((2 : ℤ) ^ (k + 1) - (chebPair k).1 : ℤ) : ℝ) / ((chebPair k).2 : ℝ)) ^ 2 = 2 := by
      rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hneR)]
    have hsqrt : Real.sqrt 2 = |(((2 : ℤ) ^ (k + 1) - (chebPair k).1 : ℤ) : ℝ) / ((chebPair k).2 : ℝ)| := by
      rw [← hrat, Real.sqrt_sq_eq_abs]
    have hmem : Irrational (Real.sqrt 2) := irrational_sqrt_two
    have hq : ∃ q : ℚ, (q : ℝ) = Real.sqrt 2 := by
      refine ⟨|(((2 : ℤ) ^ (k + 1) - (chebPair k).1 : ℤ) : ℚ) / ((chebPair k).2 : ℚ)|, ?_⟩
      rw [hsqrt]; push_cast; rfl
    obtain ⟨q, hqr⟩ := hq
    exact hmem ⟨q, hqr⟩
  have ha_eq : (chebPair k).1 = (2 : ℤ) ^ (k + 1) := by
    rw [hb0] at heq
    have h0 : ((2 : ℤ) ^ (k + 1) - (chebPair k).1) ^ 2 = 0 := by omega
    have h1 := sq_eq_zero_iff.mp h0
    omega
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hj1 : 1 ≤ j := by omega
    obtain ⟨r, s, hr, hro, _⟩ := (chebPair_two_adic (j - 1)).2
    have hkj : 2 * (j - 1) + 2 = k := by omega
    rw [hkj] at hr
    rw [ha_eq] at hr
    have hpow : (2 : ℤ) ^ (k + 1) = 2 ^ (j - 1 + 1) * (2 ^ (j + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hr
    have h2pos : (2 : ℤ) ^ (j - 1 + 1) ≠ 0 := by positivity
    have hr_eq : (2 : ℤ) ^ (j + 1) = r := mul_left_cancel₀ h2pos hr
    have heven : (2 : ℤ) ^ (j + 1) % 2 = 0 := by
      rw [pow_succ]; omega
    omega
  · obtain ⟨p, q, _, hq, hqo⟩ := (chebPair_two_adic j).1
    have hkj : 2 * j + 1 = k := by omega
    rw [hkj] at hq
    rw [hb0] at hq
    have h2pos : (2 : ℤ) ^ j ≠ 0 := by positivity
    have hq0 : q = 0 := by
      have : (2 : ℤ) ^ j * q = 0 := hq.symm
      rcases mul_eq_zero.mp this with h | h
      · exact (h2pos h).elim
      · exact h
    omega

/-- Explicit Diophantine lower bound for powers of the `R = exp(3πi/8) H T` eigenvalue `z = e^{iθ_1}`:
both the sharp `2^{-(m+2)}` floor and the manuscript's `2^{-(8m+7)}` floor for every `m ≥ 1`. -/
theorem receiver_ht_diophantine_floor (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(8 * (m : ℤ) + 7)) ≤ ‖htEigenvalue ^ m - 1‖ ∧
      (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ‖htEigenvalue ^ m - 1‖ := by
  have hne : ((2 : ℤ) ^ (m + 1) - (chebPair m).1) ^ 2 - 2 * (chebPair m).2 ^ 2 ≠ 0 :=
    chebPair_norm_ne_zero m hm
  have habs_int : (1 : ℤ) ≤ |((2 : ℤ) ^ (m + 1) - (chebPair m).1) ^ 2 - 2 * (chebPair m).2 ^ 2| :=
    Int.one_le_abs hne
  have habs_R : (1 : ℝ) ≤
      |(((2 : ℝ) ^ (m + 1) - ((chebPair m).1 : ℝ)) ^ 2 - 2 * ((chebPair m).2 : ℝ) ^ 2)| := by
    exact_mod_cast habs_int
  have hprod :
      ((2 : ℝ) ^ (m + 1) - ((chebPair m).1 : ℝ)) ^ 2 - 2 * ((chebPair m).2 : ℝ) ^ 2 =
        ((2 : ℝ) ^ (m + 1) - (((chebPair m).1 : ℝ) + ((chebPair m).2 : ℝ) * Real.sqrt 2)) *
          ((2 : ℝ) ^ (m + 1) - (((chebPair m).1 : ℝ) - ((chebPair m).2 : ℝ) * Real.sqrt 2)) := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination ((chebPair m).2 : ℝ) ^ 2 * hs2
  obtain ⟨he1, he2⟩ := chebPair_eval m
  rw [hprod, he1, he2] at habs_R
  have hf1 : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m * (2 * Real.cos (2 * (m : ℝ) * htAngle)) =
      (2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) := by rw [pow_succ]; ring
  have hf2 : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m * (2 * Real.cos (2 * (m : ℝ) * htConjAngle)) =
      (2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htConjAngle)) := by rw [pow_succ]; ring
  rw [hf1, hf2] at habs_R
  have hnn1 : 0 ≤ 1 - Real.cos (2 * (m : ℝ) * htAngle) := by linarith [Real.cos_le_one (2 * (m : ℝ) * htAngle)]
  have hnn2 : 0 ≤ 1 - Real.cos (2 * (m : ℝ) * htConjAngle) := by
    linarith [Real.cos_le_one (2 * (m : ℝ) * htConjAngle)]
  have hle2 : 1 - Real.cos (2 * (m : ℝ) * htConjAngle) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * (m : ℝ) * htConjAngle)]
  have hprod_nn : 0 ≤ (2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) *
      ((2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htConjAngle))) := by positivity
  rw [abs_of_nonneg hprod_nn] at habs_R
  have hcos_lb : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 3) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) := by
    calc
      (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) *
          ((2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htConjAngle))) := habs_R
      _ ≤ (2 : ℝ) ^ (m + 1) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) *
          ((2 : ℝ) ^ (m + 1) * 2) := by gcongr
      _ = (2 : ℝ) ^ (2 * m + 3) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) := by
          have hpow : (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * 2) = (2 : ℝ) ^ (2 * m + 3) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [← hpow]; ring
  have hnorm_sq : ‖htEigenvalue ^ m - 1‖ ^ 2 = 2 * (1 - Real.cos ((m : ℝ) * htAngle)) := by
    unfold htEigenvalue
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (Complex.I * (htAngle : ℂ)) = (((m : ℝ) * htAngle : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * htAngle)
    nlinarith
  have hdouble : 1 - Real.cos (2 * (m : ℝ) * htAngle) ≤ 2 * ‖htEigenvalue ^ m - 1‖ ^ 2 := by
    rw [hnorm_sq, show 2 * (m : ℝ) * htAngle = 2 * ((m : ℝ) * htAngle) by ring, Real.cos_two_mul]
    have hc : -1 ≤ Real.cos ((m : ℝ) * htAngle) := Real.neg_one_le_cos _
    have hc1 : Real.cos ((m : ℝ) * htAngle) ≤ 1 := Real.cos_le_one _
    nlinarith
  have hsq_lb : (1 : ℝ) ≤ ((2 : ℝ) ^ (m + 2) * ‖htEigenvalue ^ m - 1‖) ^ 2 := by
    calc
      (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 3) * (1 - Real.cos (2 * (m : ℝ) * htAngle)) := hcos_lb
      _ ≤ (2 : ℝ) ^ (2 * m + 3) * (2 * ‖htEigenvalue ^ m - 1‖ ^ 2) := by gcongr
      _ = ((2 : ℝ) ^ (m + 2) * ‖htEigenvalue ^ m - 1‖) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have hpow : (2 : ℝ) ^ (2 * m + 3) * 2 = (2 : ℝ) ^ ((m + 2) * 2) := by
            rw [← pow_succ]; congr 1; omega
          rw [← hpow]; ring
  have hprod_lb : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2) * ‖htEigenvalue ^ m - 1‖ := by
    have hnn : 0 ≤ (2 : ℝ) ^ (m + 2) * ‖htEigenvalue ^ m - 1‖ := by positivity
    nlinarith
  have hsharp : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ‖htEigenvalue ^ m - 1‖ := by
    have hzp : (2 : ℝ) ^ ((m : ℤ) + 2) = (2 : ℝ) ^ (m + 2) := by
      have : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
      rw [← this, zpow_natCast]
    rw [_root_.zpow_neg, hzp, inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact hprod_lb
  have hmono : (2 : ℝ) ^ (-(8 * (m : ℤ) + 7)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  exact ⟨hmono.trans hsharp, hsharp⟩

/-! ### Exact `SU(2)` Pauli decomposition of `R = exp(3πi/8) H T`, single-axis mesh, and 7-rotation cover -/

private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private def su2Rot1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (t : ℂ)), 0; 0, Complex.exp (-(Complex.I * (t : ℂ)))]

private def su2Rot2 (β t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin t : ℂ)) •
      (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ)

private theorem su2Rot1_unitary (t : ℝ) : (su2Rot1 t)ᴴ * su2Rot1 t = 1 := by
  have he (x : ℝ) : (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  have he' (x : ℝ) : (starRingEnd ℂ) (Complex.exp (-(Complex.I * (x : ℂ)))) * Complex.exp (-(Complex.I * (x : ℂ))) = 1 := by
    have : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact he (-x)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Rot1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, he, he']

private theorem su2Rot1_det (t : ℝ) : (su2Rot1 t).det = 1 := by
  simp [su2Rot1, Matrix.det_fin_two, ← Complex.exp_add]

private theorem pauli_linear_herm (a b c : ℝ) :
    ((a : ℂ) • pauliX + (b : ℂ) • pauliY + (c : ℂ) • pauliZ)ᴴ =
      (a : ℂ) • pauliX + (b : ℂ) • pauliY + (c : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

private theorem pauli_linear_sq (a b c : ℂ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    (a • pauliX + b • pauliY + c • pauliZ) * (a • pauliX + b • pauliY + c • pauliZ) = 1 := by
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, pauliX, pauliY, pauliZ, Matrix.mul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Fin.zero_ne_one,
      Ne.symm Fin.zero_ne_one, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
  · linear_combination h - b ^ 2 * hi
  · ring
  · ring
  · linear_combination h - b ^ 2 * hi

private theorem su2Rot2_axis_sq (β : ℝ) :
    (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) *
      (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) = 1 := by
  have hsc : ((Real.sin β : ℂ)) ^ 2 + (0 : ℂ) ^ 2 + ((Real.cos β : ℂ)) ^ 2 = 1 := by
    have : (Real.sin β : ℝ) ^ 2 + 0 ^ 2 + (Real.cos β : ℝ) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq β]
    exact_mod_cast this
  simpa using pauli_linear_sq (Real.sin β : ℂ) 0 (Real.cos β : ℂ) hsc

private theorem su2Rot2_unitary (β t : ℝ) : (su2Rot2 β t)ᴴ * su2Rot2 β t = 1 := by
  have hsc : ((Real.cos t : ℂ)) ^ 2 + ((Real.sin t : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have haxisH : (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ)ᴴ =
      ((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ := by
    simpa using pauli_linear_herm (Real.sin β) 0 (Real.cos β)
  unfold su2Rot2
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, haxisH]
  have hc : star (Real.cos t : ℂ) = (Real.cos t : ℂ) := Complex.conj_ofReal _
  have hs : star (Complex.I * (Real.sin t : ℂ)) = -(Complex.I * (Real.sin t : ℂ)) := by
    change (starRingEnd ℂ) (Complex.I * (Real.sin t : ℂ)) = _
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hc, hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, su2Rot2_axis_sq, smul_smul,
    smul_smul, smul_smul, smul_smul]
  have hcancel :
      ((Real.cos t : ℂ) * (Complex.I * (Real.sin t : ℂ))) •
          (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) +
        (-(Complex.I * (Real.sin t : ℂ)) * (Real.cos t : ℂ)) •
          (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) = 0 := by
    rw [← add_smul]; simp [mul_comm]
  have hcoeff : (Real.cos t : ℂ) * (Real.cos t : ℂ) +
      -(Complex.I * (Real.sin t : ℂ)) * (Complex.I * (Real.sin t : ℂ)) = 1 := by
    linear_combination hsc - (Real.sin t : ℂ) ^ 2 * Complex.I_sq
  calc
    ((Real.cos t : ℂ) * (Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((Real.cos t : ℂ) * (Complex.I * (Real.sin t : ℂ))) •
          (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) +
        ((-(Complex.I * (Real.sin t : ℂ)) * (Real.cos t : ℂ)) •
          (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) +
        (-(Complex.I * (Real.sin t : ℂ)) * (Complex.I * (Real.sin t : ℂ))) • 1)
      = ((Real.cos t : ℂ) * (Real.cos t : ℂ) +
          -(Complex.I * (Real.sin t : ℂ)) * (Complex.I * (Real.sin t : ℂ))) • 1 +
        (((Real.cos t : ℂ) * (Complex.I * (Real.sin t : ℂ))) •
          (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) +
        (-(Complex.I * (Real.sin t : ℂ)) * (Real.cos t : ℂ)) •
          (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ)) := by
          rw [add_smul]; abel
    _ = 1 := by rw [hcoeff, hcancel, one_smul, add_zero]

private theorem su2Rot2_det (β t : ℝ) : (su2Rot2 β t).det = 1 := by
  have hsc_t : ((Real.cos t : ℂ)) ^ 2 + ((Real.sin t : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hsc_b : ((Real.sin β : ℂ)) ^ 2 + ((Real.cos β : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq β
  simp only [su2Rot2, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    pauliX, pauliZ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add]
  calc
    ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) * (Real.cos β : ℂ)) *
        ((Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) * ((Real.cos β : ℂ) * -1)) -
      Complex.I * (Real.sin t : ℂ) * (Real.sin β : ℂ) *
        (Complex.I * (Real.sin t : ℂ) * (Real.sin β : ℂ))
      = (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 *
          ((Real.sin β : ℂ) ^ 2 + (Real.cos β : ℂ) ^ 2) := by
          have hi : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination -((Real.sin t : ℂ) ^ 2 * ((Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2)) * hi
    _ = 1 := by rw [hsc_b, mul_one, hsc_t]

private theorem su2_eq_of_first_col (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hAu : Aᴴ * A = 1) (hAd : A.det = 1) (hBu : Bᴴ * B = 1) (hBd : B.det = 1)
    (h0 : A 0 0 = B 0 0) (h1 : A 1 0 = B 1 0) : A = B := by
  have hcol (M : Matrix (Fin 2) (Fin 2) ℂ) (hMu : Mᴴ * M = 1) (hMd : M.det = 1) :
      M 0 1 = -star (M 1 0) ∧ M 1 1 = star (M 0 0) := by
    have hinv : M⁻¹ = Mᴴ := by
      rw [Matrix.inv_eq_left_inv hMu]
    have hadj : M⁻¹ = M.adjugate := by
      rw [Matrix.inv_def, hMd, Ring.inverse_one, one_smul]
    have heq : M.adjugate = Mᴴ := hadj.symm.trans hinv
    have e00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) heq
    have e01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) heq
    simp only [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at e00 e01
    exact ⟨by linear_combination -e01, e00⟩
  obtain ⟨hA01, hA11⟩ := hcol A hAu hAd
  obtain ⟨hB01, hB11⟩ := hcol B hBu hBd
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact h0
  · rw [hA01, hB01, h1]
  · exact h1
  · rw [hA11, hB11, h0]

private theorem su2_align_neg_real (v0 v1 : ℂ) :
    ∃ (φ γ : ℝ),
      Complex.exp (Complex.I * (φ : ℂ)) * v0 =
        Complex.exp (Complex.I * (γ : ℂ)) * (‖v0‖ : ℂ) ∧
      Complex.exp (-(Complex.I * (φ : ℂ))) * v1 =
        Complex.exp (Complex.I * (γ : ℂ)) * (-(‖v1‖ : ℂ)) := by
  have hpolar (z : ℂ) : ∃ θ : ℝ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    refine ⟨z.arg, ?_⟩
    rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨θ0, h0⟩ := hpolar v0
  obtain ⟨θ1, h1⟩ := hpolar v1
  let φ : ℝ := (Real.pi - θ0 + θ1) / 2
  let γ : ℝ := (Real.pi + θ0 + θ1) / 2
  refine ⟨φ, γ, ?_, ?_⟩
  · have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ0 : ℂ)) =
        Complex.exp (Complex.I * (γ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [φ, γ]; push_cast; ring
    conv_lhs => rw [h0]
    calc
      Complex.exp (Complex.I * (φ : ℂ)) * ((‖v0‖ : ℂ) * Complex.exp (Complex.I * (θ0 : ℂ)))
        = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ0 : ℂ))) * (‖v0‖ : ℂ) := by ring
      _ = Complex.exp (Complex.I * (γ : ℂ)) * (‖v0‖ : ℂ) := by rw [hexp]
  · have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (θ1 : ℂ)) =
        -Complex.exp (Complex.I * (γ : ℂ)) := by
      have harg : -(Complex.I * (φ : ℂ)) + Complex.I * (θ1 : ℂ) =
          Complex.I * (γ : ℂ) - Complex.I * (Real.pi : ℂ) := by
        dsimp [φ, γ]; push_cast; ring
      rw [← Complex.exp_add, harg, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ),
        Complex.exp_pi_mul_I]
      ring
    conv_lhs => rw [h1]
    calc
      Complex.exp (-(Complex.I * (φ : ℂ))) * ((‖v1‖ : ℂ) * Complex.exp (Complex.I * (θ1 : ℂ)))
        = (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (θ1 : ℂ))) * (‖v1‖ : ℂ) := by ring
      _ = Complex.exp (Complex.I * (γ : ℂ)) * (-(‖v1‖ : ℂ)) := by rw [hexp]; ring

private theorem su2_rot2_step_norm (β α t : ℝ) :
    ‖(su2Rot2 β t 0 0) * (Real.cos α : ℂ) + (su2Rot2 β t 0 1) * (-(Real.sin α : ℂ))‖ ^ 2 =
      Real.cos t ^ 2 * Real.cos α ^ 2 + Real.sin t ^ 2 * Real.cos (α + β) ^ 2 := by
  have hval : (su2Rot2 β t 0 0) * (Real.cos α : ℂ) + (su2Rot2 β t 0 1) * (-(Real.sin α : ℂ)) =
      ((Real.cos t * Real.cos α : ℝ) : ℂ) +
        Complex.I * ((Real.sin t * Real.cos (α + β) : ℝ) : ℂ) := by
    simp only [su2Rot2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX, pauliZ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.zero_ne_one, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, Real.cos_add]
    push_cast; ring
  rw [hval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, one_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_zero, zero_add]
  ring

set_option maxHeartbeats 800000 in
/-- Constructive 7-rotation two-axis decomposition of EVERY `U ∈ SU(2)` along `(Z, sin β X + cos β Z)`
whenever `π/6 < β < π/3` (so `3 β > π/2`). -/
private theorem su2_seven_rotation_decomp {β : ℝ} (hβ1 : Real.pi / 6 < β) (hβ2 : β < Real.pi / 3)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hUu : Uᴴ * U = 1) (hUd : U.det = 1) :
    ∃ (a4 t3 a3 t2 a2 t1 a0 : ℝ),
      su2Rot1 a4 * su2Rot2 β t3 * su2Rot1 a3 * su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β t1 *
        su2Rot1 a0 = U := by
  have hcol_norm : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) hUu
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_two] at h00
    have hr := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.one_re] at hr
    have hsq (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    change ((starRingEnd ℂ) (U 0 0) * U 0 0).re + ((starRingEnd ℂ) (U 1 0) * U 1 0).re = 1 at hr
    rw [hsq, hsq] at hr
    exact hr
  have hU0_le : ‖U 0 0‖ ≤ 1 := by nlinarith [norm_nonneg (U 0 0), norm_nonneg (U 1 0)]
  let θ : ℝ := Real.arccos ‖U 0 0‖
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le : θ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (norm_nonneg _)
  have hcosθ : Real.cos θ = ‖U 0 0‖ := Real.cos_arccos (by linarith [norm_nonneg (U 0 0)]) hU0_le
  have hsinβ_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  -- Helper: given α ∈ [0, π/2 - β] and target c ∈ [cos(α+β), cos α], pick t ∈ [0, π/2]
  -- achieving cos^2 t * cos^2 α + sin^2 t * cos^2 (α+β) = c^2.
  have hstep_pick (α c : ℝ) (hα0 : 0 ≤ α) (hα1 : α + β ≤ Real.pi / 2)
      (hc1 : Real.cos (α + β) ≤ c) (hc2 : c ≤ Real.cos α) :
      ∃ t : ℝ, Real.cos t ^ 2 * Real.cos α ^ 2 + Real.sin t ^ 2 * Real.cos (α + β) ^ 2 = c ^ 2 := by
    have hca_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hcab_nn : 0 ≤ Real.cos (α + β) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], hα1⟩
    have hlt : Real.cos (α + β) < Real.cos α :=
      Real.strictAntiOn_cos ⟨hα0, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hden : 0 < Real.cos α ^ 2 - Real.cos (α + β) ^ 2 := by nlinarith
    let s2 : ℝ := (Real.cos α ^ 2 - c ^ 2) / (Real.cos α ^ 2 - Real.cos (α + β) ^ 2)
    have hs2_0 : 0 ≤ s2 := div_nonneg (by nlinarith) hden.le
    have hs2_1 : s2 ≤ 1 := (div_le_one hden).mpr (by nlinarith)
    let t : ℝ := Real.arcsin (Real.sqrt s2)
    have hsq_le : Real.sqrt s2 ≤ 1 := by rw [Real.sqrt_le_one]; exact hs2_1
    have hsin : Real.sin t = Real.sqrt s2 := Real.sin_arcsin (by linarith [Real.sqrt_nonneg s2]) hsq_le
    have hsin2 : Real.sin t ^ 2 = s2 := by rw [hsin, Real.sq_sqrt hs2_0]
    have hcos2 : Real.cos t ^ 2 = 1 - s2 := by linarith [Real.sin_sq_add_cos_sq t]
    refine ⟨t, ?_⟩
    rw [hcos2, hsin2]
    dsimp only [s2]
    field_simp [hden.ne']
    ring
  -- Helper: given a unitary W with ‖W 0 0‖ = cos α (α ∈ [0, π/2]), align its first column via su2Rot1
  -- and apply su2Rot2 β t to get a new unitary whose (0,0) norm satisfies su2_rot2_step_norm.
  have hstep_apply (W : Matrix (Fin 2) (Fin 2) ℂ) (hWu : Wᴴ * W = 1) (α : ℝ)
      (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) (hW0 : ‖W 0 0‖ = Real.cos α) (t : ℝ) :
      ∃ a : ℝ, ‖(su2Rot2 β t * su2Rot1 a * W) 0 0‖ ^ 2 =
        Real.cos t ^ 2 * Real.cos α ^ 2 + Real.sin t ^ 2 * Real.cos (α + β) ^ 2 := by
    have hWn : ‖W 0 0‖ ^ 2 + ‖W 1 0‖ ^ 2 = 1 := by
      have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) hWu
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two] at h00
      have hr := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.one_re] at hr
      have hsq (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      change ((starRingEnd ℂ) (W 0 0) * W 0 0).re + ((starRingEnd ℂ) (W 1 0) * W 1 0).re = 1 at hr
      rw [hsq, hsq] at hr
      exact hr
    have hW1 : ‖W 1 0‖ = Real.sin α := by
      have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα0, by linarith [Real.pi_pos]⟩
      have hsq : ‖W 1 0‖ ^ 2 = Real.sin α ^ 2 := by
        have := Real.sin_sq_add_cos_sq α; rw [hW0] at hWn; linarith
      nlinarith [norm_nonneg (W 1 0)]
    obtain ⟨a, γ, ha0, ha1⟩ := su2_align_neg_real (W 0 0) (W 1 0)
    refine ⟨a, ?_⟩
    have hentry : (su2Rot2 β t * su2Rot1 a * W) 0 0 =
        Complex.exp (Complex.I * (γ : ℂ)) *
          ((su2Rot2 β t 0 0) * (Real.cos α : ℂ) + (su2Rot2 β t 0 1) * (-(Real.sin α : ℂ))) := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
      have h0 : (su2Rot1 a * W) 0 0 = Complex.exp (Complex.I * (a : ℂ)) * W 0 0 := by
        simp [su2Rot1, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : (su2Rot1 a * W) 1 0 = Complex.exp (-(Complex.I * (a : ℂ))) * W 1 0 := by
        simp [su2Rot1, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h0, h1, ha0, ha1, hW0, hW1]
      ring
    rw [hentry, norm_mul]
    have hgn : ‖Complex.exp (Complex.I * (γ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hgn, one_mul]
    exact su2_rot2_step_norm β α t
  -- Build W = su2Rot2 β t3 * su2Rot1 a3 * su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β t1 with ‖W 0 0‖ = ‖U 0 0‖
  have hW_exists : ∃ (t3 a3 t2 a2 t1 : ℝ),
      let W := su2Rot2 β t3 * su2Rot1 a3 * su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β t1
      ‖W 0 0‖ = ‖U 0 0‖ := by
    have hrot2_0 (t : ℝ) : ‖su2Rot2 β t 0 0‖ ^ 2 = Real.cos t ^ 2 + Real.sin t ^ 2 * Real.cos β ^ 2 := by
      have h := su2_rot2_step_norm β 0 t
      simp only [Real.cos_zero, Real.sin_zero, zero_add, Complex.ofReal_one, Complex.ofReal_zero,
        neg_zero, mul_one, mul_zero, add_zero, one_pow] at h
      exact h
    by_cases h1 : θ ≤ β
    · obtain ⟨t1, ht1⟩ := hstep_pick 0 (Real.cos θ) le_rfl (by linarith)
        (Real.cos_le_cos_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos]) (by linarith))
        (by rw [Real.cos_zero]; exact Real.cos_le_one θ)
      refine ⟨0, 0, 0, 0, t1, ?_⟩
      have hr0 : su2Rot2 β 0 = 1 := by simp [su2Rot2]
      have hd0 : su2Rot1 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rot1]
      simp only [hr0, hd0, Matrix.one_mul, Matrix.mul_one]
      have hsq : ‖su2Rot2 β t1 0 0‖ ^ 2 = ‖U 0 0‖ ^ 2 := by
        rw [hrot2_0, ← hcosθ]; simpa using ht1
      nlinarith [norm_nonneg (su2Rot2 β t1 0 0), norm_nonneg (U 0 0)]
    · by_cases h2 : θ ≤ 2 * β
      · by_cases h2b : 2 * β ≤ Real.pi / 2
        · -- θ ∈ (β, 2β] and 2β ≤ π/2: step 1 to β via t1 = π/2, step 2 to θ
          have hW1_0 : ‖su2Rot2 β (Real.pi / 2) 0 0‖ = Real.cos β := by
            have hsq := hrot2_0 (Real.pi / 2)
            rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at hsq
            have hcb : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            nlinarith [norm_nonneg (su2Rot2 β (Real.pi / 2) 0 0)]
          obtain ⟨t2, ht2⟩ := hstep_pick β (Real.cos θ) (by linarith [Real.pi_pos]) (by linarith)
            (Real.cos_le_cos_of_nonneg_of_le_pi hθ_nn (by linarith [Real.pi_pos]) (by linarith))
            (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith))
          obtain ⟨a2, ha2⟩ := hstep_apply (su2Rot2 β (Real.pi / 2)) (su2Rot2_unitary β _) β
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hW1_0 t2
          refine ⟨0, 0, t2, a2, Real.pi / 2, ?_⟩
          have hr0 : su2Rot2 β 0 = 1 := by simp [su2Rot2]
          have hd0 : su2Rot1 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rot1]
          simp only [hr0, hd0, Matrix.one_mul, Matrix.mul_one]
          have hsq : ‖(su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β (Real.pi / 2)) 0 0‖ ^ 2 = ‖U 0 0‖ ^ 2 := by
            rw [ha2, ht2, hcosθ]
          nlinarith [norm_nonneg ((su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β (Real.pi / 2)) 0 0),
            norm_nonneg (U 0 0)]
        · -- 2β > π/2 and β < θ ≤ π/2: pick α1 = θ - β ∈ (0, β], step 1 to α1, step 2 with t2 = π/2!
          let α1 : ℝ := θ - β
          obtain ⟨t1, ht1⟩ := hstep_pick 0 (Real.cos α1) le_rfl (by linarith)
            (Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [α1]; linarith) (by linarith [Real.pi_pos])
              (by dsimp [α1]; linarith))
            (by rw [Real.cos_zero]; exact Real.cos_le_one _)
          have hW1_0 : ‖su2Rot2 β t1 0 0‖ = Real.cos α1 := by
            have hsq : ‖su2Rot2 β t1 0 0‖ ^ 2 = Real.cos α1 ^ 2 := by
              rw [hrot2_0]; simpa using ht1
            have hc_nn : 0 ≤ Real.cos α1 := Real.cos_nonneg_of_mem_Icc
              ⟨by dsimp [α1]; linarith [Real.pi_pos], by dsimp [α1]; linarith [Real.pi_pos]⟩
            nlinarith [norm_nonneg (su2Rot2 β t1 0 0)]
          obtain ⟨a2, ha2⟩ := hstep_apply (su2Rot2 β t1) (su2Rot2_unitary β t1) α1
            (by dsimp [α1]; linarith) (by dsimp [α1]; linarith [Real.pi_pos]) hW1_0 (Real.pi / 2)
          refine ⟨0, 0, Real.pi / 2, a2, t1, ?_⟩
          have hr0 : su2Rot2 β 0 = 1 := by simp [su2Rot2]
          have hd0 : su2Rot1 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [su2Rot1]
          simp only [hr0, hd0, Matrix.one_mul, Matrix.mul_one]
          have hsq : ‖(su2Rot2 β (Real.pi / 2) * su2Rot1 a2 * su2Rot2 β t1) 0 0‖ ^ 2 = ‖U 0 0‖ ^ 2 := by
            rw [ha2, Real.cos_pi_div_two, Real.sin_pi_div_two]
            have hadd : α1 + β = θ := by dsimp [α1]; ring
            rw [hadd, hcosθ]; ring
          nlinarith [norm_nonneg ((su2Rot2 β (Real.pi / 2) * su2Rot1 a2 * su2Rot2 β t1) 0 0),
            norm_nonneg (U 0 0)]
      · -- θ > 2β (so α1 = θ - 2β ∈ (0, β) since 3β > π/2 ≥ θ!): 3 steps
        let α1 : ℝ := θ - 2 * β
        have hα1_0 : 0 ≤ α1 := by dsimp [α1]; linarith
        have hα1_le : α1 ≤ β := by dsimp [α1]; linarith
        obtain ⟨t1, ht1⟩ := hstep_pick 0 (Real.cos α1) le_rfl (by linarith)
          (Real.cos_le_cos_of_nonneg_of_le_pi hα1_0 (by linarith [Real.pi_pos]) (by linarith))
          (by rw [Real.cos_zero]; exact Real.cos_le_one _)
        have hW1_0 : ‖su2Rot2 β t1 0 0‖ = Real.cos α1 := by
          have hsq : ‖su2Rot2 β t1 0 0‖ ^ 2 = Real.cos α1 ^ 2 := by rw [hrot2_0]; simpa using ht1
          have hc_nn : 0 ≤ Real.cos α1 := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          nlinarith [norm_nonneg (su2Rot2 β t1 0 0)]
        obtain ⟨a2, ha2⟩ := hstep_apply (su2Rot2 β t1) (su2Rot2_unitary β t1) α1
          hα1_0 (by linarith [Real.pi_pos]) hW1_0 (Real.pi / 2)
        let W2 := su2Rot2 β (Real.pi / 2) * su2Rot1 a2 * su2Rot2 β t1
        have hW2u : W2ᴴ * W2 = 1 := by
          dsimp [W2]
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (su2Rot2 β (Real.pi / 2))ᴴ, su2Rot2_unitary, Matrix.one_mul,
            ← Matrix.mul_assoc (su2Rot1 a2)ᴴ, su2Rot1_unitary, Matrix.one_mul, su2Rot2_unitary]
        have hW2_0 : ‖W2 0 0‖ = Real.cos (α1 + β) := by
          have hsq : ‖W2 0 0‖ ^ 2 = Real.cos (α1 + β) ^ 2 := by
            dsimp [W2]; rw [ha2, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          have hc_nn : 0 ≤ Real.cos (α1 + β) := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos], by dsimp [α1]; linarith [Real.pi_pos]⟩
          nlinarith [norm_nonneg (W2 0 0)]
        obtain ⟨a3, ha3⟩ := hstep_apply W2 hW2u (α1 + β) (by linarith [Real.pi_pos])
          (by dsimp [α1]; linarith [Real.pi_pos]) hW2_0 (Real.pi / 2)
        refine ⟨Real.pi / 2, a3, Real.pi / 2, a2, t1, ?_⟩
        have hsq : ‖(su2Rot2 β (Real.pi / 2) * su2Rot1 a3 * W2) 0 0‖ ^ 2 = ‖U 0 0‖ ^ 2 := by
          rw [ha3, Real.cos_pi_div_two, Real.sin_pi_div_two]
          have hadd : α1 + β + β = θ := by dsimp [α1]; ring
          rw [hadd, hcosθ]; ring
        have heqW : su2Rot2 β (Real.pi / 2) * su2Rot1 a3 * su2Rot2 β (Real.pi / 2) *
            su2Rot1 a2 * su2Rot2 β t1 = su2Rot2 β (Real.pi / 2) * su2Rot1 a3 * W2 := by
          dsimp [W2]; simp only [Matrix.mul_assoc]
        rw [heqW]
        nlinarith [norm_nonneg ((su2Rot2 β (Real.pi / 2) * su2Rot1 a3 * W2) 0 0), norm_nonneg (U 0 0)]
  obtain ⟨t3, a3, t2, a2, t1, hW0⟩ := hW_exists
  let W := su2Rot2 β t3 * su2Rot1 a3 * su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β t1
  have hWu : Wᴴ * W = 1 := by
    dsimp [W]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (su2Rot2 β t3)ᴴ, su2Rot2_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc (su2Rot1 a3)ᴴ, su2Rot1_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc (su2Rot2 β t2)ᴴ, su2Rot2_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc (su2Rot1 a2)ᴴ, su2Rot1_unitary, Matrix.one_mul, su2Rot2_unitary]
  have hWd : W.det = 1 := by
    dsimp [W]
    simp only [Matrix.det_mul, su2Rot1_det, su2Rot2_det, mul_one]
  have hW1 : ‖W 1 0‖ = ‖U 1 0‖ := by
    have hWn : ‖W 0 0‖ ^ 2 + ‖W 1 0‖ ^ 2 = 1 := by
      have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) hWu
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Fin.sum_univ_two] at h00
      have hr := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.one_re] at hr
      have hsq (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      change ((starRingEnd ℂ) (W 0 0) * W 0 0).re + ((starRingEnd ℂ) (W 1 0) * W 1 0).re = 1 at hr
      rw [hsq, hsq] at hr; exact hr
    change ‖W 0 0‖ = ‖U 0 0‖ at hW0
    rw [hW0] at hWn
    nlinarith [norm_nonneg (W 1 0), norm_nonneg (U 1 0)]
  -- Match phases of (0,0) and (1,0) entries via su2Rot1 a4 on left and su2Rot1 a0 on right
  have hphase_match (x y : ℂ) (hxy : ‖x‖ = ‖y‖) :
      ∃ p : ℝ, Complex.exp (Complex.I * (p : ℂ)) * x = y := by
    refine ⟨y.arg - x.arg, ?_⟩
    have hexp : Complex.exp (Complex.I * ((y.arg - x.arg : ℝ) : ℂ)) *
        Complex.exp ((x.arg : ℂ) * Complex.I) = Complex.exp ((y.arg : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      Complex.exp (Complex.I * ((y.arg - x.arg : ℝ) : ℂ)) * x
        = Complex.exp (Complex.I * ((y.arg - x.arg : ℝ) : ℂ)) *
            ((‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖y‖ : ℂ) * (Complex.exp (Complex.I * ((y.arg - x.arg : ℝ) : ℂ)) *
            Complex.exp ((x.arg : ℂ) * Complex.I)) := by rw [hxy]; ring
      _ = (‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) := by rw [hexp]
      _ = y := Complex.norm_mul_exp_arg_mul_I y
  obtain ⟨p0, hp0⟩ := hphase_match (W 0 0) (U 0 0) hW0
  obtain ⟨p1, hp1⟩ := hphase_match (W 1 0) (U 1 0) hW1
  let a4 : ℝ := (p0 - p1) / 2
  let a0 : ℝ := (p0 + p1) / 2
  refine ⟨a4, t3, a3, t2, a2, t1, a0, ?_⟩
  let M := su2Rot1 a4 * W * su2Rot1 a0
  have hMu : Mᴴ * M = 1 := by
    dsimp [M]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (su2Rot1 a4)ᴴ, su2Rot1_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc Wᴴ, hWu, Matrix.one_mul, su2Rot1_unitary]
  have hMd : M.det = 1 := by
    dsimp [M]; simp only [Matrix.det_mul, su2Rot1_det, hWd, mul_one]
  have hM0 : M 0 0 = U 0 0 := by
    dsimp [M]
    simp only [su2Rot1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
    have hsum : Complex.exp (Complex.I * (a4 : ℂ)) * W 0 0 * Complex.exp (Complex.I * (a0 : ℂ)) =
        Complex.exp (Complex.I * (p0 : ℂ)) * W 0 0 := by
      have : Complex.exp (Complex.I * (a4 : ℂ)) * Complex.exp (Complex.I * (a0 : ℂ)) =
          Complex.exp (Complex.I * (p0 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [a4, a0]; push_cast; ring
      calc
        Complex.exp (Complex.I * (a4 : ℂ)) * W 0 0 * Complex.exp (Complex.I * (a0 : ℂ))
          = (Complex.exp (Complex.I * (a4 : ℂ)) * Complex.exp (Complex.I * (a0 : ℂ))) * W 0 0 := by ring
        _ = Complex.exp (Complex.I * (p0 : ℂ)) * W 0 0 := by rw [this]
    rw [hsum, hp0]
  have hM1 : M 1 0 = U 1 0 := by
    dsimp [M]
    simp only [su2Rot1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add]
    have hsum : Complex.exp (-(Complex.I * (a4 : ℂ))) * W 1 0 * Complex.exp (Complex.I * (a0 : ℂ)) =
        Complex.exp (Complex.I * (p1 : ℂ)) * W 1 0 := by
      have : Complex.exp (-(Complex.I * (a4 : ℂ))) * Complex.exp (Complex.I * (a0 : ℂ)) =
          Complex.exp (Complex.I * (p1 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp [a4, a0]; push_cast; ring
      calc
        Complex.exp (-(Complex.I * (a4 : ℂ))) * W 1 0 * Complex.exp (Complex.I * (a0 : ℂ))
          = (Complex.exp (-(Complex.I * (a4 : ℂ))) * Complex.exp (Complex.I * (a0 : ℂ))) * W 1 0 := by ring
        _ = Complex.exp (Complex.I * (p1 : ℂ)) * W 1 0 := by rw [this]
    rw [hsum, hp1]
  have hM_eq : su2Rot1 a4 * su2Rot2 β t3 * su2Rot1 a3 * su2Rot2 β t2 * su2Rot1 a2 * su2Rot2 β t1 *
      su2Rot1 a0 = M := by
    dsimp [M, W]; simp only [Matrix.mul_assoc]
  rw [hM_eq]
  exact su2_eq_of_first_col M U hMu hMd hUu hUd hM0 hM1

/-- Explicit `H`, `T`, and `R = exp(3πi/8) H T` single-qubit word identities. -/
private def htStepWord : List (NativeLetter Unit) :=
  [.single .t (), .single .h ()]

private def htStepInvWord : List (NativeLetter Unit) :=
  [.single .h ()] ++ List.replicate 7 (.single .t ())

private theorem bohr_qubit_single_h :
    (bohr_qubit_word [.single .h ()]).val = OneGate.h.matrix := by
  change (nativeListMatrix [.single .h ()]).submatrix unitBasisEquiv.symm unitBasisEquiv.symm =
    OneGate.h.matrix
  ext i j
  simp only [Matrix.submatrix_apply, nativeListMatrix, List.map_cons, List.map_nil,
    placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
    PlacedGate.matrix, embedSingle, relocate, tensorOnSum, Matrix.kronecker_apply,
    Matrix.one_apply, wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_symm]
  have hsub : (fun w : {w : Unit // w ≠ ()} => (fun _ : Unit => i) w.val) =
      (fun w : {w : Unit // w ≠ ()} => (fun _ : Unit => j) w.val) := by
    funext w; exact (w.property (Subsingleton.elim w.val ())).elim
  rw [if_pos hsub, mul_one]

private theorem bohr_qubit_single_t :
    (bohr_qubit_word [.single .t ()]).val = OneGate.t.matrix := by
  change (nativeListMatrix [.single .t ()]).submatrix unitBasisEquiv.symm unitBasisEquiv.symm =
    OneGate.t.matrix
  ext i j
  simp only [Matrix.submatrix_apply, nativeListMatrix, List.map_cons, List.map_nil,
    placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
    PlacedGate.matrix, embedSingle, relocate, tensorOnSum, Matrix.kronecker_apply,
    Matrix.one_apply, wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_symm]
  have hsub : (fun w : {w : Unit // w ≠ ()} => (fun _ : Unit => i) w.val) =
      (fun w : {w : Unit // w ≠ ()} => (fun _ : Unit => j) w.val) := by
    funext w; exact (w.property (Subsingleton.elim w.val ())).elim
  rw [if_pos hsub, mul_one]

private theorem bohr_qubit_append_val (a b : List (NativeLetter Unit)) :
    (bohr_qubit_word (a ++ b)).val = (bohr_qubit_word b).val * (bohr_qubit_word a).val := by
  change (nativeListMatrix (a ++ b)).submatrix unitBasisEquiv.symm unitBasisEquiv.symm =
    (nativeListMatrix b).submatrix unitBasisEquiv.symm unitBasisEquiv.symm *
      (nativeListMatrix a).submatrix unitBasisEquiv.symm unitBasisEquiv.symm
  rw [native_list_append, Matrix.submatrix_mul_equiv]

private theorem htStepWord_val :
    (bohr_qubit_word htStepWord).val = OneGate.h.matrix * OneGate.t.matrix := by
  have h : htStepWord = [.single .t ()] ++ [.single .h ()] := rfl
  rw [h, bohr_qubit_append_val, bohr_qubit_single_h, bohr_qubit_single_t]

private theorem htStepInvWord_val :
    (bohr_qubit_word htStepInvWord).val = (OneGate.h.matrix * OneGate.t.matrix)ᴴ := by
  have hrep : (bohr_qubit_word (List.replicate 7 (.single .t ()))).val = OneGate.t.matrix ^ 7 := by
    have h7 : List.replicate 7 (NativeLetter.single NativeSingle.t ()) =
        [.single .t ()] ++ [.single .t ()] ++ [.single .t ()] ++ [.single .t ()] ++
          [.single .t ()] ++ [.single .t ()] ++ [.single .t ()] := rfl
    rw [h7]
    simp only [bohr_qubit_append_val, bohr_qubit_single_t]
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  rw [htStepInvWord, bohr_qubit_append_val, hrep, bohr_qubit_single_h, Matrix.conjTranspose_mul,
    native_t_inverse]
  have hH : OneGate.h.matrixᴴ = OneGate.h.matrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OneGate.matrix, SingleClifford.matrix, Matrix.conjTranspose_apply,
        hadamardCoefficient_star]
  rw [hH]

private theorem ht_exp_pi_div_4 :
    hadamardCoefficient * (1 + Complex.I) = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold hadamardCoefficient
  push_cast
  field_simp [hs2]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ring_nf; rw [h2]; ring

set_option maxHeartbeats 800000 in
private theorem ht_su2_pauli_form :
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) • (OneGate.h.matrix * OneGate.t.matrix)
    let c8 : ℝ := Real.cos (Real.pi / 8)
    let s8 : ℝ := Real.sin (Real.pi / 8)
    let n1 : ℝ × ℝ × ℝ := (c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2),
      -s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2), c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2))
    let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
      (n1.1 : ℂ) • pauliX + (n1.2.1 : ℂ) • pauliY + (n1.2.2 : ℂ) • pauliZ
    R = ((Real.cos htAngle : ℂ)) • 1 + (Complex.I * (Real.sin htAngle : ℂ)) • A1 ∧
      A1ᴴ = A1 ∧ A1 * A1 = 1 := by
  dsimp only
  set c8 : ℝ := Real.cos (Real.pi / 8)
  set s8 : ℝ := Real.sin (Real.pi / 8)
  have hcs : c8 ^ 2 + s8 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc8_pos : 0 < c8 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs8_pos : 0 < s8 := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h2cs : 2 * c8 ^ 2 + s8 ^ 2 = 1 + c8 ^ 2 := by linarith
  have hcos_2 : Real.cos (Real.pi / 4) = 2 * c8 ^ 2 - 1 := by
    have : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
    rw [this, Real.cos_two_mul]
  have hsin_2 : Real.cos (Real.pi / 4) = 1 - 2 * s8 ^ 2 := by linarith [hcos_2, hcs]
  have hc4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs8_sq : s8 ^ 2 = (1 - 1 / Real.sqrt 2) / 2 := by linarith
  have hc8_sq : c8 ^ 2 = (1 + 1 / Real.sqrt 2) / 2 := by linarith
  have hden_pos : 0 < Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hcosθ : Real.cos htAngle = s8 / Real.sqrt 2 := by
    rw [htAngle_cos]
    have hsq : (Real.sqrt (1 - 1 / Real.sqrt 2) / 2) ^ 2 = (s8 / Real.sqrt 2) ^ 2 := by
      have hnn : 0 ≤ 1 - 1 / Real.sqrt 2 := by nlinarith
      rw [div_pow, div_pow, Real.sq_sqrt hnn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs8_sq]
      ring
    nlinarith [Real.sqrt_nonneg (1 - 1 / Real.sqrt 2),
      div_nonneg hs8_pos.le (Real.sqrt_nonneg 2)]
  have hsinθ : Real.sin htAngle = Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) / Real.sqrt 2 := by
    have hsnn : 0 ≤ Real.sin htAngle := Real.sin_nonneg_of_mem_Icc
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hsq : Real.sin htAngle ^ 2 = (Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := Real.sin_sq_add_cos_sq htAngle
      rw [hcosθ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      linarith
    nlinarith [div_nonneg hden_pos.le (Real.sqrt_nonneg 2)]
  have hn_sq : (c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)) ^ 2 +
      (-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)) ^ 2 +
      (c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)) ^ 2 = 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp [(by nlinarith : 2 * c8 ^ 2 + s8 ^ 2 ≠ 0)]; ring
  have hA1H : (((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliX +
      ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliY +
      ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliZ)ᴴ =
      ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliX +
      ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliY +
      ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliZ :=
    pauli_linear_herm _ _ _
  have hA1_sq : (((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliX +
      ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliY +
      ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliZ) *
      (((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliX +
      ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliY +
      ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) • pauliZ) = 1 :=
    pauli_linear_sq _ _ _ (by exact_mod_cast hn_sq)
  refine ⟨?_, hA1H, hA1_sq⟩
  have h38 : Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) = (s8 : ℂ) + Complex.I * (c8 : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1 : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
    rw [h1, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    ring
  have h58 : Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = -(s8 : ℂ) + Complex.I * (c8 : ℂ) := by
    rw [← Complex.exp_add]
    have harg : Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        ((5 * Real.pi / 8 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1 : 5 * Real.pi / 8 = Real.pi / 8 + Real.pi / 2 := by ring
    rw [h1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    dsimp only [c8, s8]; push_cast; ring
  have hsin_mul : (Real.sin htAngle : ℂ) * ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) =
      hadamardCoefficient * (c8 : ℂ) := by
    rw [hsinθ]; unfold hadamardCoefficient
    have hd : ((Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    push_cast; field_simp [hd]
  have hsin_mul_s : (Real.sin htAngle : ℂ) * ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) =
      -(hadamardCoefficient * (s8 : ℂ)) := by
    rw [hsinθ]; unfold hadamardCoefficient
    have hd : ((Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    push_cast; field_simp [hd]
  have hcos_mul : (Real.cos htAngle : ℂ) = hadamardCoefficient * (s8 : ℂ) := by
    rw [hcosθ]; unfold hadamardCoefficient; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, OneGate.matrix, SingleClifford.matrix, tMatrix,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, pauliX, pauliY,
      pauliZ, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add]
  · rw [h38, hcos_mul, mul_assoc, hsin_mul]; ring
  · rw [ht_exp_pi_div_4, mul_comm hadamardCoefficient, ← mul_assoc, h58]
    calc
      (-(s8 : ℂ) + Complex.I * (c8 : ℂ)) * hadamardCoefficient
        = Complex.I * (hadamardCoefficient * (c8 : ℂ)) +
            Complex.I * (-(hadamardCoefficient * (s8 : ℂ))) * (-Complex.I) := by
              have hi : Complex.I ^ 2 = -1 := Complex.I_sq
              linear_combination -(hadamardCoefficient * (s8 : ℂ)) * hi
      _ = Complex.I * ((Real.sin htAngle : ℂ) * ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) +
            (Real.sin htAngle : ℂ) * ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) * (-Complex.I)) := by
              rw [hsin_mul, hsin_mul_s]; ring
      _ = _ := by ring
  · rw [h38]
    calc
      ((s8 : ℂ) + Complex.I * (c8 : ℂ)) * hadamardCoefficient
        = Complex.I * (hadamardCoefficient * (c8 : ℂ)) +
            Complex.I * (-(hadamardCoefficient * (s8 : ℂ))) * Complex.I := by
              have hi : Complex.I ^ 2 = -1 := Complex.I_sq
              linear_combination (hadamardCoefficient * (s8 : ℂ)) * hi
      _ = Complex.I * ((Real.sin htAngle : ℂ) * ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) +
            (Real.sin htAngle : ℂ) * ((-s8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) * Complex.I) := by
              rw [hsin_mul, hsin_mul_s]; ring
      _ = _ := by ring
  · rw [ht_exp_pi_div_4]
    have hmul : Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) *
        (-hadamardCoefficient * Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
        -(Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) * hadamardCoefficient := by ring
    rw [hmul, h58, hcos_mul,
      show Complex.I * (Real.sin htAngle : ℂ) * (((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ) * -1) =
        -Complex.I * ((Real.sin htAngle : ℂ) * ((c8 / Real.sqrt (2 * c8 ^ 2 + s8 ^ 2) : ℝ) : ℂ)) by ring,
      hsin_mul]; ring

private theorem hadamard_conj_pauliX :
    OneGate.h.matrix * pauliX * OneGate.h.matrix = pauliZ := by
  have h2 : 2 * (hadamardCoefficient * hadamardCoefficient) = 1 := by
    have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
      simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
    rw [hh]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, pauliX, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    (first | ring1 | linear_combination h2 | linear_combination -h2)

private theorem hadamard_conj_pauliY :
    OneGate.h.matrix * pauliY * OneGate.h.matrix = -pauliY := by
  have h2 : 2 * (hadamardCoefficient * hadamardCoefficient) = 1 := by
    have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
      simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
    rw [hh]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, pauliY, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    (first | ring1 | linear_combination Complex.I * h2 | linear_combination -Complex.I * h2)

private theorem hadamard_conj_pauliZ :
    OneGate.h.matrix * pauliZ * OneGate.h.matrix = pauliX := by
  have h2 : 2 * (hadamardCoefficient * hadamardCoefficient) = 1 := by
    have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
      simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
    rw [hh]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, pauliX, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    (first | ring1 | linear_combination h2)

private theorem su2_diag_pauli_axis (nx ny nz : ℝ) (hn : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1)
    (hnz : 0 < nz) :
    let d : ℝ := Real.sqrt (2 * (1 + nz))
    let u0 : ℂ := (((1 + nz) / d : ℝ) : ℂ)
    let u1 : ℂ := ((nx / d : ℝ) : ℂ) + Complex.I * ((ny / d : ℝ) : ℂ)
    let C0 : Matrix (Fin 2) (Fin 2) ℂ := !![u0, -star u1; u1, star u0]
    let A1 : Matrix (Fin 2) (Fin 2) ℂ := (nx : ℂ) • pauliX + (ny : ℂ) • pauliY + (nz : ℂ) • pauliZ
    C0ᴴ * C0 = 1 ∧ C0ᴴ * A1 * C0 = pauliZ := by
  dsimp only
  let d : ℝ := Real.sqrt (2 * (1 + nz))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = 2 * (1 + nz) := Real.sq_sqrt (by linarith)
  let u0 : ℂ := (((1 + nz) / d : ℝ) : ℂ)
  let u1 : ℂ := ((nx / d : ℝ) : ℂ) + Complex.I * ((ny / d : ℝ) : ℂ)
  let C0 : Matrix (Fin 2) (Fin 2) ℂ := !![u0, -star u1; u1, star u0]
  have hu_norm : (starRingEnd ℂ) u0 * u0 + (starRingEnd ℂ) u1 * u1 = 1 := by
    dsimp [u0, u1]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    have hreal : ((1 + nz) / d) ^ 2 + (nx / d) ^ 2 + (ny / d) ^ 2 = 1 := by
      calc
        ((1 + nz) / d) ^ 2 + (nx / d) ^ 2 + (ny / d) ^ 2
          = ((1 + nz) ^ 2 + nx ^ 2 + ny ^ 2) / d ^ 2 := by ring
        _ = (2 * (1 + nz)) / (2 * (1 + nz)) := by rw [hd_sq]; congr 1; nlinarith [hn]
        _ = 1 := div_self (by linarith)
    have hC : (((1 + nz) / d : ℝ) : ℂ) ^ 2 + ((nx / d : ℝ) : ℂ) ^ 2 + ((ny / d : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast hreal
    linear_combination hC - ((ny / d : ℝ) : ℂ) ^ 2 * hi
  have hC0u : C0ᴴ * C0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact hu_norm
    · ring
    · ring
    · linear_combination hu_norm
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := (nx : ℂ) • pauliX + (ny : ℂ) • pauliY + (nz : ℂ) • pauliZ
  have hinter : A1 * C0 = C0 * pauliZ := by
    have hdC_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hnC : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast hn
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A1, C0, u0, u1, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two];
       field_simp [hdC_ne];
       first
       | ring1
       | linear_combination (hnC - (ny : ℂ) ^ 2 * hi)
       | linear_combination -(hnC - (ny : ℂ) ^ 2 * hi))
  exact ⟨hC0u, by rw [Matrix.mul_assoc, hinter, ← Matrix.mul_assoc, hC0u, Matrix.one_mul]⟩

set_option maxHeartbeats 600000 in
/-- Exact change-of-basis unitary `C ∈ SU(2)` mapping the axes `(A_1, H A_1 H)` to
`(Z, sin β_ax X + cos β_ax Z)` with `cos β_ax = (3 + 8√2)/17` and `π/6 < β_ax < π/3`. -/
private theorem ht_two_axis_conjugation :
    let c8 : ℝ := Real.cos (Real.pi / 8)
    let s8 : ℝ := Real.sin (Real.pi / 8)
    let r : ℝ := Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)
    let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
      ((c8 / r : ℝ) : ℂ) • pauliX + ((-s8 / r : ℝ) : ℂ) • pauliY + ((c8 / r : ℝ) : ℂ) • pauliZ
    let A2 : Matrix (Fin 2) (Fin 2) ℂ := OneGate.h.matrix * A1 * OneGate.h.matrix
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (β : ℝ),
      Cᴴ * C = 1 ∧ Real.pi / 6 < β ∧ β < Real.pi / 3 ∧
        Real.cos β = (3 + 8 * Real.sqrt 2) / 17 ∧
        Cᴴ * A1 * C = pauliZ ∧
        Cᴴ * A2 * C = ((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ := by
  dsimp only
  set c8 : ℝ := Real.cos (Real.pi / 8)
  set s8 : ℝ := Real.sin (Real.pi / 8)
  set r : ℝ := Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)
  have hcs : c8 ^ 2 + s8 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc8_pos : 0 < c8 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs8_pos : 0 < s8 := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcos_2 : Real.cos (Real.pi / 4) = 2 * c8 ^ 2 - 1 := by
    have : Real.pi / 4 = 2 * (Real.pi / 8) := by ring
    rw [this, Real.cos_two_mul]
  have hs8_sq : s8 ^ 2 = (1 - 1 / Real.sqrt 2) / 2 := by linarith
  have hc8_sq : c8 ^ 2 = (1 + 1 / Real.sqrt 2) / 2 := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 2 * c8 ^ 2 + s8 ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcos_eq : (2 * c8 ^ 2 - s8 ^ 2) / (2 * c8 ^ 2 + s8 ^ 2) = (3 + 8 * Real.sqrt 2) / 17 := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hden_ne : 2 * c8 ^ 2 + s8 ^ 2 ≠ 0 := by nlinarith
    rw [div_eq_div_iff hden_ne (by norm_num), hc8_sq, hs8_sq]
    field_simp [hs2_ne]
    nlinarith [hs2]
  -- Bounds on cos β = (3 + 8√2)/17: cos(π/3) = 1/2 < (3 + 8√2)/17 < √3/2 = cos(π/6)
  have hcb_gt : (1 / 2 : ℝ) < (3 + 8 * Real.sqrt 2) / 17 := by
    have : (1 : ℝ) < Real.sqrt 2 := sqrt2_bounds.1
    linarith
  have hcb_lt : (3 + 8 * Real.sqrt 2) / 17 < Real.sqrt 3 / 2 := by
    -- (6 + 16√2)^2 = 36 + 512 + 192√2 = 548 + 192√2 < 548 + 192 * 1.5 = 836 < 867 = 3 * 17^2!
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq : ((3 + 8 * Real.sqrt 2) / 17) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  let β : ℝ := Real.arccos ((3 + 8 * Real.sqrt 2) / 17)
  have hcosβ : Real.cos β = (3 + 8 * Real.sqrt 2) / 17 := by
    have hs3_le : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact Real.cos_arccos (by linarith) (by linarith)
  have hβ_lt : β < Real.pi / 3 := by
    by_contra hle; push_neg at hle
    have hcos_le : Real.cos β ≤ Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hle
    rw [Real.cos_pi_div_three, hcosβ] at hcos_le; linarith
  have hβ_gt : Real.pi / 6 < β := by
    by_contra hle; push_neg at hle
    have hcos_le : Real.cos (Real.pi / 6) ≤ Real.cos β :=
      Real.strictAntiOn_cos.antitoneOn ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle
    rw [Real.cos_pi_div_six, hcosβ] at hcos_le; linarith
  -- Explicitly construct C0 ∈ SU(2) diagonalizing A1 = nx X + ny Y + nz Z
  set nx : ℝ := c8 / r
  set ny : ℝ := -s8 / r
  set nz : ℝ := c8 / r
  have hnz_pos : 0 < nz := div_pos hc8_pos hr_pos
  have hn_norm : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1 := by
    dsimp [nx, ny, nz]; rw [div_pow, div_pow, hr_sq]
    field_simp [(by nlinarith : 2 * c8 ^ 2 + s8 ^ 2 ≠ 0)]; ring
  let d : ℝ := Real.sqrt (2 * (1 + nz))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = 2 * (1 + nz) := Real.sq_sqrt (by linarith)
  let u0 : ℂ := (((1 + nz) / d : ℝ) : ℂ)
  let u1 : ℂ := ((nx / d : ℝ) : ℂ) + Complex.I * ((ny / d : ℝ) : ℂ)
  let C0 : Matrix (Fin 2) (Fin 2) ℂ := !![u0, -star u1; u1, star u0]
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := (nx : ℂ) • pauliX + (ny : ℂ) • pauliY + (nz : ℂ) • pauliZ
  obtain ⟨hC0u, hA1_C0⟩ := su2_diag_pauli_axis nx ny nz hn_norm hnz_pos
  -- Now inspect A2 = H * A1 * H = nx X - ny Y + nz Z
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := OneGate.h.matrix * A1 * OneGate.h.matrix
  have hA2_pauli : A2 = (nx : ℂ) • pauliX + ((-ny : ℝ) : ℂ) • pauliY + (nz : ℂ) • pauliZ := by
    have hnxz : (nx : ℂ) = (nz : ℂ) := rfl
    calc
      A2 = (nx : ℂ) • (OneGate.h.matrix * pauliX * OneGate.h.matrix) +
          (ny : ℂ) • (OneGate.h.matrix * pauliY * OneGate.h.matrix) +
          (nz : ℂ) • (OneGate.h.matrix * pauliZ * OneGate.h.matrix) := by
            dsimp only [A2, A1]
            rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
              Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
      _ = (nx : ℂ) • pauliZ + (ny : ℂ) • (-pauliY) + (nz : ℂ) • pauliX := by
            rw [hadamard_conj_pauliX, hadamard_conj_pauliY, hadamard_conj_pauliZ]
      _ = (nx : ℂ) • pauliX + ((-ny : ℝ) : ℂ) • pauliY + (nz : ℂ) • pauliZ := by
            rw [hnxz, smul_neg, Complex.ofReal_neg, neg_smul]; abel
  -- Conjugating A2 by C0 gives a traceless Hermitian unitary M = C0ᴴ * A2 * C0 with M 0 0 = cos β
  let M : Matrix (Fin 2) (Fin 2) ℂ := C0ᴴ * A2 * C0
  have hMH : Mᴴ = M := by
    dsimp [M]
    have hA2H : A2ᴴ = A2 := by rw [hA2_pauli]; exact pauli_linear_herm nx (-ny) nz
    simp [Matrix.conjTranspose_mul, hA2H, Matrix.mul_assoc]
  have hMsq : M * M = 1 := by
    have hA2sq : A2 * A2 = 1 := by
      have hC : (nx : ℂ) ^ 2 + ((-ny : ℝ) : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by
        push_cast; exact_mod_cast (by linarith [hn_norm] : nx ^ 2 + (-ny) ^ 2 + nz ^ 2 = 1)
      rw [hA2_pauli]; exact pauli_linear_sq _ _ _ hC
    have hC0u' : C0 * C0ᴴ = 1 := mul_eq_one_comm.mp hC0u
    dsimp [M]
    calc
      C0ᴴ * A2 * C0 * (C0ᴴ * A2 * C0)
        = C0ᴴ * A2 * (C0 * C0ᴴ) * A2 * C0 := by simp only [Matrix.mul_assoc]
      _ = C0ᴴ * (A2 * A2) * C0 := by rw [hC0u', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA2sq, Matrix.mul_one, hC0u]
  have hMtr : Matrix.trace M = 0 := by
    have hC0u' : C0 * C0ᴴ = 1 := mul_eq_one_comm.mp hC0u
    change Matrix.trace (C0ᴴ * A2 * C0) = 0
    rw [Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hC0u', Matrix.one_mul]
    change A2.trace = 0
    rw [hA2_pauli]
    simp [Matrix.trace, Fin.sum_univ_two, pauliX, pauliY, pauliZ]
  have hM00 : M 0 0 = (Real.cos β : ℂ) := by
    have htr_prod : Matrix.trace (pauliZ * M) = 2 * (Real.cos β : ℂ) := by
      have hC0u' : C0 * C0ᴴ = 1 := mul_eq_one_comm.mp hC0u
      have h1 : Matrix.trace (pauliZ * M) = Matrix.trace (A1 * A2) := by
        rw [← hA1_C0]; change Matrix.trace (C0ᴴ * A1 * C0 * (C0ᴴ * A2 * C0)) = _
        calc
          Matrix.trace (C0ᴴ * A1 * C0 * (C0ᴴ * A2 * C0))
            = Matrix.trace (C0ᴴ * A1 * (C0 * C0ᴴ) * A2 * C0) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((C0 * C0ᴴ) * (A1 * A2)) := by
                rw [hC0u', Matrix.mul_one, Matrix.trace_mul_cycle]
                congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc, hC0u']
          _ = Matrix.trace (A1 * A2) := by rw [hC0u', Matrix.one_mul]
      rw [h1, hA2_pauli]
      have hdot : nx * nx - ny * ny + nz * nz = Real.cos β := by
        rw [hcosβ, ← hcos_eq]; dsimp [nx, ny, nz]
        rw [show (c8 / r) * (c8 / r) - (-s8 / r) * (-s8 / r) + (c8 / r) * (c8 / r) =
            (2 * c8 ^ 2 - s8 ^ 2) / r ^ 2 by ring, hr_sq]
      have hdotC : (nx : ℂ) * (nx : ℂ) - (ny : ℂ) * (ny : ℂ) + (nz : ℂ) * (nz : ℂ) = (Real.cos β : ℂ) := by
        exact_mod_cast hdot
      simp only [A1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
        pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Complex.ofReal_neg]
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination 2 * hdotC + 2 * (ny : ℂ) ^ 2 * hi
    have htr2 : Matrix.trace (pauliZ * M) = M 0 0 - M 1 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have htr0 : M 0 0 + M 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hMtr
    linear_combination (htr_prod - htr2 + htr0) / 2
  have hM11 : M 1 1 = -(Real.cos β : ℂ) := by
    have htr0 : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hMtr
    linear_combination htr0 - hM00
  have hM10 : M 1 0 = star (M 0 1) := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0) hMH
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hM01_norm : ‖M 0 1‖ = Real.sin β := by
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) hMsq
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte, Fin.sum_univ_two] at h00
    rw [hM00, hM10] at h00
    have hre := congrArg Complex.re h00
    have hmul : (M 0 1 * star (M 0 1)).re = ‖M 0 1‖ ^ 2 := by
      rw [mul_comm]; change ((starRingEnd ℂ) (M 0 1) * M 0 1).re = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, Complex.one_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    rw [hmul] at hre
    have hsnn : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsc := Real.sin_sq_add_cos_sq β
    have hsq : ‖M 0 1‖ ^ 2 = Real.sin β ^ 2 := by
      have hre' : Real.cos β ^ 2 + ‖M 0 1‖ ^ 2 = 1 := by linarith [hre]
      linarith [hre', hsc]
    exact (sq_eq_sq₀ (norm_nonneg _) hsnn).mp hsq
  -- Rotate M 0 1 to positive real sin β via su2Rot1 φ
  let φ : ℝ := (M 0 1).arg / 2
  let C : Matrix (Fin 2) (Fin 2) ℂ := C0 * su2Rot1 φ
  refine ⟨C, β, ?_, hβ_gt, hβ_lt, hcosβ, ?_, ?_⟩
  · dsimp [C]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C0ᴴ, hC0u, Matrix.one_mul, su2Rot1_unitary]
  · dsimp [C]
    calc
      (C0 * su2Rot1 φ)ᴴ * A1 * (C0 * su2Rot1 φ)
        = (su2Rot1 φ)ᴴ * (C0ᴴ * A1 * C0) * su2Rot1 φ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (su2Rot1 φ)ᴴ * pauliZ * su2Rot1 φ := by rw [hA1_C0]
      _ = pauliZ := by
        have hcomm : pauliZ * su2Rot1 φ = su2Rot1 φ * pauliZ := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, su2Rot1, Matrix.mul_apply, Fin.sum_univ_two]
        rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, su2Rot1_unitary, Matrix.one_mul]
  · dsimp [C]
    have hconj : (C0 * su2Rot1 φ)ᴴ * A2 * (C0 * su2Rot1 φ) = (su2Rot1 φ)ᴴ * M * su2Rot1 φ := by
      dsimp [M]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change (C0 * su2Rot1 φ)ᴴ * A2 * (C0 * su2Rot1 φ) = _
    rw [hconj]
    have he1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      change (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) * _ = 1
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
    have he2 : star (Complex.exp (-(Complex.I * (φ : ℂ)))) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
      have : -(Complex.I * (φ : ℂ)) = Complex.I * ((-φ : ℝ) : ℂ) := by push_cast; ring
      rw [this]; change (starRingEnd ℂ) _ * _ = 1
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]; simp
    have hrot01 : star (Complex.exp (Complex.I * (φ : ℂ))) * M 0 1 *
        Complex.exp (-(Complex.I * (φ : ℂ))) = (Real.sin β : ℂ) := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I (M 0 1)
      rw [hM01_norm] at hpolar
      rw [← hpolar]
      have hs : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
        change (starRingEnd ℂ) _ = _
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
      rw [hs]
      have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (((M 0 1).arg : ℂ) * Complex.I) *
          Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have h0 : -(Complex.I * (φ : ℂ)) + ((M 0 1).arg : ℂ) * Complex.I + -(Complex.I * (φ : ℂ)) = 0 := by
          dsimp [φ]; push_cast; ring
        rw [h0, Complex.exp_zero]
      calc
        Complex.exp (-(Complex.I * (φ : ℂ))) *
            ((Real.sin β : ℂ) * Complex.exp (((M 0 1).arg : ℂ) * Complex.I)) *
            Complex.exp (-(Complex.I * (φ : ℂ)))
          = (Real.sin β : ℂ) * (Complex.exp (-(Complex.I * (φ : ℂ))) *
              Complex.exp (((M 0 1).arg : ℂ) * Complex.I) *
              Complex.exp (-(Complex.I * (φ : ℂ)))) := by ring
        _ = (Real.sin β : ℂ) := by rw [hexp, mul_one]
    have hrot10 : star (Complex.exp (-(Complex.I * (φ : ℂ)))) * M 1 0 *
        Complex.exp (Complex.I * (φ : ℂ)) = (Real.sin β : ℂ) := by
      have hc := congrArg star hrot01
      simp only [StarMul.star_mul, star_star] at hc
      have hsr : star (Real.sin β : ℂ) = (Real.sin β : ℂ) := Complex.conj_ofReal _
      rw [hsr] at hc
      rw [hM10]
      linear_combination hc
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, su2Rot1, pauliX, pauliZ, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        star_zero, Complex.real_smul, mul_zero, zero_mul, add_zero, zero_add, mul_one,
        hM00, hM11]
    · calc
        star (Complex.exp (Complex.I * (φ : ℂ))) * (Real.cos β : ℂ) *
            Complex.exp (Complex.I * (φ : ℂ))
          = (star (Complex.exp (Complex.I * (φ : ℂ))) *
              Complex.exp (Complex.I * (φ : ℂ))) * (Real.cos β : ℂ) := by ring
        _ = (Real.cos β : ℂ) := by rw [he1, one_mul]
    · exact hrot01
    · exact hrot10
    · calc
        star (Complex.exp (-(Complex.I * (φ : ℂ)))) * -(Real.cos β : ℂ) *
            Complex.exp (-(Complex.I * (φ : ℂ)))
          = (star (Complex.exp (-(Complex.I * (φ : ℂ)))) *
              Complex.exp (-(Complex.I * (φ : ℂ)))) * -(Real.cos β : ℂ) := by ring
        _ = (Real.cos β : ℂ) * -1 := by rw [he2, one_mul]; ring

/-- Predicate asserting that a native letter is strictly `H` or `T` (never `S` or `CX`). -/
def isHTLetter {W : Type} : NativeLetter W → Prop
  | .single .h _ => True
  | .single .t _ => True
  | _ => False

set_option maxHeartbeats 800000 in
/-- Explicit single-axis `{H, T}` approximation of `exp(i α A_1)` to operator norm `< 2π / Q` in
word length at most `8 * Q * 2^(8 * Q + 11)` via pigeonhole + `receiver_ht_diophantine_floor`. -/
private theorem ht_single_axis_mesh (Q : ℕ) (hQ : 1 ≤ Q) (α : ℝ) :
    let c8 : ℝ := Real.cos (Real.pi / 8)
    let s8 : ℝ := Real.sin (Real.pi / 8)
    let r : ℝ := Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)
    let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
      ((c8 / r : ℝ) : ℂ) • pauliX + ((-s8 / r : ℝ) : ℂ) • pauliY + ((c8 / r : ℝ) : ℂ) • pauliZ
    ∃ (w : List (NativeLetter Unit)) (z : ℂ),
      (∀ g ∈ w, isHTLetter g) ∧
      ‖z‖ = 1 ∧ w.length ≤ 8 * Q * 2 ^ (8 * Q + 11) ∧
        ‖(bohr_qubit_word w).val -
          z • (((Real.cos α : ℂ)) • 1 + (Complex.I * (Real.sin α : ℂ)) • A1)‖ <
          2 * Real.pi / (Q : ℝ) := by
  dsimp only
  set c8 : ℝ := Real.cos (Real.pi / 8)
  set s8 : ℝ := Real.sin (Real.pi / 8)
  set r : ℝ := Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)
  set A1 : Matrix (Fin 2) (Fin 2) ℂ :=
    ((c8 / r : ℝ) : ℂ) • pauliX + ((-s8 / r : ℝ) : ℂ) • pauliY + ((c8 / r : ℝ) : ℂ) • pauliZ
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  -- Map each j ∈ Fin (Q + 1) to its bin floor(Q * frac(j * htAngle / (2π))) ∈ Fin Q
  let frac (j : ℕ) : ℝ := Int.fract ((j : ℝ) * htAngle / (2 * Real.pi))
  let bin : Fin (Q + 1) → Fin Q := fun j =>
    ⟨Nat.floor ((Q : ℝ) * frac j.val), by
      have hlt : (Q : ℝ) * frac j.val < (Q : ℝ) := by
        have h1 : frac j.val < 1 := Int.fract_lt_one _
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hQR.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨j1, j2, hne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  -- Order a < b in Fin (Q + 1) with same bin
  have hab_ex : ∃ a b : ℕ, a < b ∧ b ≤ Q ∧ |frac b - frac a| < 1 / (Q : ℝ) := by
    have hfloor_eq : Nat.floor ((Q : ℝ) * frac j1.val) = Nat.floor ((Q : ℝ) * frac j2.val) :=
      congrArg Fin.val hbin
    have hdiff : |frac j2.val - frac j1.val| < 1 / (Q : ℝ) := by
      have h1a := Nat.floor_le (mul_nonneg hQR.le (Int.fract_nonneg ((j1.val : ℝ) * htAngle / (2 * Real.pi))))
      have h1b := Nat.lt_floor_add_one ((Q : ℝ) * frac j1.val)
      have h2a := Nat.floor_le (mul_nonneg hQR.le (Int.fract_nonneg ((j2.val : ℝ) * htAngle / (2 * Real.pi))))
      have h2b := Nat.lt_floor_add_one ((Q : ℝ) * frac j2.val)
      rw [hfloor_eq] at h1a h1b
      have hqdiff : |(Q : ℝ) * (frac j2.val - frac j1.val)| < 1 := by
        rw [mul_sub, abs_lt]; constructor <;> linarith
      rw [abs_mul, abs_of_pos hQR] at hqdiff
      rwa [lt_div_iff₀ hQR, mul_comm]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j1.val, j2.val, hlt, Nat.le_of_lt_succ j2.isLt, hdiff⟩
    · refine ⟨j2.val, j1.val, hgt, Nat.le_of_lt_succ j1.isLt, ?_⟩
      rwa [abs_sub_comm]
  obtain ⟨a, b, hab, hbQ, hfrac_diff⟩ := hab_ex
  let m : ℕ := b - a
  have hm1 : 1 ≤ m := by omega
  have hmQ : m ≤ Q := by omega
  let kint : ℤ := ⌊(b : ℝ) * htAngle / (2 * Real.pi)⌋ - ⌊(a : ℝ) * htAngle / (2 * Real.pi)⌋
  let δ : ℝ := (m : ℝ) * htAngle - (kint : ℝ) * (2 * Real.pi)
  have hδ_eq : δ = (frac b - frac a) * (2 * Real.pi) := by
    dsimp [δ, frac, kint, m]
    rw [Int.fract, Int.fract, Nat.cast_sub (le_of_lt hab)]
    push_cast; field_simp [h2pi_pos.ne']; ring
  have hδ_lt : |δ| < 2 * Real.pi / (Q : ℝ) := by
    rw [hδ_eq, abs_mul, abs_of_pos h2pi_pos]
    calc
      |frac b - frac a| * (2 * Real.pi) < (1 / (Q : ℝ)) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right hfrac_diff h2pi_pos
      _ = 2 * Real.pi / (Q : ℝ) := by ring
  -- Lower bound |δ| ≥ ‖htEigenvalue ^ m - 1‖ ≥ 2^{-(8Q+7)}
  have hδ_ge : (2 : ℝ) ^ (-(8 * (Q : ℤ) + 7)) ≤ |δ| := by
    have hfloor := (receiver_ht_diophantine_floor m hm1).1
    have hmono : (2 : ℝ) ^ (-(8 * (Q : ℤ) + 7)) ≤ (2 : ℝ) ^ (-(8 * (m : ℤ) + 7)) := by
      apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2); omega
    have hexp_eq : htEigenvalue ^ m = Complex.exp ((δ : ℂ) * Complex.I) := by
      unfold htEigenvalue
      rw [← Complex.exp_nat_mul]
      have harg : (m : ℂ) * (Complex.I * (htAngle : ℂ)) =
          (δ : ℂ) * Complex.I + (kint : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [δ]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hnorm_le_abs : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ≤ |δ| := by
      have hsq : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (δ / 2)) ^ 2 := by
        rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
          mul_one, sub_zero, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im,
          Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
        have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
          have : δ = 2 * (δ / 2) := by ring
          conv_lhs => rw [this, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (δ / 2)]
        have hsc := Real.sin_sq_add_cos_sq δ
        nlinarith
      have habs_sin : |2 * Real.sin (δ / 2)| ≤ |δ| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := Real.abs_sin_le_abs (x := δ / 2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        linarith
      have hsq_le : ‖Complex.exp ((δ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |δ| ^ 2 := by
        rw [hsq, ← sq_abs (2 * Real.sin (δ / 2))]
        nlinarith [abs_nonneg (2 * Real.sin (δ / 2)), abs_nonneg δ]
      nlinarith [norm_nonneg (Complex.exp ((δ : ℂ) * Complex.I) - 1), abs_nonneg δ]
    rw [hexp_eq] at hfloor
    exact hmono.trans (hfloor.trans hnorm_le_abs)
  have hδ_pos_abs : 0 < |δ| := lt_of_lt_of_le (by positivity) hδ_ge
  -- Choose sign so step angle γ = |δ| > 0 is realized by m copies of htStepWord (if δ > 0) or htStepInvWord (if δ < 0)
  let target : ℝ := Int.fract (α / (2 * Real.pi)) * (2 * Real.pi)
  have ht_nn : 0 ≤ target := mul_nonneg (Int.fract_nonneg _) h2pi_pos.le
  have ht_lt : target < 2 * Real.pi := by
    calc target < 1 * (2 * Real.pi) := mul_lt_mul_of_pos_right (Int.fract_lt_one _) h2pi_pos
      _ = 2 * Real.pi := one_mul _
  let s : ℕ := Nat.floor (target / |δ|)
  have hs_le_real : (s : ℝ) ≤ target / |δ| := Nat.floor_le (div_nonneg ht_nn hδ_pos_abs.le)
  have hs_lt_real : target / |δ| < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_cap : s ≤ 2 ^ (8 * Q + 11) := by
    have hpi_lt : 2 * Real.pi < (8 : ℝ) := by linarith [Real.pi_lt_four]
    have hbound : (s : ℝ) < (2 : ℝ) ^ (8 * Q + 11) := by
      calc
        (s : ℝ) ≤ target / |δ| := hs_le_real
        _ < (2 * Real.pi) / |δ| := div_lt_div_of_pos_right ht_lt hδ_pos_abs
        _ ≤ (2 * Real.pi) / (2 : ℝ) ^ (-(8 * (Q : ℤ) + 7)) :=
          div_le_div_of_nonneg_left h2pi_pos.le (by positivity) hδ_ge
        _ = (2 * Real.pi) * (2 : ℝ) ^ (8 * Q + 7) := by
          have hzp : (2 : ℝ) ^ (8 * (Q : ℤ) + 7) = (2 : ℝ) ^ (8 * Q + 7) := by
            have : ((8 * Q + 7 : ℕ) : ℤ) = 8 * (Q : ℤ) + 7 := by omega
            rw [← this, zpow_natCast]
          rw [_root_.zpow_neg, div_inv_eq_mul, hzp]
        _ < 8 * (2 : ℝ) ^ (8 * Q + 7) := mul_lt_mul_of_pos_right hpi_lt (by positivity)
        _ ≤ (2 : ℝ) ^ (8 * Q + 11) := by
          have : (8 : ℝ) * (2 : ℝ) ^ (8 * Q + 7) = (2 : ℝ) ^ (8 * Q + 10) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]; congr 1; omega
          rw [this]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact Nat.le_of_lt (by exact_mod_cast hbound)
  -- Express (R_pow) = exp(i * (s * |δ|) * A1) with error |s * |δ| - target| < |δ| < 2π / Q
  obtain ⟨hR_form, hA1H, hA1sq⟩ := ht_su2_pauli_form
  have hA1H' : A1ᴴ = A1 := hA1H
  have hA1sq' : A1 * A1 = 1 := hA1sq
  let rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
    ((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) • A1
  have hrot_mul (x y : ℝ) : rot x * rot y = rot (x + y) := by
    dsimp [rot]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hA1sq',
      Real.cos_add, Real.sin_add]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination ((Real.sin x : ℂ) * (Real.sin y : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) * hi
  have hrot_pow (n : ℕ) (x : ℝ) : rot x ^ n = rot ((n : ℝ) * x) := by
    induction n with
    | zero => simp [rot]
    | succ n ih =>
      rw [pow_succ, ih, hrot_mul]; congr 1; push_cast; ring
  have hrot_neg (x : ℝ) : (rot x)ᴴ = rot (-x) := by
    dsimp [rot]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA1H', Real.cos_neg, Real.sin_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg, star_trivial, Complex.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hrot_period (x : ℝ) (n : ℤ) : rot (x + (n : ℝ) * (2 * Real.pi)) = rot x := by
    dsimp [rot]
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hrot_unitary (x : ℝ) : (rot x)ᴴ * rot x = 1 := by
    rw [hrot_neg, hrot_mul, neg_add_cancel]; simp [rot]
  -- Operator norm bound: ‖rot x - rot y‖ ≤ |x - y|
  have hrot_diff_norm (x y : ℝ) : ‖rot x - rot y‖ ≤ |x - y| := by
    have hA1_norm : ‖A1‖ ≤ 1 := by
      have hAu : A1ᴴ * A1 = 1 := by rw [hA1H, hA1sq]
      exact matrix_unitary_norm_le_one ⟨A1, Matrix.mem_unitaryGroup_iff'.mpr hAu⟩
    have hfac : rot x - rot y = rot y * (rot (x - y) - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, hrot_mul, add_sub_cancel]
    have hru : ‖rot y‖ ≤ 1 :=
      matrix_unitary_norm_le_one ⟨rot y, Matrix.mem_unitaryGroup_iff'.mpr (hrot_unitary y)⟩
    rw [hfac]
    calc
      ‖rot y * (rot (x - y) - 1)‖ ≤ ‖rot y‖ * ‖rot (x - y) - 1‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖rot (x - y) - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hru
      _ ≤ |x - y| := by
        -- rot t - 1 = (cos t - 1) • 1 + (i sin t) • A1; its operator norm is |e^{it} - 1| ≤ |t|
        -- Even cleaner: ‖M‖^2 = ‖Mᴴ * M‖ and (rot t - 1)ᴴ * (rot t - 1) = (2 - 2 cos t) • 1!
        let t := x - y
        have hMsq : (rot t - 1)ᴴ * (rot t - 1) = ((2 * (1 - Real.cos t) : ℝ) : ℂ) • 1 := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hrot_unitary, hrot_neg]
          dsimp [rot]
          rw [Real.cos_neg, Real.sin_neg]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
            smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
            Complex.ofReal_ofNat, Complex.ofReal_one]
          ring
        have hn2 : ‖rot t - 1‖ ^ 2 ≤ t ^ 2 := by
          have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (rot t - 1)
          rw [hMsq] at h1
          have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 :=
            matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin 2) ℂ)
          have hnn : 0 ≤ 2 * (1 - Real.cos t) := by linarith [Real.cos_le_one t]
          have h2 : ‖((2 * (1 - Real.cos t) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
              2 * (1 - Real.cos t) := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
            exact mul_le_of_le_one_right hnn hnorm1
          have h3 : 2 * (1 - Real.cos t) ≤ t ^ 2 := by
            have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
              have : t = 2 * (t / 2) := by ring
              conv_lhs => rw [this, Real.cos_two_mul]
              linarith [Real.sin_sq_add_cos_sq (t / 2)]
            have hs := Real.abs_sin_le_abs (x := t / 2)
            have hs2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
              rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
              nlinarith [abs_nonneg (Real.sin (t / 2)), abs_nonneg (t / 2)]
            linarith
          rw [h1] at h2
          rw [sq]; exact h2.trans h3
        have hn2' : ‖rot t - 1‖ ^ 2 ≤ |t| ^ 2 := by rw [sq_abs]; exact hn2
        nlinarith [norm_nonneg (rot t - 1), abs_nonneg t]
  -- Build word w as (s * m) repetitions of htStepWord (if δ ≥ 0) or htStepInvWord (if δ < 0)
  let baseWord : List (NativeLetter Unit) := if 0 ≤ δ then htStepWord else htStepInvWord
  let basePhase : ℂ :=
    if 0 ≤ δ then Complex.exp (-(Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)))
    else Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ))
  have hbp_norm : ‖basePhase‖ = 1 := by
    dsimp [basePhase]; split_ifs
    · rw [show -(Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) = ((-(3 * Real.pi / 8) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    · rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hbw_len : baseWord.length ≤ 8 := by
    dsimp [baseWord]; split_ifs <;> decide
  have hbw_mat : (bohr_qubit_word baseWord).val = basePhase • rot (if 0 ≤ δ then htAngle else -htAngle) := by
    dsimp [baseWord, basePhase]
    split_ifs with hδ0
    · rw [htStepWord_val]
      have hinv : Complex.exp (-(Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc
        OneGate.h.matrix * OneGate.t.matrix
          = (1 : ℂ) • (OneGate.h.matrix * OneGate.t.matrix) := (one_smul _ _).symm
        _ = Complex.exp (-(Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ))) •
            (Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) •
              (OneGate.h.matrix * OneGate.t.matrix)) := by rw [smul_smul, hinv]
        _ = Complex.exp (-(Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ))) • rot htAngle := by rw [hR_form]
    · rw [htStepInvWord_val, ← hrot_neg]
      have hR_rot : Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) •
          (OneGate.h.matrix * OneGate.t.matrix) = rot htAngle := hR_form
      rw [← hR_rot, Matrix.conjTranspose_smul, smul_smul]
      have hc : Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((3 * Real.pi / 8 : ℝ) : ℂ))) = 1 := by
        change _ * (starRingEnd ℂ) _ = 1
        rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        simp
      rw [hc, one_smul]
  let repWord (n : ℕ) : List (NativeLetter Unit) := (List.replicate n baseWord).flatten
  have hrep_len (n : ℕ) : (repWord n).length = n * baseWord.length := by
    induction n with
    | zero => simp [repWord]
    | succ n ih =>
      simp only [repWord, List.replicate_succ, List.flatten_cons, List.length_append] at *
      rw [ih]; ring
  have hrep_mat (n : ℕ) :
      (bohr_qubit_word (repWord n)).val =
        (basePhase ^ n) • rot ((n : ℝ) * (if 0 ≤ δ then htAngle else -htAngle)) := by
    induction n with
    | zero =>
      simp only [repWord, List.replicate_zero, List.flatten_nil, pow_zero, Nat.cast_zero, zero_mul,
        one_smul]
      have he : (bohr_qubit_word []).val = 1 := by
        change (nativeListMatrix []).submatrix unitBasisEquiv.symm unitBasisEquiv.symm = 1
        simp [nativeListMatrix, placedWordMatrix, Matrix.submatrix_one_equiv]
      rw [he]; simp [rot]
    | succ n ih =>
      have hfl : repWord (n + 1) = baseWord ++ repWord n := rfl
      rw [hfl, bohr_qubit_append_val, ih, hbw_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hrot_mul, pow_succ]
      congr 1; congr 1; push_cast; ring
  have hbw_ht : ∀ g ∈ baseWord, isHTLetter g := by
    intro g hg; dsimp [baseWord] at hg; split_ifs at hg
    · simp only [htStepWord, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> trivial
    · simp only [htStepInvWord, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hg
      rcases hg with rfl | ⟨_, rfl⟩ <;> trivial
  have hrep_ht (n : ℕ) : ∀ g ∈ repWord n, isHTLetter g := by
    intro g hg
    simp only [repWord, List.mem_flatten, List.mem_replicate] at hg
    obtain ⟨l, ⟨_, rfl⟩, hgl⟩ := hg
    exact hbw_ht g hgl
  refine ⟨repWord (s * m), basePhase ^ (s * m), hrep_ht (s * m),
    by rw [norm_pow, hbp_norm, one_pow], ?_, ?_⟩
  · rw [hrep_len]
    calc
      s * m * baseWord.length ≤ 2 ^ (8 * Q + 11) * Q * 8 :=
        Nat.mul_le_mul (Nat.mul_le_mul hs_cap hmQ) hbw_len
      _ = 8 * Q * 2 ^ (8 * Q + 11) := by ring
  · rw [hrep_mat]
    have hsm_rot : rot (((s * m : ℕ) : ℝ) * (if 0 ≤ δ then htAngle else -htAngle)) =
        rot ((s : ℝ) * |δ|) := by
      split_ifs with hδ0
      · have harg : ((s * m : ℕ) : ℝ) * htAngle =
            (s : ℝ) * |δ| + ((s : ℤ) * kint : ℤ) * (2 * Real.pi) := by
          rw [abs_of_nonneg hδ0]; dsimp [δ]; push_cast; ring
        rw [harg, hrot_period]
      · have harg : ((s * m : ℕ) : ℝ) * (-htAngle) =
            (s : ℝ) * |δ| + ((-(s : ℤ) * kint) : ℤ) * (2 * Real.pi) := by
          rw [abs_of_neg (lt_of_not_ge hδ0)]; dsimp [δ]; push_cast; ring
        rw [harg, hrot_period]
    have hα_rot : rot α = rot target := by
      have harg : α = target + (⌊α / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        dsimp [target]; rw [Int.fract]; field_simp [h2pi_pos.ne']; ring
      rw [harg, hrot_period]
    change ‖basePhase ^ (s * m) • rot _ - basePhase ^ (s * m) • rot α‖ < _
    rw [hsm_rot, hα_rot, ← smul_sub, norm_smul, norm_pow, hbp_norm, one_pow, one_mul]
    have hclose : |(s : ℝ) * |δ| - target| < |δ| := by
      rw [abs_lt]
      have h1 : (s : ℝ) * |δ| ≤ target := (le_div_iff₀ hδ_pos_abs).mp hs_le_real
      have h2 : target < ((s : ℝ) + 1) * |δ| := (div_lt_iff₀ hδ_pos_abs).mp hs_lt_real
      constructor <;> linarith
    exact (hrot_diff_norm ((s : ℝ) * |δ|) target).trans_lt (hclose.trans hδ_lt)

set_option maxHeartbeats 800000 in
/-- **Pillar 1 (Explicit One-Qubit `{H, T}` Synthesis Cap `L_1(η)`):**
For EVERY `U ∈ U(2)` and EVERY `0 < η < 1`, there exists an explicit strict `{H, T}` word
`w : List (NativeLetter Unit)` (zero existential Solovay–Kitaev constant `C`!, explicitly proved to
satisfy `∀ g ∈ w, isHTLetter g`, using no `S` letters) of length at most
`L_1(η) = 2^20 · Q(η) · 2^(8 Q(η))` (`Q(η) = ⌈128π / η⌉`) approximating `U` up to global phase to
operator norm `< η`. -/
theorem explicit_one_qubit_ht_synthesis (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ (w : List (NativeLetter Unit)) (z : ℂ),
      (∀ g ∈ w, isHTLetter g) ∧
      ‖z‖ = 1 ∧ w.length ≤ receiverL1 η ∧ ‖(bohr_qubit_word w).val - z • U.val‖ < η := by
  -- Normalize U to V ∈ SU(2): V = p • U with ‖p‖ = 1, V.det = 1
  have hU_unit : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hdet_norm : ‖U.val.det‖ = 1 := by
    have hdet := congrArg Matrix.det hU_unit
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
    have hn := congrArg norm hdet
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg U.val.det]
  let p : ℂ := Complex.exp (-(Complex.I * (U.val.det.arg : ℂ)) / 2)
  have hp_norm : ‖p‖ = 1 := by
    dsimp [p]
    rw [show -(Complex.I * (U.val.det.arg : ℂ)) / 2 = ((-U.val.det.arg / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hp_det : p ^ 2 * U.val.det = 1 := by
    have hdet0 : U.val.det ≠ 0 := fun h => by simp [h] at hdet_norm
    have hlog : Complex.log U.val.det = Complex.I * (U.val.det.arg : ℂ) := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hdet_norm, Complex.mul_re, Complex.mul_im]
    dsimp [p]
    rw [pow_two, ← Complex.exp_add,
      show -(Complex.I * (U.val.det.arg : ℂ)) / 2 + -(Complex.I * (U.val.det.arg : ℂ)) / 2 =
        -(Complex.I * (U.val.det.arg : ℂ)) by ring,
      ← hlog, Complex.exp_neg, Complex.exp_log hdet0, inv_mul_cancel₀ hdet0]
  let V : Matrix (Fin 2) (Fin 2) ℂ := p • U.val
  have hVu : Vᴴ * V = 1 := by
    dsimp [V]
    have hs : star p * p = 1 := by
      change (starRingEnd ℂ) p * p = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hp_norm]; norm_num
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU_unit, hs, one_smul]
  have hVd : V.det = 1 := by
    dsimp [V]; rw [Matrix.det_smul, Fintype.card_fin]; exact hp_det
  -- Conjugate V into the (Z, sin β X + cos β Z) frame via C from ht_two_axis_conjugation
  obtain ⟨C, β, hCu, hβ1, hβ2, _, hCA1, hCA2⟩ := ht_two_axis_conjugation
  have hCu' : C * Cᴴ = 1 := mul_eq_one_comm.mp hCu
  let V' : Matrix (Fin 2) (Fin 2) ℂ := Cᴴ * V * C
  have hV'u : V'ᴴ * V' = 1 := by
    dsimp [V']; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C, hCu', Matrix.one_mul, ← Matrix.mul_assoc Vᴴ, hVu, Matrix.one_mul, hCu]
  have hV'd : V'.det = 1 := by
    dsimp [V']
    have hc : Cᴴ.det * C.det = 1 := by rw [← Matrix.det_mul, hCu, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, hVd, mul_one, hc]
  -- Apply the exact 7-rotation SU(2) decomposition to V'
  obtain ⟨a4, t3, a3, t2, a2, t1, a0, hdecomp⟩ := su2_seven_rotation_decomp hβ1 hβ2 V' hV'u hV'd
  -- Translate each factor back via C * _ * Cᴴ to rotations about A1 and A2 = H A1 H
  set c8 : ℝ := Real.cos (Real.pi / 8)
  set s8 : ℝ := Real.sin (Real.pi / 8)
  set r : ℝ := Real.sqrt (2 * c8 ^ 2 + s8 ^ 2)
  set A1 : Matrix (Fin 2) (Fin 2) ℂ :=
    ((c8 / r : ℝ) : ℂ) • pauliX + ((-s8 / r : ℝ) : ℂ) • pauliY + ((c8 / r : ℝ) : ℂ) • pauliZ
  let rot1 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
    ((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) • A1
  let rot2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := OneGate.h.matrix * rot1 t * OneGate.h.matrix
  have hC_rot1 (t : ℝ) : C * su2Rot1 t * Cᴴ = rot1 t := by
    have hZ : su2Rot1 t = ((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2Rot1, pauliZ, Matrix.add_apply, Matrix.smul_apply]
      · rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      · rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
    have hA1_eq : C * pauliZ * Cᴴ = A1 := by
      rw [← hCA1]
      calc
        C * (Cᴴ * A1 * C) * Cᴴ = (C * Cᴴ) * A1 * (C * Cᴴ) := by simp only [Matrix.mul_assoc]
        _ = A1 := by rw [hCu', Matrix.one_mul, Matrix.mul_one]
    rw [hZ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hCu', hA1_eq]
  have hC_rot2 (t : ℝ) : C * su2Rot2 β t * Cᴴ = rot2 t := by
    have hA2_eq : C * (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ) * Cᴴ =
        OneGate.h.matrix * A1 * OneGate.h.matrix := by
      rw [← hCA2]
      calc
        C * (Cᴴ * (OneGate.h.matrix * A1 * OneGate.h.matrix) * C) * Cᴴ
          = (C * Cᴴ) * (OneGate.h.matrix * A1 * OneGate.h.matrix) * (C * Cᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = OneGate.h.matrix * A1 * OneGate.h.matrix := by rw [hCu', Matrix.one_mul, Matrix.mul_one]
    have hH2 : OneGate.h.matrix * OneGate.h.matrix = 1 := by
      have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
        simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [OneGate.matrix, SingleClifford.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (ring_nf; try linear_combination 2 * hh)
    change C * (((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) •
        (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ)) * Cᴴ =
      OneGate.h.matrix * (((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) • A1) * OneGate.h.matrix
    have hL : C * (((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) •
        (((Real.sin β : ℂ)) • pauliX + ((Real.cos β : ℂ)) • pauliZ)) * Cᴴ =
        ((Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • (OneGate.h.matrix * A1 * OneGate.h.matrix) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hCu', hA2_eq]
    have hR : OneGate.h.matrix * (((Real.cos t : ℂ)) • 1 + (Complex.I * (Real.sin t : ℂ)) • A1) *
        OneGate.h.matrix =
        ((Real.cos t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • (OneGate.h.matrix * A1 * OneGate.h.matrix) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hH2]
    rw [hL, hR]
  have hV_7 : rot1 a4 * rot2 t3 * rot1 a3 * rot2 t2 * rot1 a2 * rot2 t1 * rot1 a0 = V := by
    have h1 := congrArg (fun X => C * X * Cᴴ) hdecomp
    dsimp only at h1
    have hV_eq : C * V' * Cᴴ = V := by
      dsimp [V']
      calc
        C * (Cᴴ * V * C) * Cᴴ = (C * Cᴴ) * V * (C * Cᴴ) := by simp only [Matrix.mul_assoc]
        _ = V := by rw [hCu', Matrix.one_mul, Matrix.mul_one]
    rw [hV_eq] at h1
    rw [← h1, ← hC_rot1 a4, ← hC_rot2 t3, ← hC_rot1 a3, ← hC_rot2 t2, ← hC_rot1 a2, ← hC_rot2 t1,
      ← hC_rot1 a0]
    have hsplit (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
        (C * X * Cᴴ) * (C * Y * Cᴴ) = C * (X * Y) * Cᴴ := by
      calc
        (C * X * Cᴴ) * (C * Y * Cᴴ) = C * X * (Cᴴ * C) * Y * Cᴴ := by simp only [Matrix.mul_assoc]
        _ = C * (X * Y) * Cᴴ := by rw [hCu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    simp only [hsplit]
  -- Approximate each of the 7 rotations using ht_single_axis_mesh at Q = receiverQ η
  let Q : ℕ := receiverQ η
  have hQ_ge : 1 ≤ Q := by
    have hpos : 0 < 128 * Real.pi / η := div_pos (by linarith [Real.pi_pos]) hη
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
  have hQ_real : 128 * Real.pi / η ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hstep_err : 2 * Real.pi / (Q : ℝ) ≤ η / 64 := by
    rw [div_le_iff₀ hQ_pos]
    have h1 : 128 * Real.pi ≤ (Q : ℝ) * η := (div_le_iff₀ hη).mp hQ_real
    linarith
  obtain ⟨wa0, za0, hhta0, hza0, hla0, hea0⟩ := ht_single_axis_mesh Q hQ_ge a0
  obtain ⟨wt1, zt1, hhtt1, hzt1, hlt1, het1⟩ := ht_single_axis_mesh Q hQ_ge t1
  obtain ⟨wa2, za2, hhta2, hza2, hla2, hea2⟩ := ht_single_axis_mesh Q hQ_ge a2
  obtain ⟨wt2, zt2, hhtt2, hzt2, hlt2, het2⟩ := ht_single_axis_mesh Q hQ_ge t2
  obtain ⟨wa3, za3, hhta3, hza3, hla3, hea3⟩ := ht_single_axis_mesh Q hQ_ge a3
  obtain ⟨wt3, zt3, hhtt3, hzt3, hlt3, het3⟩ := ht_single_axis_mesh Q hQ_ge t3
  obtain ⟨wa4, za4, hhta4, hza4, hla4, hea4⟩ := ht_single_axis_mesh Q hQ_ge a4
  let conjH (w : List (NativeLetter Unit)) : List (NativeLetter Unit) :=
    ([.single .h ()] ++ w) ++ [.single .h ()]
  have hconjH_val (w : List (NativeLetter Unit)) :
      (bohr_qubit_word (conjH w)).val =
        OneGate.h.matrix * (bohr_qubit_word w).val * OneGate.h.matrix := by
    change (bohr_qubit_word (([.single .h ()] ++ w) ++ [.single .h ()])).val = _
    rw [bohr_qubit_append_val, bohr_qubit_append_val, bohr_qubit_single_h, Matrix.mul_assoc]
  have hconjH_err (w : List (NativeLetter Unit)) (z : ℂ) (t : ℝ)
      (he : ‖(bohr_qubit_word w).val - z • rot1 t‖ < 2 * Real.pi / (Q : ℝ)) :
      ‖(bohr_qubit_word (conjH w)).val - z • rot2 t‖ < 2 * Real.pi / (Q : ℝ) := by
    rw [hconjH_val]
    have hHu : ‖OneGate.h.matrix‖ ≤ 1 :=
      matrix_unitary_norm_le_one ⟨OneGate.h.matrix, Matrix.mem_unitaryGroup_iff'.mpr (OneGate.isometry .h)⟩
    have hfac : OneGate.h.matrix * (bohr_qubit_word w).val * OneGate.h.matrix - z • rot2 t =
        OneGate.h.matrix * ((bohr_qubit_word w).val - z • rot1 t) * OneGate.h.matrix := by
      dsimp [rot2]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hfac]
    calc
      ‖OneGate.h.matrix * ((bohr_qubit_word w).val - z • rot1 t) * OneGate.h.matrix‖
        ≤ ‖OneGate.h.matrix * ((bohr_qubit_word w).val - z • rot1 t)‖ * ‖OneGate.h.matrix‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ ‖OneGate.h.matrix * ((bohr_qubit_word w).val - z • rot1 t)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hHu
      _ ≤ ‖OneGate.h.matrix‖ * ‖(bohr_qubit_word w).val - z • rot1 t‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(bohr_qubit_word w).val - z • rot1 t‖ := mul_le_of_le_one_left (norm_nonneg _) hHu
      _ < 2 * Real.pi / (Q : ℝ) := he
  -- Concatenate in execution order (rightmost matrix factor executes first!)
  let wFull : List (NativeLetter Unit) :=
    wa0 ++ conjH wt1 ++ wa2 ++ conjH wt2 ++ wa3 ++ conjH wt3 ++ wa4
  let zProd : ℂ := za4 * zt3 * za3 * zt2 * za2 * zt1 * za0
  have hzProd : ‖zProd‖ = 1 := by
    dsimp [zProd]; simp only [norm_mul, hza4, hzt3, hza3, hzt2, hza2, hzt1, hza0, mul_one]
  -- Telescope 7 unitary factors
  have htel (X1 X2 Y1 Y2 : Matrix (Fin 2) (Fin 2) ℂ) (z1 z2 : ℂ)
      (hX1 : X1ᴴ * X1 = 1) (hY2 : Y2ᴴ * Y2 = 1) (hz2 : ‖z2‖ = 1) :
      ‖X1 * X2 - (z1 * z2) • (Y1 * Y2)‖ ≤ ‖X1 - z1 • Y1‖ + ‖X2 - z2 • Y2‖ := by
    have hX1n : ‖X1‖ ≤ 1 := matrix_unitary_norm_le_one ⟨X1, Matrix.mem_unitaryGroup_iff'.mpr hX1⟩
    have hY2n : ‖Y2‖ ≤ 1 := matrix_unitary_norm_le_one ⟨Y2, Matrix.mem_unitaryGroup_iff'.mpr hY2⟩
    have hsp : X1 * X2 - (z1 * z2) • (Y1 * Y2) =
        X1 * (X2 - z2 • Y2) + (X1 - z1 • Y1) * (z2 • Y2) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_comm z2 z1]; abel
    rw [hsp]
    calc
      ‖X1 * (X2 - z2 • Y2) + (X1 - z1 • Y1) * (z2 • Y2)‖
        ≤ ‖X1 * (X2 - z2 • Y2)‖ + ‖(X1 - z1 • Y1) * (z2 • Y2)‖ := norm_add_le _ _
      _ ≤ ‖X1‖ * ‖X2 - z2 • Y2‖ + ‖X1 - z1 • Y1‖ * ‖z2 • Y2‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ ‖X2 - z2 • Y2‖ + ‖X1 - z1 • Y1‖ := by
          have h1 : ‖X1‖ * ‖X2 - z2 • Y2‖ ≤ ‖X2 - z2 • Y2‖ :=
            mul_le_of_le_one_left (norm_nonneg _) hX1n
          have h2 : ‖X1 - z1 • Y1‖ * ‖z2 • Y2‖ ≤ ‖X1 - z1 • Y1‖ := by
            rw [norm_smul, hz2, one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hY2n
          linarith
      _ = ‖X1 - z1 • Y1‖ + ‖X2 - z2 • Y2‖ := add_comm _ _
  have hrot1_u (t : ℝ) : (rot1 t)ᴴ * rot1 t = 1 := by
    rw [← hC_rot1 t]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cᴴ, hCu, Matrix.one_mul, ← Matrix.mul_assoc (su2Rot1 t)ᴴ,
      su2Rot1_unitary, Matrix.one_mul, hCu']
  have hrot2_u (t : ℝ) : (rot2 t)ᴴ * rot2 t = 1 := by
    rw [← hC_rot2 t]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cᴴ, hCu, Matrix.one_mul, ← Matrix.mul_assoc (su2Rot2 β t)ᴴ,
      su2Rot2_unitary, Matrix.one_mul, hCu']
  have hmul_u (A B : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
      (A * B)ᴴ * (A * B) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB]
  have hwu (w : List (NativeLetter Unit)) : (bohr_qubit_word w).valᴴ * (bohr_qubit_word w).val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (bohr_qubit_word w).property
  have hW_val : (bohr_qubit_word wFull).val =
      (bohr_qubit_word wa4).val * (bohr_qubit_word (conjH wt3)).val * (bohr_qubit_word wa3).val *
        (bohr_qubit_word (conjH wt2)).val * (bohr_qubit_word wa2).val *
        (bohr_qubit_word (conjH wt1)).val * (bohr_qubit_word wa0).val := by
    dsimp [wFull]
    simp only [bohr_qubit_append_val, Matrix.mul_assoc]
  have ht1_err := hconjH_err wt1 zt1 t1 het1
  have ht2_err := hconjH_err wt2 zt2 t2 het2
  have ht3_err := hconjH_err wt3 zt3 t3 het3
  have herr7 : ‖(bohr_qubit_word wFull).val - zProd • V‖ < 7 * (2 * Real.pi / (Q : ℝ)) := by
    rw [hW_val, ← hV_7]
    let W4 := (bohr_qubit_word wa4).val
    let Wt3 := (bohr_qubit_word (conjH wt3)).val
    let W3 := (bohr_qubit_word wa3).val
    let Wt2 := (bohr_qubit_word (conjH wt2)).val
    let W2 := (bohr_qubit_word wa2).val
    let Wt1 := (bohr_qubit_word (conjH wt1)).val
    let W0 := (bohr_qubit_word wa0).val
    have e1 := htel W4 Wt3 (rot1 a4) (rot2 t3) za4 zt3 (hwu wa4) (hrot2_u t3) hzt3
    have e2 := htel (W4 * Wt3) W3 (rot1 a4 * rot2 t3) (rot1 a3) (za4 * zt3) za3
      (hmul_u _ _ (hwu wa4) (hwu (conjH wt3))) (hrot1_u a3) hza3
    have e3 := htel (W4 * Wt3 * W3) Wt2 (rot1 a4 * rot2 t3 * rot1 a3) (rot2 t2) (za4 * zt3 * za3) zt2
      (hmul_u _ _ (hmul_u _ _ (hwu wa4) (hwu (conjH wt3))) (hwu wa3)) (hrot2_u t2) hzt2
    have e4 := htel (W4 * Wt3 * W3 * Wt2) W2 (rot1 a4 * rot2 t3 * rot1 a3 * rot2 t2) (rot1 a2)
      (za4 * zt3 * za3 * zt2) za2
      (hmul_u _ _ (hmul_u _ _ (hmul_u _ _ (hwu wa4) (hwu (conjH wt3))) (hwu wa3)) (hwu (conjH wt2)))
      (hrot1_u a2) hza2
    have e5 := htel (W4 * Wt3 * W3 * Wt2 * W2) Wt1
      (rot1 a4 * rot2 t3 * rot1 a3 * rot2 t2 * rot1 a2) (rot2 t1) (za4 * zt3 * za3 * zt2 * za2) zt1
      (hmul_u _ _ (hmul_u _ _ (hmul_u _ _ (hmul_u _ _ (hwu wa4) (hwu (conjH wt3))) (hwu wa3))
        (hwu (conjH wt2))) (hwu wa2)) (hrot2_u t1) hzt1
    have e6 := htel (W4 * Wt3 * W3 * Wt2 * W2 * Wt1) W0
      (rot1 a4 * rot2 t3 * rot1 a3 * rot2 t2 * rot1 a2 * rot2 t1) (rot1 a0)
      (za4 * zt3 * za3 * zt2 * za2 * zt1) za0
      (hmul_u _ _ (hmul_u _ _ (hmul_u _ _ (hmul_u _ _ (hmul_u _ _ (hwu wa4) (hwu (conjH wt3)))
        (hwu wa3)) (hwu (conjH wt2))) (hwu wa2)) (hwu (conjH wt1))) (hrot1_u a0) hza0
    dsimp [zProd, W4, Wt3, W3, Wt2, W2, Wt1, W0] at e1 e2 e3 e4 e5 e6 ⊢
    linarith
  have hconjH_ht (w : List (NativeLetter Unit)) (hw : ∀ g ∈ w, isHTLetter g) :
      ∀ g ∈ conjH w, isHTLetter g := by
    intro g hg
    simp only [conjH, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | hgw) | rfl
    · trivial
    · exact hw g hgw
    · trivial
  have hwFull_ht : ∀ g ∈ wFull, isHTLetter g := by
    intro g hg
    simp only [wFull, List.mem_append] at hg
    rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
    · exact hhta0 g hg
    · exact hconjH_ht _ hhtt1 g hg
    · exact hhta2 g hg
    · exact hconjH_ht _ hhtt2 g hg
    · exact hhta3 g hg
    · exact hconjH_ht _ hhtt3 g hg
    · exact hhta4 g hg
  refine ⟨wFull, zProd * p, hwFull_ht, by rw [norm_mul, hzProd, hp_norm, mul_one], ?_, ?_⟩
  · have hlen_f : wFull.length ≤ 7 * (8 * Q * 2 ^ (8 * Q + 11)) + 6 := by
      dsimp [wFull, conjH]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    have hcap_le : 7 * (8 * Q * 2 ^ (8 * Q + 11)) + 6 ≤ receiverL1 η := by
      unfold receiverL1
      change 7 * (8 * Q * 2 ^ (8 * Q + 11)) + 6 ≤ 2 ^ 20 * Q * 2 ^ (8 * Q)
      set N : ℕ := Q * 2 ^ (8 * Q)
      have hN : 1 ≤ N := Nat.mul_pos (by omega) (by positivity)
      have hL : 7 * (8 * Q * 2 ^ (8 * Q + 11)) = 114688 * N := by
        dsimp [N]; rw [pow_add]; ring
      have hR : 2 ^ 20 * Q * 2 ^ (8 * Q) = 1048576 * N := by
        dsimp [N]; ring
      rw [hL, hR]; omega
    exact hlen_f.trans hcap_le
  · have hzp : (zProd * p) • U.val = zProd • V := by dsimp [V]; rw [smul_smul]
    rw [hzp]
    exact herr7.trans_le (by linarith)

/-! ## Section 2: Exact `2h + 4`-Wire Multi-Qubit Synthesis with Verbatim Cap `G_h(δ)` & 127-Qubit Receiver -/

/-- Exact `2h + 4`-wire receiver workspace: `h` data wires plus `h + 4` fresh-zero work wires. -/
abbrev ReceiverWorkSpace (h : ℕ) := Fin h ⊕ Fin (h + 4)

theorem receiverWorkSpace_card (h : ℕ) : Fintype.card (ReceiverWorkSpace h) = 2 * h + 4 := by
  simp only [ReceiverWorkSpace, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Clean-zero embedding of `Basis (Fin h)` into `Basis (ReceiverWorkSpace h)`. -/
def receiverCleanEmbed {h : ℕ} (x : Basis (Fin h)) : Basis (ReceiverWorkSpace h) :=
  Sum.elim x (fun _ => 0)

/-- Isometry preparing the `h + 4` fresh-zero work wires on `ReceiverWorkSpace h`. -/
def receiverCleanPrepMatrix (h : ℕ) : CMatrix (Basis (ReceiverWorkSpace h)) (Basis (Fin h)) :=
  fun y x => if y = receiverCleanEmbed x then 1 else 0

theorem receiverCleanPrep_isometry (h : ℕ) : IsEncoding (receiverCleanPrepMatrix h) := by
  ext x₁ x₂
  change ((receiverCleanPrepMatrix h)ᴴ * receiverCleanPrepMatrix h) x₁ x₂ = (1 : CMatrix _ _) x₁ x₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (receiverCleanEmbed x₂)]
  · have hinj : receiverCleanEmbed x₁ = receiverCleanEmbed x₂ ↔ x₁ = x₂ :=
      ⟨fun he => funext fun i => congrFun he (Sum.inl i), fun he => by rw [he]⟩
    by_cases hx : x₁ = x₂
    · subst hx; simp [receiverCleanPrepMatrix, Matrix.conjTranspose_apply]
    · simp [receiverCleanPrepMatrix, Matrix.conjTranspose_apply, hx, Ne.symm (hinj.not.mpr hx)]
  · intro y _ hy; simp [receiverCleanPrepMatrix, hy]
  · simp

/-- Trace-preserving Kraus family discarding the `h + 4` work wires of `ReceiverWorkSpace h`. -/
def receiverWorkDiscardKraus (h : ℕ) :
    KrausFamily (Basis (ReceiverWorkSpace h)) (Basis (Fin h)) (Basis (Fin (h + 4))) where
  op w x y := if y = Sum.elim x w then 1 else 0
  complete := by
    ext y₁ y₂
    rw [Matrix.sum_apply]
    let K : Basis (Fin (h + 4)) → CMatrix (Basis (Fin h)) (Basis (ReceiverWorkSpace h)) :=
      fun w x y => if y = Sum.elim x w then 1 else 0
    have hterm (w : Basis (Fin (h + 4))) :
        ((K w)ᴴ * K w) y₁ y₂ =
          if y₁ = y₂ ∧ (fun j => y₂ (Sum.inr j)) = w then 1 else 0 := by
      rw [Matrix.mul_apply]
      by_cases hw : (fun j => y₂ (Sum.inr j)) = w
      · let x₂ : Basis (Fin h) := fun i => y₂ (Sum.inl i)
        have hy₂ : y₂ = Sum.elim x₂ w := by
          funext s; cases s with | inl i => rfl | inr j => exact congrFun hw j
        rw [Finset.sum_eq_single x₂]
        · by_cases hy : y₁ = y₂
          · subst hy; simp [K, hy₂]
          · have hne : y₁ ≠ Sum.elim x₂ w := by rwa [← hy₂]
            simp [K, hy, hne, hw]
        · intro x _ hx
          have hne : y₂ ≠ Sum.elim x w := fun he => hx (funext fun i => by
            have := congrFun he (Sum.inl i); simpa [x₂] using this.symm)
          simp [K, hne]
        · simp
      · rw [if_neg (fun he => hw he.2)]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : y₂ ≠ Sum.elim x w := fun he => hw (funext fun j => by
          have := congrFun he (Sum.inr j); simpa using this)
        simp [K, hne]
    change (∑ w : Basis (Fin (h + 4)), ((K w)ᴴ * K w) y₁ y₂) = (1 : CMatrix _ _) y₁ y₂
    simp_rw [hterm]
    rw [Finset.sum_eq_single (fun j => y₂ (Sum.inr j))]
    · by_cases hy : y₁ = y₂ <;> simp [Matrix.one_apply, hy]
    · intro w _ hw; simp [Ne.symm hw]
    · simp

/-- Injection of `BohrWorkSpace h = Fin h ⊕ Fin (h - 2)` into `ReceiverWorkSpace h = Fin h ⊕ Fin (h + 4)`. -/
private def embedBohrWire (h : ℕ) : BohrWorkSpace h → ReceiverWorkSpace h
  | .inl i => .inl i
  | .inr j => .inr ⟨j.val, by omega⟩

private theorem embedBohrWire_injective (h : ℕ) : Function.Injective (embedBohrWire h) := by
  intro a b hab
  cases a <;> cases b <;> simp [embedBohrWire] at hab ⊢
  · exact hab
  · exact Fin.ext hab

private def embedNativeLetter (h : ℕ) : NativeLetter (BohrWorkSpace h) → NativeLetter (ReceiverWorkSpace h)
  | .single sg w => .single sg (embedBohrWire h w)
  | .cx p => .cx ⟨(embedBohrWire h p.val.1, embedBohrWire h p.val.2),
      fun he => p.property (embedBohrWire_injective h he)⟩

private def embedNativeWord (h : ℕ) (w : List (NativeLetter (BohrWorkSpace h))) :
    List (NativeLetter (ReceiverWorkSpace h)) :=
  w.map (embedNativeLetter h)

private theorem embedNativeWord_length (h : ℕ) (w : List (NativeLetter (BohrWorkSpace h))) :
    (embedNativeWord h w).length = w.length :=
  List.length_map _

private theorem embedNativeWord_tcount (h : ℕ) (w : List (NativeLetter (BohrWorkSpace h))) :
    bohrNativeTCount (embedNativeWord h w) = bohrNativeTCount w := by
  unfold embedNativeWord bohrNativeTCount
  rw [List.countP_map]
  congr 1
  funext g
  cases g with
  | single sg _ => cases sg <;> rfl
  | cx _ => rfl

/-- Zero-arbitrary-slot multi-controlled `X` block on `BohrWorkSpace q` (`q ≥ 1`), eliminating
arbitrary one-qubit slots on Gray-path swap steps so total arbitrary slots stay `≤ 4 · 4^q`. -/
local instance (q : ℕ) : DecidableEq (BohrWorkSpace q) :=
  inferInstanceAs (DecidableEq (Fin q ⊕ Fin (q - 2)))

private theorem xMatrix_apply_eq_one_iff (a b : Qubit) :
    xMatrix a b = if a = b + 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [xMatrix]

open Classical in
private theorem controlled_x_zero_arb_workspace {q : ℕ} (hq : 0 < q) (k : Fin q)
    (controls : BohrBitWord q) :
    ∃ word : List (BohrMixedGate (BohrWorkSpace q)),
      word.length ≤ (if q = 1 then 1 else 2 * (q - 2) * 19 + 2 * (q - 1) + 1) ∧
      bohrArbitrarySlots word = 0 ∧
      bohrFixedTCount word ≤ 2 * (q - 2) * 7 ∧
      bohrMixedMatrix word * bohrCleanPrepMatrix q =
        bohrCleanPrepMatrix q *
          (bohrGrayFullyControlled k controls (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
            bohrBitEquiv bohrBitEquiv := by
  -- Helper lemmas mirroring BohrStreamingWorkspace's Toffoli-chain construction
  have hsingleLift (W : Type) [Fintype W] [DecidableEq W] (w : W) (U : CMatrix Qubit Qubit)
      (f g : Basis W) :
      singleLift w U f g = if ∀ u, u ≠ w → f u = g u then U (f w) (g w) else 0 := by
    change relocate (wireBasisEquiv (singleSplit w))
      (tensorOnSum (relocate unitBasisEquiv.symm U) 1) f g = _
    unfold tensorOnSum
    simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
      wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
      Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Equiv.symm_symm]
    have hEq :
        ((fun u : {u : W // u ≠ w} => f u.val) = (fun u : {u : W // u ≠ w} => g u.val)) ↔
          (∀ u, u ≠ w → f u = g u) :=
      ⟨fun h u hu => congrFun h ⟨u, hu⟩, fun h => funext fun u => h u.val u.property⟩
    by_cases h : ∀ u, u ≠ w → f u = g u
    · rw [if_pos h, if_pos (hEq.mpr h), mul_one]
    · rw [if_neg h, if_neg (fun he => h (hEq.mp he)), mul_zero]
  have hcx_apply (W : Type) [Fintype W] [DecidableEq W] (c t : W) (hct : c ≠ t) (f g : Basis W) :
      (PlacedGate.cx ⟨(c, t), hct⟩).matrix f g =
        if ∀ u, u ≠ t → f u = g u then
          (if g c = 1 then xMatrix (f t) (g t) else if f t = g t then 1 else 0)
        else 0 := by
    change (CliffordGate.cx c t hct).matrix f g = _
    unfold CliffordGate.matrix tensorOnSum cxWireMatrix cxMatrix
    simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
      wireBasisEquiv, sumBasisEquiv, twoBasisEquiv, pairSplit,
      Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, Equiv.symm_symm]
    by_cases hrest : ∀ u, u ≠ t → f u = g u
    · rw [if_pos hrest]
      have hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => f u.val) =
          (fun u : {u : W // u ≠ c ∧ u ≠ t} => g u.val) :=
        funext fun u => hrest u.val u.property.2
      rw [if_pos hpair, mul_one, hrest c hct]
      generalize hgc : g c = bgc; generalize hft : f t = bft; generalize hgt : g t = bgt
      fin_cases bgc <;> fin_cases bft <;> fin_cases bgt <;> simp [xMatrix]
    · rw [if_neg hrest]
      by_cases hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => f u.val) =
          (fun u : {u : W // u ≠ c ∧ u ≠ t} => g u.val)
      · have hfc : f c ≠ g c := fun he => hrest fun u hu =>
          if huc : u = c then huc ▸ he else congrFun hpair ⟨u, huc, hu⟩
        rw [if_pos hpair, mul_one, if_neg (fun h => hfc h.1)]
      · rw [if_neg hpair, mul_zero]
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨[.inl (.single .x (Sum.inl k))], by simp, by simp [bohrArbitrarySlots],
      by simp [bohrFixedTCount], ?_⟩
    ext y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (bohrCleanEmbed x)]
    · rw [Matrix.mul_apply]
      have hwork : ∀ j : Fin (1 - 2), False := fun j => Nat.not_lt_zero j.val j.isLt
      have hx_mat : bohrMixedMatrix [.inl (.single .x (Sum.inl k))] y (bohrCleanEmbed x) =
          xMatrix (y (Sum.inl k)) (x k) := by
        simp only [bohrMixedMatrix, Matrix.one_mul]
        change singleLift (Sum.inl k) OneGate.x.matrix y (bohrCleanEmbed x) = _
        rw [hsingleLift, if_pos]
        · rfl
        · intro w hw
          cases w with
          | inl l => exact (hw (congrArg Sum.inl (Subsingleton.elim l k))).elim
          | inr j => exact (hwork j).elim
      have hy_emb : y = bohrCleanEmbed (fun i => y (Sum.inl i)) := by
        funext w; cases w with | inl l => rfl | inr j => exact (hwork j).elim
      rw [hx_mat, bohrCleanPrepMatrix, if_pos rfl, mul_one]
      rw [Finset.sum_eq_single (fun i => y (Sum.inl i))]
      · rw [bohrCleanPrepMatrix, if_pos hy_emb, one_mul, Matrix.submatrix_apply,
          bohrGrayFullyControlled, if_pos]
        · generalize hyk : y (Sum.inl k) = byk; generalize hxk : x k = bxk
          simp only [bohrBitEquiv, Equiv.coe_fn_mk, hyk, hxk]
          cases hck : controls k <;> fin_cases byk <;> fin_cases bxk <;> simp [xMatrix]
        · exact ⟨fun l hl => (hl (Subsingleton.elim l k)).elim,
            fun l hl => (hl (Subsingleton.elim l k)).elim⟩
      · intro x' _ hx'
        have hne : y ≠ bohrCleanEmbed x' := fun h => hx' (funext fun i => (congrFun h (Sum.inl i)).symm)
        simp [bohrCleanPrepMatrix, hne]
      · simp
    · intro z _ hz; simp [bohrCleanPrepMatrix, hz]
    · simp
  · -- For q ≥ 2, use the exact same Toffoli-chain construction with a single CX in the middle!
    have hq2 : 2 ≤ q := by omega
    -- Reuse bohr_controlled_block_workspace? No, its middle word has 4 arbitrary slots.
    -- Instead build the 0-arb word directly: Flip ++ FwdToffoli ++ [CX] ++ RevToffoli ++ Flip.
    let other : List (Fin q) := (List.finRange q).filter (fun l => decide (l ≠ k))
    have hother_nodup : other.Nodup := (List.nodup_finRange q).filter _
    have hother_mem (l : Fin q) : l ∈ other ↔ l ≠ k := by simp [other, List.mem_finRange]
    have hother_len : other.length = q - 1 := by
      have hcard : other.toFinset.card = q - 1 := by
        have heq : other.toFinset = Finset.univ.erase k := by ext l; simp [hother_mem]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      rw [← List.toFinset_card_of_nodup hother_nodup, hcard]
    let flipData : List (Fin q) := other.filter (fun l => !(controls l))
    let flipWires : List (BohrWorkSpace q) := flipData.map Sum.inl
    have hflip_nodup : flipWires.Nodup :=
      (hother_nodup.filter _).map (@Sum.inl_injective (Fin q) (Fin (q - 2)))
    have hflip_len : flipWires.length ≤ q - 1 := by
      rw [List.length_map, ← hother_len]; exact List.length_filter_le _ _
    have hflip_mem_inl (l : Fin q) : Sum.inl l ∈ flipWires ↔ l ≠ k ∧ controls l = false := by
      simp [flipWires, flipData, hother_mem]
    have hflip_mem_inr (j : Fin (q - 2)) : Sum.inr j ∉ flipWires := by simp [flipWires]
    have hother_ne : other ≠ [] := by intro h; rw [h] at hother_len; simp at hother_len; omega
    obtain ⟨c0, cs, hother_eq⟩ := List.exists_cons_of_ne_nil hother_ne
    have hcs_len : cs.length = q - 2 := by
      have := congrArg List.length hother_eq; simp only [hother_len, List.length_cons] at this; omega
    let ws : List (BohrWorkSpace q) := (List.finRange (q - 2)).map Sum.inr
    have hws_len : ws.length = q - 2 := by simp [ws]
    have hws_nodup : ws.Nodup := (List.nodup_finRange _).map (@Sum.inr_injective (Fin q) (Fin (q - 2)))
    let c0W : BohrWorkSpace q := Sum.inl c0
    let csW : List (BohrWorkSpace q) := cs.map Sum.inl
    have hcsW_len : csW.length = ws.length := by rw [List.length_map, hcs_len, hws_len]
    have hnd_cW : (c0W :: csW).Nodup := by
      have h : (other.map (Sum.inl : Fin q → BohrWorkSpace q)).Nodup :=
        hother_nodup.map (@Sum.inl_injective (Fin q) (Fin (q - 2)))
      simpa [hother_eq, c0W, csW] using h
    have hdist : ∀ a b, a ∈ c0W :: csW → b ∈ ws → a ≠ b := by
      intro a b ha hb
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact Sum.inl_ne_inr
      · obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha'; exact Sum.inl_ne_inr
    let ctrlWire : BohrWorkSpace q := ws.getLastD c0W
    have hctrl_ne_k : ctrlWire ≠ Sum.inl k := by
      by_cases hws0 : ws = []
      · simp only [ctrlWire, hws0, List.getLastD_nil, c0W]
        intro h; exact (hother_mem c0).mp (by rw [hother_eq]; exact List.mem_cons_self) (Sum.inl.inj h)
      · have hmem : ctrlWire ∈ ws := by
          have : ∀ (l : List (BohrWorkSpace q)) (d : BohrWorkSpace q), l ≠ [] → l.getLastD d ∈ l := by
            intro l; induction l with
            | nil => intro _ h; exact (h rfl).elim
            | cons a t ih =>
              intro d _; cases t with
              | nil => simp
              | cons b t' => rw [List.getLastD_cons]; exact List.mem_cons_of_mem _ (ih a (List.cons_ne_nil _ _))
          exact this ws c0W hws0
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem; rw [← hj]; exact Sum.inr_ne_inl
    -- Build forward/reverse Toffoli chains inductively with matrix & bill proofs in one pass
    have hchain_ex : ∀ (c0' : BohrWorkSpace q) (cs' ws' : List (BohrWorkSpace q)),
        cs'.length = ws'.length →
        (∀ a b, a ∈ c0' :: cs' → b ∈ ws' → a ≠ b) →
        ws'.Nodup → (c0' :: cs').Nodup →
        ∃ (fwd rev : List (PlacedGate (BohrWorkSpace q)))
          (step : Basis (BohrWorkSpace q) → Basis (BohrWorkSpace q)),
          fwd.length = cs'.length * 19 ∧ bohrPlacedTCount fwd = cs'.length * 7 ∧
          rev.length = cs'.length * 19 ∧ bohrPlacedTCount rev = cs'.length * 7 ∧
          (∀ f g, placedWordMatrix fwd f g = if f = step g then 1 else 0) ∧
          placedWordMatrix rev * placedWordMatrix fwd = 1 ∧
          (∀ g, (∀ w ∈ ws', g w = 0) →
            (∀ u, u ∉ ws' → step g u = g u) ∧
            step g (ws'.getLastD c0') = (c0' :: cs').foldl (fun acc x => acc * g x) 1) ∧
          (∀ (u : BohrWorkSpace q) (b : Qubit) (g : Basis (BohrWorkSpace q)),
            u ∉ c0' :: cs' → u ∉ ws' → step (Function.update g u b) = Function.update (step g) u b) := by
      intro c0' cs'
      induction cs' generalizing c0' with
      | nil =>
        intro ws' hlen _ _ _
        cases ws' with
        | nil =>
          refine ⟨[], [], id, by simp, by simp [bohrPlacedTCount], by simp, by simp [bohrPlacedTCount],
            fun f g => by simp [placedWordMatrix, Matrix.one_apply], by simp [placedWordMatrix],
            fun g _ => by simp, fun _ _ _ _ _ => rfl⟩
        | cons _ _ => simp at hlen
      | cons c cs'' ih =>
        intro ws' hlen hdist' hnd_w hnd_c
        cases ws' with
        | nil => simp at hlen
        | cons w ws'' =>
          have hlen' : cs''.length = ws''.length := Nat.succ.inj hlen
          have hc0c : c0' ≠ c := fun he => (List.nodup_cons.mp hnd_c).1 (he ▸ List.mem_cons_self)
          have hc0w : c0' ≠ w := hdist' c0' w List.mem_cons_self List.mem_cons_self
          have hcw : c ≠ w := hdist' c w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          have hdist'' : ∀ a b, a ∈ w :: cs'' → b ∈ ws'' → a ≠ b := fun a b ha hb => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hb)
            · exact hdist' a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
                (List.mem_cons_of_mem _ hb)
          have hnd_w' : ws''.Nodup := (List.nodup_cons.mp hnd_w).2
          have hnd_c' : (w :: cs'').Nodup :=
            List.nodup_cons.mpr ⟨fun hw => hdist' w w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
              List.mem_cons_self rfl, (List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2).2⟩
          obtain ⟨fwd', rev', step', hfl', hft', hrl', hrt', hfmat', hinv', heval', hupd'⟩ :=
            ih w ws'' hlen' hdist'' hnd_w' hnd_c'
          let tof := bohrToffoliWord c0' c w hc0c hc0w hcw
          let tmap (g : Basis (BohrWorkSpace q)) : Basis (BohrWorkSpace q) :=
            Function.update g w (g w + g c0' * g c)
          have htmap_invol (g : Basis (BohrWorkSpace q)) : tmap (tmap g) = g := by
            funext u; by_cases hu : u = w
            · subst hu; simp only [tmap, Function.update_self, Function.update_of_ne hc0w,
                Function.update_of_ne hcw]
              have hfin2 (a b : Qubit) : (a + b) + b = a := by fin_cases a <;> fin_cases b <;> rfl
              exact hfin2 (g u) (g c0' * g c)
            · simp [tmap, hu]
          have htof_mat (f g : Basis (BohrWorkSpace q)) :
              placedWordMatrix tof f g = if f = tmap g then 1 else 0 :=
            bohr_toffoli_word_matrix c0' c w hc0c hc0w hcw f g
          have htof_sq : placedWordMatrix tof * placedWordMatrix tof = 1 := by
            ext f g
            rw [Matrix.mul_apply, Finset.sum_eq_single (tmap g)]
            · rw [htof_mat, htof_mat, htmap_invol, if_pos rfl, mul_one, Matrix.one_apply]
            · intro h _ hh; rw [htof_mat h g, if_neg hh, mul_zero]
            · simp
          have htb := bohr_toffoli_word_bills c0' c w hc0c hc0w hcw
          refine ⟨tof ++ fwd', rev' ++ tof, fun g => step' (tmap g), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.length_append, htb.1, hfl', List.length_cons]; omega
          · unfold bohrPlacedTCount at htb hft' ⊢; rw [List.countP_append, htb.2, hft', List.length_cons]; omega
          · rw [List.length_append, htb.1, hrl', List.length_cons]; omega
          · unfold bohrPlacedTCount at htb hrt' ⊢; rw [List.countP_append, htb.2, hrt', List.length_cons]; omega
          · intro f g
            rw [placedWord_append, Matrix.mul_apply, Finset.sum_eq_single (tmap g)]
            · rw [htof_mat, if_pos rfl, mul_one, hfmat']
            · intro h _ hh; rw [htof_mat h g, if_neg hh, mul_zero]
            · simp
          · rw [placedWord_append, placedWord_append]
            calc
              placedWordMatrix tof * placedWordMatrix rev' * (placedWordMatrix fwd' * placedWordMatrix tof)
                = placedWordMatrix tof * (placedWordMatrix rev' * placedWordMatrix fwd') * placedWordMatrix tof := by
                    simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hinv', Matrix.mul_one, htof_sq]
          · intro g hzero
            have hz' : ∀ u ∈ ws'', tmap g u = 0 := fun u hu => by
              have huw : u ≠ w := fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hu)
              simp [tmap, huw, hzero u (List.mem_cons_of_mem _ hu)]
            obtain ⟨hfix, hlast⟩ := heval' (tmap g) hz'
            refine ⟨fun u hu => ?_, ?_⟩
            · dsimp only
              simp only [List.mem_cons, not_or] at hu
              rw [hfix u hu.2]; simp [tmap, hu.1]
            · dsimp only
              rw [List.getLastD_cons, hlast, List.foldl_cons, List.foldl_cons, List.foldl_cons,
                one_mul, one_mul]
              have htw : tmap g w = g c0' * g c := by simp [tmap, hzero w List.mem_cons_self]
              rw [htw]
              have hcs_eq : ∀ x ∈ cs'', tmap g x = g x := fun x hx => by
                have hxw : x ≠ w := hdist' x w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
                  List.mem_cons_self
                simp [tmap, hxw]
              have hfold : ∀ (a : Qubit) (xs : List (BohrWorkSpace q)), (∀ x ∈ xs, tmap g x = g x) →
                  xs.foldl (fun acc x => acc * tmap g x) a = xs.foldl (fun acc x => acc * g x) a := by
                intro a xs hxs; induction xs generalizing a with
                | nil => rfl
                | cons x xs' ihx =>
                  rw [List.foldl_cons, List.foldl_cons, hxs x List.mem_cons_self,
                    ihx _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
              exact hfold _ cs'' hcs_eq
          · intro u b g huc huw
            dsimp only
            simp only [List.mem_cons, not_or] at huc huw
            have hcomm : tmap (Function.update g u b) = Function.update (tmap g) u b := by
              funext v
              by_cases hvu : v = u
              · subst hvu; simp [tmap, huw.1]
              · by_cases hvw : v = w
                · subst hvw; simp [tmap, Ne.symm huc.1, Ne.symm huc.2.1, Ne.symm huw.1]
                · simp [tmap, hvu, hvw]
            rw [hcomm]
            exact hupd' u b (tmap g) (by simp [huw.1, huc.2.2]) huw.2
    obtain ⟨fwdPlaced, revPlaced, step, hfl, hft, hrl, hrt, hfmat, hinv, heval, hupd⟩ :=
      hchain_ex c0W csW ws hcsW_len hdist hws_nodup hnd_cW
    let flipWord : List (PlacedGate (BohrWorkSpace q)) := flipWires.map (.single .x ·)
    let midPlaced : List (PlacedGate (BohrWorkSpace q)) := [.cx ⟨(ctrlWire, Sum.inl k), hctrl_ne_k⟩]
    let allPlaced : List (PlacedGate (BohrWorkSpace q)) :=
      flipWord ++ fwdPlaced ++ midPlaced ++ revPlaced ++ flipWord
    let fullWord : List (BohrMixedGate (BohrWorkSpace q)) := allPlaced.map Sum.inl
    refine ⟨fullWord, ?_, ?_, ?_, ?_⟩
    · rw [if_neg hq1]
      simp only [fullWord, allPlaced, flipWord, midPlaced, List.length_map, List.length_append,
        List.length_cons, List.length_nil, hfl, hrl, csW, hcs_len]
      omega
    · simp only [fullWord, bohrArbitrarySlots, List.countP_map]
      exact List.countP_eq_zero.mpr fun _ _ => by simp
    · have hft_map : bohrFixedTCount fullWord = bohrPlacedTCount allPlaced := by
        unfold fullWord bohrFixedTCount bohrPlacedTCount
        rw [List.countP_map]; congr 1; funext g; cases g <;> rfl
      have hflip_T : bohrPlacedTCount flipWord = 0 := by
        unfold flipWord bohrPlacedTCount
        rw [List.countP_map]; exact List.countP_eq_zero.mpr fun _ _ => by simp
      have hmid_T : bohrPlacedTCount midPlaced = 0 := by simp [midPlaced, bohrPlacedTCount]
      rw [hft_map]
      simp only [allPlaced, bohrPlacedTCount, List.countP_append] at *
      rw [hflip_T, hmid_T, hft, hrt]; simp only [csW, List.length_map, hcs_len]; omega
    · -- Matrix equality on clean-zero workspace
      have hmap_mat : bohrMixedMatrix fullWord = placedWordMatrix allPlaced := by
        dsimp [fullWord]
        induction allPlaced with
        | nil => rfl
        | cons g gs ih => simp [bohrMixedMatrix, placedWordMatrix, ih]
      rw [hmap_mat]
      have hhkc : Sum.inl k ∉ c0W :: csW := by
        intro hkmem
        have : k ∈ other := by
          rw [hother_eq]
          rcases List.mem_cons.mp hkmem with he | he
          · exact Sum.inl.inj he ▸ List.mem_cons_self
          · obtain ⟨l, hl, hle⟩ := List.mem_map.mp he; exact Sum.inl.inj hle ▸ List.mem_cons_of_mem _ hl
        exact (hother_mem k).mp this rfl
      have hhkw : Sum.inl k ∉ ws := by simp [ws]
      let fmap (g : Basis (BohrWorkSpace q)) : Basis (BohrWorkSpace q) :=
        fun u => if u ∈ flipWires then g u + 1 else g u
      have hfmap_invol (g : Basis (BohrWorkSpace q)) : fmap (fmap g) = g := by
        funext u; dsimp [fmap]
        by_cases hu : u ∈ flipWires
        · rw [if_pos hu, if_pos hu]
          have hfin2 (a : Qubit) : (a + 1) + 1 = a := by fin_cases a <;> rfl
          exact hfin2 (g u)
        · rw [if_neg hu, if_neg hu]
      have hflip_mat (f g : Basis (BohrWorkSpace q)) :
          placedWordMatrix flipWord f g = if f = fmap g then 1 else 0 := by
        have hgen : ∀ (ls : List (BohrWorkSpace q)), ls.Nodup →
            ∀ f g : Basis (BohrWorkSpace q),
              placedWordMatrix (ls.map (.single .x ·)) f g =
                if f = (fun u => if u ∈ ls then g u + 1 else g u) then 1 else 0 := by
          intro ls; induction ls with
          | nil =>
            intro _ f g
            have hfun : (fun u : BohrWorkSpace q => if u ∈ ([] : List (BohrWorkSpace q)) then g u + 1 else g u) = g := by
              funext u; simp only [List.not_mem_nil, ↓reduceIte]
            rw [hfun]; simp [placedWordMatrix, Matrix.one_apply]
          | cons a t ih =>
            intro hnd f g
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, placedWordMatrix]
            let g' : Basis (BohrWorkSpace q) := Function.update g a (g a + 1)
            have hx_g (h : Basis (BohrWorkSpace q)) :
                (PlacedGate.single .x a).matrix h g = if h = g' then 1 else 0 := by
              change singleLift a OneGate.x.matrix h g = _
              rw [hsingleLift]
              have hiff : ((∀ u, u ≠ a → h u = g u) ∧ h a = g a + 1) ↔ h = g' :=
                ⟨fun ⟨hr, ha⟩ => funext fun u => by
                    by_cases hu : u = a
                    · subst hu; simpa [g'] using ha
                    · simp [g', hu, hr u hu],
                 fun he => he ▸ ⟨fun u hu => by simp [g', hu], by simp [g']⟩⟩
              change (if ∀ u, u ≠ a → h u = g u then xMatrix (h a) (g a) else 0) = _
              rw [xMatrix_apply_eq_one_iff]
              by_cases he : h = g'
              · obtain ⟨hr, ha⟩ := hiff.mpr he
                rw [if_pos he, if_pos hr, if_pos ha]
              · rw [if_neg he]
                by_cases hr : ∀ u, u ≠ a → h u = g u
                · have hne : h a ≠ g a + 1 := fun ha => he (hiff.mp ⟨hr, ha⟩)
                  rw [if_pos hr, if_neg hne]
                · rw [if_neg hr]
            rw [Matrix.mul_apply, Finset.sum_eq_single g']
            · rw [hx_g, if_pos rfl, mul_one, ih hnd.2 f g']
              have hfun : (fun u => if u ∈ t then g' u + 1 else g' u) =
                  (fun u => if u ∈ a :: t then g u + 1 else g u) := by
                funext u; by_cases hu : u = a
                · subst hu; simp [g', hnd.1]
                · simp [g', hu]
              rw [hfun]
            · intro h _ hh; rw [hx_g, if_neg hh, mul_zero]
            · simp
        exact hgen flipWires hflip_nodup f g
      ext y x
      rw [Matrix.mul_apply, Finset.sum_eq_single (bohrCleanEmbed x)]
      · rw [bohrCleanPrepMatrix, if_pos rfl, mul_one]
        let F := placedWordMatrix flipWord
        let Fwd := placedWordMatrix fwdPlaced
        let Mid := placedWordMatrix midPlaced
        let Rev := placedWordMatrix revPlaced
        have hall_eq : placedWordMatrix allPlaced = F * Rev * Mid * Fwd * F := by
          simp only [allPlaced, placedWord_append, F, Fwd, Mid, Rev, Matrix.mul_assoc]
        rw [hall_eq]
        have hmul_perm (M P : CMatrix (Basis (BohrWorkSpace q)) (Basis (BohrWorkSpace q)))
            (σ : Basis (BohrWorkSpace q) → Basis (BohrWorkSpace q))
            (hP : ∀ f g, P f g = if f = σ g then 1 else 0) (f g : Basis (BohrWorkSpace q)) :
            (M * P) f g = M f (σ g) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (σ g)]
          · simp [hP]
          · intro h _ hh; simp [hP, hh]
          · simp
        have hperm_mul (P M : CMatrix (Basis (BohrWorkSpace q)) (Basis (BohrWorkSpace q)))
            (σ : Basis (BohrWorkSpace q) → Basis (BohrWorkSpace q))
            (hσ : ∀ g, σ (σ g) = g) (hP : ∀ f g, P f g = if f = σ g then 1 else 0)
            (f g : Basis (BohrWorkSpace q)) :
            (P * M) f g = M (σ f) g := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (σ f)]
          · simp [hP, hσ]
          · intro h _ hh; simp [hP, show f ≠ σ h from fun he => hh (by rw [he, hσ])]
          · simp
        let x1 := fmap (bohrCleanEmbed x)
        let x2 := step x1
        let y1 := fmap y
        rw [hmul_perm _ F fmap hflip_mat, hmul_perm _ Fwd step hfmat, Matrix.mul_assoc F,
          hperm_mul F (Rev * Mid) fmap hfmap_invol hflip_mat]
        have hx1_zero : ∀ w ∈ ws, x1 w = 0 := fun w hw => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
          dsimp [x1, fmap]; rw [if_neg (hflip_mem_inr j)]; rfl
        obtain ⟨hx2_fix, hx2_last⟩ := heval x1 hx1_zero
        have hx1_other (l : Fin q) (hl : l ≠ k) :
            x1 (Sum.inl l) = if decide (x l = 1) = controls l then 1 else 0 := by
          dsimp [x1, fmap]
          by_cases hcl : controls l = false
          · rw [if_pos ((hflip_mem_inl l).mpr ⟨hl, hcl⟩)]
            change x l + 1 = _; generalize hxl : x l = bxl; fin_cases bxl <;> simp [hcl]
          · have hct := Bool.eq_true_of_not_eq_false hcl
            rw [if_neg (fun h => hcl ((hflip_mem_inl l).mp h).2)]
            change x l = _; generalize hxl : x l = bxl; fin_cases bxl <;> simp [hct]
        have hx1_k : x1 (Sum.inl k) = x k := by
          dsimp [x1, fmap]; rw [if_neg (fun h => ((hflip_mem_inl k).mp h).1 rfl)]; rfl
        have hctrl_iff : x2 ctrlWire = 1 ↔ ∀ l : Fin q, l ≠ k → bohrBitEquiv x l = controls l := by
          change step x1 (ws.getLastD c0W) = 1 ↔ _
          rw [hx2_last]
          have hfold_one : ∀ (xs : List (BohrWorkSpace q)),
              xs.foldl (fun acc u => acc * x1 u) (1 : Qubit) = 1 ↔ ∀ u ∈ xs, x1 u = 1 := by
            intro xs
            have hgen : ∀ (a : Qubit),
                xs.foldl (fun acc u => acc * x1 u) a = 1 ↔ a = 1 ∧ ∀ u ∈ xs, x1 u = 1 := by
              induction xs with
              | nil => intro a; simp
              | cons u us ih =>
                intro a; rw [List.foldl_cons, ih]
                have hm : a * x1 u = 1 ↔ a = 1 ∧ x1 u = 1 := by
                  generalize hxu : x1 u = bxu; fin_cases a <;> fin_cases bxu <;> decide
                simp [hm, and_assoc]
            simpa using hgen 1
          rw [hfold_one]
          constructor
          · intro hall l hl
            have hmem : Sum.inl l ∈ c0W :: csW := by
              have hl' := (hother_mem l).mpr hl; rw [hother_eq] at hl'
              rcases List.mem_cons.mp hl' with rfl | hcs'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hcs')
            have h1 := hall (Sum.inl l) hmem; rw [hx1_other l hl] at h1
            by_contra hne; simp [bohrBitEquiv] at hne; simp [hne] at h1
          · intro hall u hu
            have : ∃ l : Fin q, l ≠ k ∧ u = Sum.inl l := by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨c0, (hother_mem c0).mp (by rw [hother_eq]; exact List.mem_cons_self), rfl⟩
              · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu'
                exact ⟨l, (hother_mem l).mp (by rw [hother_eq]; exact List.mem_cons_of_mem _ hl), rfl⟩
            obtain ⟨l, hl, rfl⟩ := this
            rw [hx1_other l hl]; have := hall l hl; simp [bohrBitEquiv] at this; simp [this]
        have hmid_mat (f g : Basis (BohrWorkSpace q)) :
            Mid f g = if ∀ w, w ≠ Sum.inl k → f w = g w then
              (if g ctrlWire = 1 then xMatrix (f (Sum.inl k)) (g (Sum.inl k)) else
                if f (Sum.inl k) = g (Sum.inl k) then 1 else 0) else 0 := by
          dsimp [Mid, midPlaced]; simp only [placedWordMatrix, Matrix.one_mul]
          exact hcx_apply (BohrWorkSpace q) ctrlWire (Sum.inl k) hctrl_ne_k f g
        let x2_0 := Function.update x2 (Sum.inl k) 0
        let x2_1 := Function.update x2 (Sum.inl k) 1
        have hx2_01 : x2_0 ≠ x2_1 := fun h => by have := congrFun h (Sum.inl k); simp [x2_0, x2_1] at this
        have hRev_eval (b : Qubit) (v : Basis (BohrWorkSpace q)) :
            Rev v (Function.update x2 (Sum.inl k) b) =
              if v = Function.update x1 (Sum.inl k) b then 1 else 0 := by
          rw [← hupd (Sum.inl k) b x1 hhkc hhkw]
          have hmul : (Rev * Fwd) v (Function.update x1 (Sum.inl k) b) =
              (1 : CMatrix _ _) v (Function.update x1 (Sum.inl k) b) :=
            congrArg (fun M : CMatrix _ _ => M v (Function.update x1 (Sum.inl k) b)) hinv
          rw [hmul_perm Rev Fwd step hfmat] at hmul
          simpa [Matrix.one_apply] using hmul
        have hRM : (Rev * Mid) y1 x2 = Rev y1 x2_0 * Mid x2_0 x2 + Rev y1 x2_1 * Mid x2_1 x2 := by
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({x2_0, x2_1} : Finset _))]
          · rw [Finset.sum_pair hx2_01]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            have hnot : ¬(∀ w, w ≠ Sum.inl k → z w = x2 w) := by
              intro hzx; generalize hzk : z (Sum.inl k) = bzk; fin_cases bzk
              · exact hz.1 (funext fun w => by by_cases hw : w = Sum.inl k <;> simp [x2_0, hw, hzk, hzx])
              · exact hz.2 (funext fun w => by by_cases hw : w = Sum.inl k <;> simp [x2_1, hw, hzk, hzx])
            rw [hmid_mat z x2, if_neg hnot, mul_zero]
        rw [hRM, hRev_eval 0 y1, hRev_eval 1 y1]
        have hx2_k : x2 (Sum.inl k) = x k := by dsimp [x2]; rw [hx2_fix (Sum.inl k) hhkw, hx1_k]
        rw [hmid_mat x2_0 x2, if_pos (fun w hw => by simp [x2_0, hw]),
          hmid_mat x2_1 x2, if_pos (fun w hw => by simp [x2_1, hw])]
        simp only [x2_0, x2_1, Function.update_self, hx2_k]
        rw [Matrix.mul_apply]
        by_cases hy0 : ∀ j : Fin (q - 2), y (Sum.inr j) = 0
        · let yData : Basis (Fin q) := fun i => y (Sum.inl i)
          have hy_emb : y = bohrCleanEmbed yData := by
            funext w; cases w with | inl i => rfl | inr j => exact hy0 j
          rw [Finset.sum_eq_single yData]
          · rw [bohrCleanPrepMatrix, if_pos hy_emb, one_mul, Matrix.submatrix_apply]
            have hy1_iff (b : Qubit) :
                y1 = Function.update x1 (Sum.inl k) b ↔
                  (∀ l, l ≠ k → yData l = x l) ∧ yData k = b := by
              constructor
              · intro he; refine ⟨fun l hl => ?_, ?_⟩
                · have h1 := congrFun he (Sum.inl l)
                  simp only [Function.update_of_ne (fun h => hl (Sum.inl.inj h)), y1, x1, fmap,
                    bohrCleanEmbed] at h1
                  by_cases hfl : Sum.inl l ∈ flipWires
                  · rw [if_pos hfl, if_pos hfl] at h1; exact add_right_cancel h1
                  · rw [if_neg hfl, if_neg hfl] at h1; exact h1
                · have h1 := congrFun he (Sum.inl k)
                  have hnk : Sum.inl k ∉ flipWires := fun h => ((hflip_mem_inl k).mp h).1 rfl
                  simp only [Function.update_self, y1, fmap, if_neg hnk] at h1
                  exact h1
              · rintro ⟨hrest, hk⟩; funext w; cases w with
                | inl l =>
                  by_cases hlk : l = k
                  · subst hlk
                    have hnk : Sum.inl l ∉ flipWires := fun h => ((hflip_mem_inl l).mp h).1 rfl
                    simp only [Function.update_self, y1, fmap, if_neg hnk]
                    exact hk
                  · simp only [Function.update_of_ne (fun h => hlk (Sum.inl.inj h)), y1, x1, fmap]
                    have hx_inl : bohrCleanEmbed x (Sum.inl l) = x l := rfl
                    have hyl : y (Sum.inl l) = x l := hrest l hlk
                    rw [hx_inl, hyl]
                | inr j =>
                  simp only [Function.update_of_ne Sum.inr_ne_inl, y1, x1, fmap,
                    if_neg (hflip_mem_inr j)]
                  have hx_inr : bohrCleanEmbed x (Sum.inr j) = 0 := rfl
                  rw [hx_inr]; exact hy0 j
            simp only [hy1_iff 0, hy1_iff 1]
            unfold bohrGrayFullyControlled
            by_cases hrest : ∀ l, l ≠ k → yData l = x l
            · by_cases hctrl : x2 ctrlWire = 1
              · have hcx := hctrl_iff.mp hctrl
                have hcy : ∀ l, l ≠ k → bohrBitEquiv yData l = controls l := fun l hl => by
                  simpa [bohrBitEquiv, hrest l hl] using hcx l hl
                conv_rhs => rw [if_pos ⟨hcy, hcx⟩]
                rw [if_pos hctrl, if_pos hctrl]
                have hif0 : ((∀ l, l ≠ k → yData l = x l) ∧ yData k = 0) ↔ yData k = 0 :=
                  and_iff_right hrest
                have hif1 : ((∀ l, l ≠ k → yData l = x l) ∧ yData k = 1) ↔ yData k = 1 :=
                  and_iff_right hrest
                simp only [hif0, hif1, bohrBitEquiv, Equiv.coe_fn_mk]
                have hy01 : yData k = 0 ∨ yData k = 1 := by
                  match yData k with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; rfl
                have hx01 : x k = 0 ∨ x k = 1 := by
                  match x k with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; rfl
                rcases hy01 with hyk | hyk <;> rcases hx01 with hxk | hxk <;>
                  cases hck : controls k <;> simp [hyk, hxk, xMatrix]
              · have hnotx : ¬(∀ l, l ≠ k → bohrBitEquiv x l = controls l) := hctrl_iff.not.mp hctrl
                conv_rhs => rw [if_neg (fun h => hnotx h.2)]
                rw [if_neg hctrl, if_neg hctrl]
                have heq_iff : bohrBitEquiv yData = bohrBitEquiv x ↔ yData k = x k := by
                  rw [bohrBitEquiv.apply_eq_iff_eq]
                  exact ⟨fun h => congrFun h k, fun hk => funext fun l => if hl : l = k then hl ▸ hk else hrest l hl⟩
                have hif0 : ((∀ l, l ≠ k → yData l = x l) ∧ yData k = 0) ↔ yData k = 0 :=
                  and_iff_right hrest
                have hif1 : ((∀ l, l ≠ k → yData l = x l) ∧ yData k = 1) ↔ yData k = 1 :=
                  and_iff_right hrest
                simp only [heq_iff, hif0, hif1]
                have hy01 : yData k = 0 ∨ yData k = 1 := by
                  match yData k with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; rfl
                have hx01 : x k = 0 ∨ x k = 1 := by
                  match x k with | ⟨0, _⟩ => left; rfl | ⟨1, _⟩ => right; rfl
                rcases hy01 with hyk | hyk <;> rcases hx01 with hxk | hxk <;>
                  simp [hyk, hxk]
            · have hne_xy : bohrBitEquiv yData ≠ bohrBitEquiv x := fun h => hrest fun l _ =>
                congrFun (bohrBitEquiv.injective h) l
              have hnot_both : ¬((∀ l, l ≠ k → bohrBitEquiv yData l = controls l) ∧
                  (∀ l, l ≠ k → bohrBitEquiv x l = controls l)) := by
                rintro ⟨hyc, hxc⟩
                exact hrest fun l hl => by
                  have h1 := (hyc l hl).trans (hxc l hl).symm
                  simp only [bohrBitEquiv, Equiv.coe_fn_mk] at h1
                  generalize hyl : yData l = byl at h1; generalize hxl : x l = bxl at h1
                  fin_cases byl <;> fin_cases bxl <;> (try rfl) <;> simp at h1
              simp [hrest, hne_xy, hnot_both]
          · intro x' _ hx'
            have hne : y ≠ bohrCleanEmbed x' := fun h => hx' (funext fun i => (congrFun h (Sum.inl i)).symm)
            simp [bohrCleanPrepMatrix, hne]
          · simp
        · push_neg at hy0; obtain ⟨j₀, hj₀⟩ := hy0
          have hy1_ne (b : Qubit) : y1 ≠ Function.update x1 (Sum.inl k) b := by
            intro h; have h1 := congrFun h (Sum.inr j₀)
            simp only [Function.update_of_ne Sum.inr_ne_inl, y1, x1, fmap,
              if_neg (hflip_mem_inr j₀), bohrCleanEmbed, Sum.elim_inr] at h1
            exact hj₀ h1
          rw [if_neg (hy1_ne 0), if_neg (hy1_ne 1), zero_mul, zero_mul, add_zero]
          symm; refine Finset.sum_eq_zero fun x' _ => ?_
          have hne : y ≠ bohrCleanEmbed x' := fun h => hj₀ (by simpa [bohrCleanEmbed] using congrFun h (Sum.inr j₀))
          simp [bohrCleanPrepMatrix, hne]
      · intro z _ hz; simp [bohrCleanPrepMatrix, hz]
      · simp

/-- Sharpened exact clean-workspace mixed circuit for ANY `h`-qubit unitary (`h ≥ 1`) with
`≤ 4 · 4^h` arbitrary one-qubit slots and `≤ 80 · h^2 · 4^h` non-arbitrary placed gates. -/
private theorem sharpened_workspace_mixed_word {h : ℕ} (hh : 0 < h)
    (A : Matrix (BohrBitWord h) (BohrBitWord h) ℂ) (hA : Aᴴ * A = 1) :
    ∃ word : List (BohrMixedGate (BohrWorkSpace h)),
      (word.countP fun g => match g with | .inl _ => true | .inr _ => false) ≤ 80 * h ^ 2 * 4 ^ h ∧
      bohrArbitrarySlots word ≤ 4 * 4 ^ h ∧
      bohrMixedMatrix word * bohrCleanPrepMatrix h =
        bohrCleanPrepMatrix h * A.submatrix bohrBitEquiv bohrBitEquiv := by
  let fixedCount (w : List (BohrMixedGate (BohrWorkSpace h))) : ℕ :=
    w.countP fun g => match g with | .inl _ => true | .inr _ => false
  have hfc_app (u v : List (BohrMixedGate (BohrWorkSpace h))) :
      fixedCount (u ++ v) = fixedCount u + fixedCount v := List.countP_append
  have harb_app (u v : List (BohrMixedGate (BohrWorkSpace h))) :
      bohrArbitrarySlots (u ++ v) = bohrArbitrarySlots u + bohrArbitrarySlots v := List.countP_append
  have hmix_app (u v : List (BohrMixedGate (BohrWorkSpace h))) :
      bohrMixedMatrix (u ++ v) = bohrMixedMatrix v * bohrMixedMatrix u := by
    induction u with
    | nil => simp [bohrMixedMatrix]
    | cons g u ih => cases g <;> simp [bohrMixedMatrix, ih, Matrix.mul_assoc]
  have hfc_le_len (w : List (BohrMixedGate (BohrWorkSpace h))) : fixedCount w ≤ w.length :=
    List.countP_le_length
  -- Build a sharpened mixed word for any single two-level unitary (x, y, U)
  have htwo_word (x y : BohrBitWord h) (hxy : x ≠ y)
      (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
      ∃ word : List (BohrMixedGate (BohrWorkSpace h)),
        fixedCount word ≤ 80 * h ^ 2 ∧
        bohrArbitrarySlots word ≤ 4 ∧
        bohrMixedMatrix word * bohrCleanPrepMatrix h =
          bohrCleanPrepMatrix h * (bohrGrayTwoLevel x y U).submatrix bohrBitEquiv bohrBitEquiv := by
    obtain ⟨path, hp, hadj, hblock, hcount⟩ := bohr_gray_two_level_reduction x y hxy U
    have hswap_mat (a b : BohrBitWord h) (hab : a ≠ b) :
        bohrGrayTwoLevel a b (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
          (Equiv.swap a b).permMatrix ℂ := by
      ext i j
      by_cases hi : i = a
      · rw [hi]
        by_cases hj : j = a
        · rw [hj]; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Equiv.toPEquiv_apply, Equiv.swap_apply_left, hab.symm]
        · by_cases hj' : j = b
          · rw [hj']; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
              Equiv.toPEquiv_apply, Equiv.swap_apply_left, hab.symm]
          · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
              Equiv.toPEquiv_apply, Equiv.swap_apply_left, hj, hj', Ne.symm hj']
      · by_cases hi' : i = b
        · rw [hi']
          by_cases hj : j = a
          · rw [hj]; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
              Equiv.toPEquiv_apply, Equiv.swap_apply_right, hab.symm]
          · by_cases hj' : j = b
            · rw [hj']; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                Equiv.toPEquiv_apply, Equiv.swap_apply_right, hab, hab.symm]
            · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                Equiv.toPEquiv_apply, Equiv.swap_apply_right, hab.symm, hj, hj', Ne.symm hj]
        · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
            Equiv.toPEquiv_apply, Equiv.swap_apply_of_ne_of_ne hi hi', hi, hi']
    have hpath_word (ps : List (BohrBitWord h × BohrBitWord h))
        (hps : ∀ p ∈ ps, (bohrGrayDifference p.1 p.2).card = 1) :
        ∃ w : List (BohrMixedGate (BohrWorkSpace h)),
          fixedCount w ≤ ps.length * (40 * h) ∧
          bohrArbitrarySlots w = 0 ∧
          bohrMixedMatrix w * bohrCleanPrepMatrix h =
            bohrCleanPrepMatrix h *
              ((bohrGrayPermutation ps).permMatrix ℂ)ᴴ.submatrix bohrBitEquiv bohrBitEquiv := by
      induction ps with
      | nil =>
        refine ⟨[], by simp [fixedCount], by simp [bohrArbitrarySlots], ?_⟩
        simp [bohrMixedMatrix, bohrGrayPermutation, Matrix.submatrix_one_equiv]
      | cons p rest ih =>
        have hstep := hps p List.mem_cons_self
        have hne : p.1 ≠ p.2 := fun he => by rw [he] at hstep; simp [bohrGrayDifference] at hstep
        obtain ⟨k, hk⟩ := bohr_gray_adjacent_is_controlled p.1 p.2 hstep !![0, 1; 1, 0]
        obtain ⟨w1, h1l, h1a, _, h1m⟩ := controlled_x_zero_arb_workspace hh k p.1
        obtain ⟨w2, h2f, h2a, h2m⟩ := ih (fun r hr => hps r (List.mem_cons_of_mem _ hr))
        have h1f : fixedCount w1 ≤ 40 * h := (hfc_le_len w1).trans (h1l.trans (by split_ifs <;> omega))
        refine ⟨w1 ++ w2, ?_, ?_, ?_⟩
        · rw [hfc_app, List.length_cons, Nat.add_mul, one_mul]; omega
        · rw [harb_app, h1a, h2a]
        · rw [hmix_app, Matrix.mul_assoc, h1m, ← Matrix.mul_assoc, h2m, Matrix.mul_assoc,
            Matrix.submatrix_mul_equiv _ _ bohrBitEquiv bohrBitEquiv bohrBitEquiv, ← hk,
            hswap_mat p.1 p.2 hne]
          congr 2
          have he : bohrGrayPermutation (p :: rest) = bohrGrayPermutation rest * Equiv.swap p.1 p.2 := rfl
          rw [he, Matrix.permMatrix_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_permMatrix]
          have hsw : (Equiv.swap p.1 p.2)⁻¹ = Equiv.swap p.1 p.2 := Equiv.symm_swap p.1 p.2
          rw [Matrix.conjTranspose_permMatrix, hsw]
    obtain ⟨wF, hFf, hFa, hFm⟩ := hpath_word path hp
    obtain ⟨wB, hBf, hBa, hBm⟩ := hpath_word path.reverse (fun p hp' => hp p (List.mem_reverse.mp hp'))
    obtain ⟨k, hk⟩ := bohr_gray_adjacent_is_controlled (bohrGrayPermutation path x) y hadj U
    let Uu : Matrix.unitaryGroup (Fin 2) ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩
    obtain ⟨wM, hMl, hMa, _, hMm⟩ := bohr_controlled_block_workspace hh k (bohrGrayPermutation path x) Uu
    have hMf : fixedCount wM ≤ 40 * h := by
      have h1 := hfc_le_len wM
      refine h1.trans (hMl.trans ?_)
      split_ifs <;> omega
    have hMa4 : bohrArbitrarySlots wM ≤ 4 := hMa.trans (by split_ifs <;> omega)
    have hperm_rev : bohrGrayPermutation path.reverse = (bohrGrayPermutation path).symm := by
      have happ (u v : List (BohrBitWord h × BohrBitWord h)) :
          bohrGrayPermutation (u ++ v) = (bohrGrayPermutation u).trans (bohrGrayPermutation v) := by
        induction u with | nil => simp [bohrGrayPermutation] | cons _ _ ih => simp [bohrGrayPermutation, ih, Equiv.trans_assoc]
      have hgen : ∀ ps : List (BohrBitWord h × BohrBitWord h),
          bohrGrayPermutation ps.reverse = (bohrGrayPermutation ps).symm := by
        intro ps; induction ps with
        | nil => rfl
        | cons _ _ ih =>
          simp only [List.reverse_cons, happ, ih, bohrGrayPermutation, Equiv.trans_refl]
          ext z; simp [Equiv.symm_trans_apply]
      exact hgen path
    refine ⟨wF ++ wM ++ wB, ?_, ?_, ?_⟩
    · rw [hfc_app, hfc_app]
      have hbl : path.reverse.length = path.length := List.length_reverse
      rw [hbl] at hBf
      calc
        fixedCount wF + fixedCount wM + fixedCount wB
          ≤ path.length * (40 * h) + 40 * h + path.length * (40 * h) := by omega
        _ = (2 * path.length + 1) * (40 * h) := by ring
        _ ≤ (2 * h - 1) * (40 * h) := Nat.mul_le_mul_right _ hcount
        _ ≤ (2 * h) * (40 * h) := Nat.mul_le_mul_right _ (by omega)
        _ = 80 * h ^ 2 := by ring
    · rw [harb_app, harb_app, hFa, hBa]; omega
    · have hinv_symm : (bohrGrayPermutation path).symm⁻¹ = bohrGrayPermutation path :=
        Equiv.symm_symm _
      calc
        bohrMixedMatrix (wF ++ wM ++ wB) * bohrCleanPrepMatrix h
          = bohrMixedMatrix wB * (bohrMixedMatrix wM * (bohrMixedMatrix wF * bohrCleanPrepMatrix h)) := by
              rw [hmix_app, hmix_app]; simp only [Matrix.mul_assoc]
        _ = bohrMixedMatrix wB * ((bohrMixedMatrix wM * bohrCleanPrepMatrix h) *
              ((bohrGrayPermutation path).permMatrix ℂ)ᴴ.submatrix bohrBitEquiv bohrBitEquiv) := by
              rw [hFm]; simp only [Matrix.mul_assoc]
        _ = (bohrMixedMatrix wB * bohrCleanPrepMatrix h) *
              ((bohrGrayFullyControlled k (bohrGrayPermutation path x) U).submatrix bohrBitEquiv bohrBitEquiv *
                ((bohrGrayPermutation path).permMatrix ℂ)ᴴ.submatrix bohrBitEquiv bohrBitEquiv) := by
              rw [show U = Uu.val from rfl, ← Matrix.mul_assoc (bohrMixedMatrix wB),
                Matrix.mul_assoc (bohrMixedMatrix wB), hMm]
              simp only [Matrix.mul_assoc]
        _ = bohrCleanPrepMatrix h *
              (((bohrGrayPermutation path.reverse).permMatrix ℂ)ᴴ *
                (bohrGrayFullyControlled k (bohrGrayPermutation path x) U *
                  ((bohrGrayPermutation path).permMatrix ℂ)ᴴ)).submatrix bohrBitEquiv bohrBitEquiv := by
              rw [hBm]; simp only [Matrix.mul_assoc,
                Matrix.submatrix_mul_equiv _ _ bohrBitEquiv bohrBitEquiv bohrBitEquiv]
        _ = bohrCleanPrepMatrix h * (bohrGrayTwoLevel x y U).submatrix bohrBitEquiv bohrBitEquiv := by
              rw [hperm_rev, Matrix.conjTranspose_permMatrix, hinv_symm, ← hk,
                ← Matrix.mul_assoc, hblock]
  obtain ⟨twoWord, hlen, htwo, hret⟩ := bohr_streaming_bit_word hh A hA
  have hbuild : ∀ (ws : List (BohrTwoLevelInstruction (BohrBitWord h))),
      (∀ L ∈ ws, L.1 ≠ L.2.1 ∧ L.2.2ᴴ * L.2.2 = 1) →
      ∃ word : List (BohrMixedGate (BohrWorkSpace h)),
        fixedCount word ≤ ws.length * (80 * h ^ 2) ∧
        bohrArbitrarySlots word ≤ ws.length * 4 ∧
        bohrMixedMatrix word * bohrCleanPrepMatrix h =
          bohrCleanPrepMatrix h * (bohrTwoLevelProgram ws 1).submatrix bohrBitEquiv bohrBitEquiv := by
    intro ws hws
    induction ws with
    | nil =>
      refine ⟨[], by simp [fixedCount], by simp [bohrArbitrarySlots], ?_⟩
      simp [bohrMixedMatrix, bohrTwoLevelProgram, Matrix.submatrix_one_equiv]
    | cons L rest ih =>
      have hL := hws L List.mem_cons_self
      obtain ⟨w1, h1f, h1a, h1m⟩ := htwo_word L.1 L.2.1 hL.1 L.2.2 hL.2
      obtain ⟨w2, h2f, h2a, h2m⟩ := ih (fun M hM => hws M (List.mem_cons_of_mem _ hM))
      have hfold (M : Matrix (BohrBitWord h) (BohrBitWord h) ℂ) :
          bohrTwoLevelProgram rest M = bohrTwoLevelProgram rest 1 * M := by
        have hgen : ∀ (X Y : Matrix (BohrBitWord h) (BohrBitWord h) ℂ),
            bohrTwoLevelProgram rest (X * Y) = bohrTwoLevelProgram rest X * Y := by
          clear h2f h2a h2m ih hws; induction rest with
          | nil => intro _ _; rfl
          | cons G gs ihg =>
            intro X Y
            change bohrTwoLevelProgram gs (bohrGrayTwoLevel G.1 G.2.1 G.2.2 * (X * Y)) =
              bohrTwoLevelProgram gs (bohrGrayTwoLevel G.1 G.2.1 G.2.2 * X) * Y
            rw [← Matrix.mul_assoc, ihg]
        simpa using hgen 1 M
      refine ⟨w1 ++ w2, ?_, ?_, ?_⟩
      · rw [hfc_app, List.length_cons, Nat.add_mul, one_mul]; omega
      · rw [harb_app, List.length_cons, Nat.add_mul, one_mul]; omega
      · rw [hmix_app, Matrix.mul_assoc, h1m, ← Matrix.mul_assoc, h2m, Matrix.mul_assoc,
          Matrix.submatrix_mul_equiv _ _ bohrBitEquiv bohrBitEquiv bohrBitEquiv]
        congr 2
        change bohrTwoLevelProgram rest 1 * bohrGrayTwoLevel L.1 L.2.1 L.2.2 =
          bohrTwoLevelProgram rest (bohrGrayTwoLevel L.1 L.2.1 L.2.2 * 1)
        rw [Matrix.mul_one]; exact (hfold _).symm
  obtain ⟨word, hf, ha, hm⟩ := hbuild twoWord htwo
  refine ⟨word, hf.trans (by rw [mul_comm (80 * h ^ 2)]; exact Nat.mul_le_mul_right _ hlen),
    ha.trans (by rw [mul_comm 4]; exact Nat.mul_le_mul_right _ hlen), ?_⟩
  rwa [hret] at hm

/-- Place a single-wire `{H, T}` word `w : List (NativeLetter Unit)` onto wire `q : W`. -/
private def placeUnitWord {W : Type} (q : W) (w : List (NativeLetter Unit)) :
    List (NativeLetter W) :=
  w.map fun g => match g with
    | .single sg _ => .single sg q
    | .cx p => absurd (Subsingleton.elim p.val.1 p.val.2) p.property

private theorem placeUnitWord_length {W : Type} (q : W) (w : List (NativeLetter Unit)) :
    (placeUnitWord q w).length = w.length := List.length_map _

private theorem placeUnitWord_matrix {W : Type} [Fintype W] [DecidableEq W] (q : W)
    (w : List (NativeLetter Unit)) :
    nativeListMatrix (placeUnitWord q w) = singleLift q (bohr_qubit_word w).val := by
  induction w with
  | nil =>
    have he : (bohr_qubit_word []).val = 1 := by
      change (nativeListMatrix []).submatrix unitBasisEquiv.symm unitBasisEquiv.symm = 1
      simp [nativeListMatrix, placedWordMatrix, Matrix.submatrix_one_equiv]
    rw [he, map_one]; rfl
  | cons g gs ih =>
    have hcons : g :: gs = [g] ++ gs := rfl
    have hpw : placeUnitWord q (g :: gs) = placeUnitWord q [g] ++ placeUnitWord q gs := rfl
    rw [hpw, native_list_append, ih, hcons, bohr_qubit_append_val, map_mul]
    congr 1
    cases g with
    | single sg u =>
      have hu : u = () := Subsingleton.elim u ()
      subst hu
      cases sg with
      | h =>
        rw [bohr_qubit_single_h]
        simp [placeUnitWord, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced,
          NativeSingle.toOne, PlacedGate.matrix, embedSingle]
      | s =>
        have hs : (bohr_qubit_word [.single .s ()]).val = OneGate.s.matrix := by
          change (nativeListMatrix [.single .s ()]).submatrix unitBasisEquiv.symm unitBasisEquiv.symm =
            OneGate.s.matrix
          ext i j
          simp only [Matrix.submatrix_apply, nativeListMatrix, List.map_cons,
            List.map_nil, placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
            PlacedGate.matrix, embedSingle, relocate, tensorOnSum, Matrix.kronecker_apply,
            Matrix.one_apply, wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
            Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_symm]
          have hsub : (fun w : {w : Unit // w ≠ ()} => (fun _ : Unit => i) w.val) =
              (fun w : {w : Unit // w ≠ ()} => (fun _ : Unit => j) w.val) := by
            funext w; exact (w.property (Subsingleton.elim w.val ())).elim
          rw [if_pos hsub, mul_one]
        rw [hs]
        simp [placeUnitWord, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced,
          NativeSingle.toOne, PlacedGate.matrix, embedSingle]
      | t =>
        rw [bohr_qubit_single_t]
        simp [placeUnitWord, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced,
          NativeSingle.toOne, PlacedGate.matrix, embedSingle]
    | cx p => exact absurd (Subsingleton.elim p.val.1 p.val.2) p.property

private theorem relocate_opNorm_le {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) (X : CMatrix A A) :
    ‖relocate e X‖ ≤ ‖X‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (relocate e X) v =
      T (Matrix.toEuclideanCLM (𝕜 := ℂ) X (T.symm v)) := by
    ext j
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (relocate e X) v) j =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) X (T.symm v)) (e.symm j)
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, relocate,
      Matrix.submatrix_apply, T, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    change (∑ k, X (e.symm j) (e.symm k) * v k) = ∑ i, X (e.symm j) i * v (e i)
    simpa only [e.symm_apply_apply] using (e.sum_comp (fun k => X (e.symm j) (e.symm k) * v k)).symm
  rw [hv, T.norm_map, ← T.symm.norm_map v]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm _

private theorem singleLift_opNorm_le {W : Type} [Fintype W] [DecidableEq W]
    (q : W) (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖singleLift q M‖ ≤ ‖M‖ := by
  unfold singleLift
  have hkron_norm : ‖tensorOnSum (relocate unitBasisEquiv.symm M)
      (1 : CMatrix (Basis {w : W // w ≠ q}) _)‖ ≤ ‖relocate unitBasisEquiv.symm M‖ := by
    unfold tensorOnSum
    refine (relocate_opNorm_le _ _).trans ?_
    have h1 := matrix_kronecker_opNorm_le (relocate unitBasisEquiv.symm M)
      (1 : CMatrix (Basis {w : W // w ≠ q}) _)
    have hone : ‖(1 : CMatrix (Basis {w : W // w ≠ q}) _)‖ ≤ 1 :=
      matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup _ ℂ)
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) hone)
  exact (relocate_opNorm_le _ _).trans (hkron_norm.trans (relocate_opNorm_le _ _))

private theorem singleLift_smul {W : Type} [Fintype W] [DecidableEq W]
    (q : W) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    singleLift q (c • M) = c • singleLift q M := by
  ext f g
  change relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (relocate unitBasisEquiv.symm (c • M)) 1) f g =
    c * relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (relocate unitBasisEquiv.symm M) 1) f g
  unfold tensorOnSum
  simp only [relocate, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

private theorem singleLift_sub {W : Type} [Fintype W] [DecidableEq W]
    (q : W) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    singleLift q (M - N) = singleLift q M - singleLift q N := by
  ext f g
  change relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (relocate unitBasisEquiv.symm (M - N)) 1) f g =
    relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (relocate unitBasisEquiv.symm M) 1) f g -
    relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (relocate unitBasisEquiv.symm N) 1) f g
  unfold tensorOnSum
  simp only [relocate, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]

set_option maxHeartbeats 600000 in
/-- **Pillar 2a (Exact `2h + 4`-Wire Multi-Qubit Synthesis with Verbatim Cap `G_h(δ)`):**
For EVERY `h ≥ 1`, EVERY `h`-qubit unitary `A` (`Aᴴ * A = 1`), and EVERY `0 < δ < 1`, there exists
a strict `{H, S, T, CX}` word `out : List (NativeLetter (ReceiverWorkSpace h))` on **exact
`2h + 4` wires** (`Fintype.card = 2h + 4`), with **zero existential Solovay–Kitaev constant `C`**,
length AND `T`-count at most `receiverGateCap h δ = 4^h (2^14 (h + 1)^2 + 6 L_1(δ / (12 · 4^h)))`,
and arbitrary-reference full trace-norm error at most `δ · ‖X‖_1` (hence half-diamond error at most
`(δ / 2) · ‖X‖_1 ≤ δ · ‖X‖_1`) both on the full `2h + 4`-wire workspace and after discarding the
`h + 4` work wires. -/
theorem explicit_multiqubit_2h_plus_4_synthesis {h : ℕ} (hh : 0 < h)
    (A : Matrix (BohrBitWord h) (BohrBitWord h) ℂ) (hA : Aᴴ * A = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ out : List (NativeLetter (ReceiverWorkSpace h)),
      out.length ≤ receiverGateCap h δ ∧
      bohrNativeTCount out ≤ receiverGateCap h δ ∧
      ∀ {R : Type} [Fintype R] [DecidableEq R]
        (X : Matrix (R × Basis (Fin h)) (R × Basis (Fin h)) ℂ),
        let P := (1 : Matrix R R ℂ) ⊗ₖ receiverCleanPrepMatrix h
        let MA := (1 : Matrix R R ℂ) ⊗ₖ (A.submatrix bohrBitEquiv bohrBitEquiv)
        let N := (1 : Matrix R R ℂ) ⊗ₖ nativeListMatrix out
        traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤ δ * traceNorm X ∧
        traceNorm (krausMap ((receiverWorkDiscardKraus h).withReference R).op
            (N * (P * X * Pᴴ) * Nᴴ) - MA * X * MAᴴ) ≤ δ * traceNorm X := by
  -- Step 1: Compile A to a sharpened mixed word on BohrWorkSpace h (≤ 4 * 4^h arb slots, ≤ 80 h^2 4^h fixed)
  obtain ⟨word, hfixed, harb, hinter⟩ := sharpened_workspace_mixed_word hh A hA
  let η : ℝ := δ / (12 * (4 ^ h : ℝ))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by positivity)]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    linarith
  -- Step 2: Compile every mixed gate directly to strict {H, S, T, CX} on BohrWorkSpace h using explicit L_1(η)
  have hcompile : ∀ (w : List (BohrMixedGate (BohrWorkSpace h))),
      ∃ (out : List (NativeLetter (BohrWorkSpace h))) (z : ℂ),
        ‖z‖ = 1 ∧
        ‖nativeListMatrix out - z • bohrMixedMatrix w‖ ≤ (bohrArbitrarySlots w : ℝ) * η ∧
        out.length ≤ 4 * (w.countP fun g => match g with | .inl _ => true | .inr _ => false) +
          bohrArbitrarySlots w * receiverL1 η := by
    intro w
    induction w with
    | nil =>
      refine ⟨[], 1, norm_one, ?_, by simp [bohrArbitrarySlots]⟩
      simp [nativeListMatrix, placedWordMatrix, bohrMixedMatrix, bohrArbitrarySlots]
    | cons g rest ih =>
      obtain ⟨tail, z, hz, herr, hlen⟩ := ih
      have hser (M₁ M₂ N₁ N₂ : CMatrix (Basis (BohrWorkSpace h)) (Basis (BohrWorkSpace h)))
          (z₁ z₂ : ℂ) (hz₂ : ‖z₂‖ = 1) (hM₁ : M₁ᴴ * M₁ = 1) (hN₂ : N₂ᴴ * N₂ = 1) :
          ‖M₁ * M₂ - (z₁ * z₂) • (N₁ * N₂)‖ ≤ ‖M₁ - z₁ • N₁‖ + ‖M₂ - z₂ • N₂‖ := by
        have hM1n : ‖M₁‖ ≤ 1 := matrix_unitary_norm_le_one ⟨M₁, Matrix.mem_unitaryGroup_iff'.mpr hM₁⟩
        have hN2n : ‖N₂‖ ≤ 1 := matrix_unitary_norm_le_one ⟨N₂, Matrix.mem_unitaryGroup_iff'.mpr hN₂⟩
        have hsp : M₁ * M₂ - (z₁ * z₂) • (N₁ * N₂) =
            M₁ * (M₂ - z₂ • N₂) + (M₁ - z₁ • N₁) * (z₂ • N₂) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
            smul_smul, mul_comm z₂ z₁]; abel
        rw [hsp]
        have h1 : ‖M₁ * (M₂ - z₂ • N₂)‖ ≤ ‖M₂ - z₂ • N₂‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hM1n)
        have h2 : ‖(M₁ - z₁ • N₁) * (z₂ • N₂)‖ ≤ ‖M₁ - z₁ • N₁‖ := by
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          rw [norm_smul, hz₂, one_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) hN2n
        exact (norm_add_le _ _).trans (by linarith)
      cases g with
      | inl pg =>
        let front := bohrPlacedToNative pg
        have hfront_mat : nativeListMatrix front = pg.matrix := by
          dsimp [front]
          cases pg with
          | cx p => simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced]
          | single og w =>
            cases og with
            | h => simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne]
            | s => simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne]
            | t => simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne]
            | sdg =>
              simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
                placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne, PlacedGate.matrix]
              change singleLift w OneGate.s.matrix * singleLift w OneGate.s.matrix *
                singleLift w OneGate.s.matrix = singleLift w OneGate.sdg.matrix
              rw [← map_mul, ← map_mul]
              congr 1; ext i j; fin_cases i <;> fin_cases j <;>
                norm_num [OneGate.matrix, SingleClifford.matrix, Matrix.mul_apply, Fin.sum_univ_succ]
            | z =>
              simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
                placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne, PlacedGate.matrix]
              change singleLift w OneGate.s.matrix * singleLift w OneGate.s.matrix = singleLift w OneGate.z.matrix
              rw [← map_mul]
              congr 1; ext i j; fin_cases i <;> fin_cases j <;>
                norm_num [OneGate.matrix, SingleClifford.matrix, zMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
            | x =>
              simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
                placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne, PlacedGate.matrix]
              change singleLift w OneGate.h.matrix * singleLift w OneGate.s.matrix *
                singleLift w OneGate.s.matrix * singleLift w OneGate.h.matrix = singleLift w OneGate.x.matrix
              rw [← map_mul, ← map_mul, ← map_mul]
              congr 1
              have hh2 : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
                simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
              have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [OneGate.matrix, SingleClifford.matrix, xMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;>
                (first
                | linear_combination (hadamardCoefficient ^ 2) * hi2
                | linear_combination -(hadamardCoefficient ^ 2) * hi2 + 2 * hh2)
            | tdg =>
              simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
                placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne, PlacedGate.matrix]
              change singleLift w OneGate.t.matrix * singleLift w OneGate.s.matrix *
                singleLift w OneGate.s.matrix * singleLift w OneGate.s.matrix = singleLift w OneGate.tdg.matrix
              rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul, ← map_mul]
              congr 1
              calc
                OneGate.t.matrix * (OneGate.s.matrix * (OneGate.s.matrix * OneGate.s.matrix))
                  = OneGate.t.matrix * ((OneGate.t.matrix ^ 2) *
                      ((OneGate.t.matrix ^ 2) * (OneGate.t.matrix ^ 2))) := by rw [native_t_square]
                _ = OneGate.t.matrix ^ 7 := by simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
                _ = OneGate.tdg.matrix := native_t_inverse
        have hfront_len : front.length ≤ 4 := by
          dsimp [front]; cases pg with
          | cx _ => simp [bohrPlacedToNative]
          | single og _ => cases og <;> simp [bohrPlacedToNative]
        refine ⟨front ++ tail, z, hz, ?_, ?_⟩
        · rw [native_list_append, hfront_mat]
          have hb := hser (nativeListMatrix tail) pg.matrix (bohrMixedMatrix rest) pg.matrix
            z 1 norm_one (native_list_isometry tail) pg.isometry
          simpa [bohrMixedMatrix, bohrArbitrarySlots] using hb.trans (by simpa using herr)
        · have hfixed_step :
              (List.countP (fun g : BohrMixedGate (BohrWorkSpace h) => match g with | .inl _ => true | .inr _ => false)
                (Sum.inl pg :: rest)) =
              (List.countP (fun g : BohrMixedGate (BohrWorkSpace h) => match g with | .inl _ => true | .inr _ => false)
                rest) + 1 := by
            rw [List.countP_cons]; simp
          have harb_step : bohrArbitrarySlots (Sum.inl pg :: rest) = bohrArbitrarySlots rest := by
            simp [bohrArbitrarySlots]
          rw [List.length_append, hfixed_step, harb_step]; omega
      | inr p =>
        obtain ⟨uWord, wphase, _, hwphase, hulen, huerr⟩ := explicit_one_qubit_ht_synthesis p.2 hη_pos hη_lt
        let front := placeUnitWord p.1 uWord
        have hfront_err : ‖nativeListMatrix front - wphase • singleLift p.1 p.2.val‖ ≤ η := by
          rw [placeUnitWord_matrix, ← singleLift_smul, ← singleLift_sub]
          exact (singleLift_opNorm_le p.1 _).trans huerr.le
        have hsingle_u : (singleLift p.1 p.2.val)ᴴ * singleLift p.1 p.2.val = 1 := by
          apply relocate_isometry; apply relocate_isometry
          exact local_product_isometry _ _ (relocate_isometry _ _ p.2.property.1) (by simp [IsEncoding])
        refine ⟨front ++ tail, z * wphase, by rw [norm_mul, hz, hwphase, one_mul], ?_, ?_⟩
        · rw [native_list_append]
          have hb := hser (nativeListMatrix tail) (nativeListMatrix front)
            (bohrMixedMatrix rest) (singleLift p.1 p.2.val) z wphase hwphase
            (native_list_isometry tail) hsingle_u
          have hA : bohrArbitrarySlots (.inr p :: rest) = bohrArbitrarySlots rest + 1 := by
            simp [bohrArbitrarySlots]
          rw [bohrMixedMatrix, hA, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          linarith
        · have hfixed_step :
              (List.countP (fun g : BohrMixedGate (BohrWorkSpace h) => match g with | .inl _ => true | .inr _ => false)
                (Sum.inr p :: rest)) =
              (List.countP (fun g : BohrMixedGate (BohrWorkSpace h) => match g with | .inl _ => true | .inr _ => false)
                rest) := by
            rw [List.countP_cons]; simp
          have harb_step : bohrArbitrarySlots (Sum.inr p :: rest) = bohrArbitrarySlots rest + 1 := by
            simp [bohrArbitrarySlots]
          rw [List.length_append, placeUnitWord_length, hfixed_step, harb_step]
          have hmul_add : (bohrArbitrarySlots rest + 1) * receiverL1 η =
              bohrArbitrarySlots rest * receiverL1 η + receiverL1 η := by ring
          rw [hmul_add]; omega
  obtain ⟨outBohr, z, hz, herr_op, hlen_bohr⟩ := hcompile word
  -- Step 3: Embed outBohr from BohrWorkSpace h into ReceiverWorkSpace h = Fin h ⊕ Fin (h + 4)
  let out : List (NativeLetter (ReceiverWorkSpace h)) := embedNativeWord h outBohr
  have hlen_cap : out.length ≤ receiverGateCap h δ := by
    rw [embedNativeWord_length]
    unfold receiverGateCap
    have h1 : 4 * (word.countP fun g => match g with | .inl _ => true | .inr _ => false) ≤
        4 ^ h * (2 ^ 14 * (h + 1) ^ 2) := by
      calc
        4 * (word.countP fun g => match g with | .inl _ => true | .inr _ => false)
          ≤ 4 * (80 * h ^ 2 * 4 ^ h) := Nat.mul_le_mul_left 4 hfixed
        _ = 4 ^ h * (320 * h ^ 2) := by ring
        _ ≤ 4 ^ h * (2 ^ 14 * (h + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
    have h2 : bohrArbitrarySlots word * receiverL1 η ≤ 4 ^ h * (6 * receiverL1 η) := by
      calc
        bohrArbitrarySlots word * receiverL1 η
          ≤ (4 * 4 ^ h) * receiverL1 η := Nat.mul_le_mul_right _ harb
        _ = 4 ^ h * (4 * receiverL1 η) := by ring
        _ ≤ 4 ^ h * (6 * receiverL1 η) := Nat.mul_le_mul_left _ (by omega)
    have hsum := hlen_bohr.trans (Nat.add_le_add h1 h2)
    simpa only [← Nat.mul_add] using hsum
  have hT_cap : bohrNativeTCount out ≤ receiverGateCap h δ :=
    (List.countP_le_length).trans hlen_cap
  refine ⟨out, hlen_cap, hT_cap, ?_⟩
  -- Step 4: Transfer arbitrary-reference trace-norm error from BohrWorkSpace h to ReceiverWorkSpace h
  -- Split ReceiverWorkSpace h ≃ BohrWorkSpace h ⊕ ExtraWork where ExtraWork = {j : Fin (h + 4) // h - 2 ≤ j.val}
  intro R _ _ X P MA N
  let Extra := {j : Fin (h + 4) // h - 2 ≤ j.val}
  let splitWire : ReceiverWorkSpace h ≃ BohrWorkSpace h ⊕ Extra :=
    { toFun := fun w => match w with
        | .inl i => .inl (.inl i)
        | .inr j => if hj : j.val < h - 2 then .inl (.inr ⟨j.val, hj⟩) else .inr ⟨j, by omega⟩
      invFun := fun s => match s with
        | .inl w => embedBohrWire h w
        | .inr e => .inr e.val
      left_inv := fun w => by
        cases w with
        | inl i => rfl
        | inr j => by_cases hj : j.val < h - 2 <;> simp [embedBohrWire, hj]
      right_inv := fun s => by
        cases s with
        | inl w => cases w with
          | inl i => rfl
          | inr j => simp [embedBohrWire, j.isLt]
        | inr e =>
          have hge : ¬(e.val.val < h - 2) := by have := e.property; omega
          simp [hge] }
  -- On Basis (ReceiverWorkSpace h) ≃ Basis (BohrWorkSpace h) × Basis Extra, nativeListMatrix out
  -- acts as nativeListMatrix outBohr ⊗ 1_Extra!
  let basisSplit : Basis (ReceiverWorkSpace h) ≃ Basis (BohrWorkSpace h) × Basis Extra :=
    (Equiv.arrowCongr splitWire (Equiv.refl Qubit)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hout_split : nativeListMatrix out =
      (nativeListMatrix outBohr ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit := by
    have hletter (g : NativeLetter (BohrWorkSpace h)) :
        (embedNativeLetter h g).matrix =
          (g.matrix ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit := by
      have hsingleLift_eq (W : Type) [Fintype W] [DecidableEq W] (q : W) (U : CMatrix Qubit Qubit)
          (f₁ f₂ : Basis W) :
          singleLift q U f₁ f₂ = if ∀ u, u ≠ q → f₁ u = f₂ u then U (f₁ q) (f₂ q) else 0 := by
        change relocate (wireBasisEquiv (singleSplit q))
          (tensorOnSum (relocate unitBasisEquiv.symm U) 1) f₁ f₂ = _
        unfold tensorOnSum
        simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
          wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
          Equiv.symm_symm]
        have hEq :
            ((fun u : {u : W // u ≠ q} => f₁ u.val) = (fun u : {u : W // u ≠ q} => f₂ u.val)) ↔
              (∀ u, u ≠ q → f₁ u = f₂ u) :=
          ⟨fun h u hu => congrFun h ⟨u, hu⟩, fun h => funext fun u => h u.val u.property⟩
        by_cases h : ∀ u, u ≠ q → f₁ u = f₂ u
        · rw [if_pos h, if_pos (hEq.mpr h), mul_one]
        · rw [if_neg h, if_neg (fun he => h (hEq.mp he)), mul_zero]
      cases g with
      | single sg w =>
        ext f₁ f₂
        change singleLift (embedBohrWire h w) sg.toOne.matrix f₁ f₂ = _
        rw [hsingleLift_eq, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply]
        change _ = (singleLift w sg.toOne.matrix (basisSplit f₁).1 (basisSplit f₂).1) * _
        rw [hsingleLift_eq]
        have hfst (f : Basis (ReceiverWorkSpace h)) (u : BohrWorkSpace h) :
            (basisSplit f).1 u = f (embedBohrWire h u) := by
          simp [basisSplit, splitWire]
        have hsnd_iff : (basisSplit f₁).2 = (basisSplit f₂).2 ↔
            ∀ e : Extra, f₁ (Sum.inr e.val) = f₂ (Sum.inr e.val) := by
          constructor
          · intro he e; exact congrFun he e
          · intro he; funext e; exact he e
        have hall_iff : (∀ u, u ≠ embedBohrWire h w → f₁ u = f₂ u) ↔
            (∀ u, u ≠ w → (basisSplit f₁).1 u = (basisSplit f₂).1 u) ∧
              (basisSplit f₁).2 = (basisSplit f₂).2 := by
          rw [hsnd_iff]; constructor
          · intro hall; refine ⟨fun u hu => ?_, fun e => ?_⟩
            · rw [hfst, hfst]; exact hall _ (fun he => hu (embedBohrWire_injective h he))
            · exact hall (Sum.inr e.val) (fun he => by
                cases w with
                | inl i => simp [embedBohrWire] at he
                | inr j =>
                  have := Sum.inr.inj he
                  have hlt := j.isLt; have hge := e.property
                  have hv : e.val.val = j.val := congrArg Fin.val this
                  omega)
          · rintro ⟨h1, h2⟩ u hu
            cases u with
            | inl i => simpa [hfst, embedBohrWire] using h1 (.inl i) (fun he => hu (by rw [← he]; rfl))
            | inr j =>
              by_cases hj : j.val < h - 2
              · have := h1 (.inr ⟨j.val, hj⟩) (fun he => hu (by rw [← he]; simp [embedBohrWire]))
                simpa [hfst, embedBohrWire] using this
              · exact h2 ⟨j, by omega⟩
        by_cases hcond : ∀ u, u ≠ embedBohrWire h w → f₁ u = f₂ u
        · obtain ⟨h1, h2⟩ := hall_iff.mp hcond
          rw [if_pos hcond, if_pos h1, if_pos h2, mul_one, hfst, hfst]
        · rw [if_neg hcond]
          by_cases h2 : (basisSplit f₁).2 = (basisSplit f₂).2
          · have h1 : ¬(∀ u, u ≠ w → (basisSplit f₁).1 u = (basisSplit f₂).1 u) := fun h1 =>
              hcond (hall_iff.mpr ⟨h1, h2⟩)
            rw [if_neg h1, zero_mul]
          · rw [if_neg h2, mul_zero]
      | cx p =>
        ext f₁ f₂
        have hcx_eval (W : Type) [Fintype W] [DecidableEq W] (c t : W) (hct : c ≠ t) (a b : Basis W) :
            (NativeLetter.cx ⟨(c, t), hct⟩).matrix a b =
              if ∀ u, u ≠ t → a u = b u then
                (if b c = 1 then xMatrix (a t) (b t) else if a t = b t then 1 else 0)
              else 0 := by
          change (CliffordGate.cx c t hct).matrix a b = _
          unfold CliffordGate.matrix tensorOnSum cxWireMatrix cxMatrix
          simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
            wireBasisEquiv, sumBasisEquiv, twoBasisEquiv, pairSplit,
            Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
            Bool.false_eq_true, ↓reduceIte, Equiv.symm_symm]
          by_cases hrest : ∀ u, u ≠ t → a u = b u
          · rw [if_pos hrest]
            have hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => a u.val) =
                (fun u : {u : W // u ≠ c ∧ u ≠ t} => b u.val) :=
              funext fun u => hrest u.val u.property.2
            rw [if_pos hpair, mul_one, hrest c hct]
            generalize hbc : b c = bbc; generalize hat : a t = bat; generalize hbt : b t = bbt
            fin_cases bbc <;> fin_cases bat <;> fin_cases bbt <;> simp [xMatrix]
          · rw [if_neg hrest]
            by_cases hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => a u.val) =
                (fun u : {u : W // u ≠ c ∧ u ≠ t} => b u.val)
            · have hac : a c ≠ b c := fun he => hrest fun u hu =>
                if huc : u = c then huc ▸ he else congrFun hpair ⟨u, huc, hu⟩
              rw [if_pos hpair, mul_one, if_neg (fun he => hac he.1)]
            · rw [if_neg hpair, mul_zero]
        dsimp only [embedNativeLetter]
        rw [hcx_eval, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply, hcx_eval]
        have hfst (f : Basis (ReceiverWorkSpace h)) (u : BohrWorkSpace h) :
            (basisSplit f).1 u = f (embedBohrWire h u) := by simp [basisSplit, splitWire]
        have hsnd_iff : (basisSplit f₁).2 = (basisSplit f₂).2 ↔
            ∀ e : Extra, f₁ (Sum.inr e.val) = f₂ (Sum.inr e.val) :=
          ⟨fun he e => congrFun he e, fun he => funext he⟩
        have hall_iff : (∀ u, u ≠ embedBohrWire h p.val.2 → f₁ u = f₂ u) ↔
            (∀ u, u ≠ p.val.2 → (basisSplit f₁).1 u = (basisSplit f₂).1 u) ∧
              (basisSplit f₁).2 = (basisSplit f₂).2 := by
          rw [hsnd_iff]; constructor
          · intro hall; refine ⟨fun u hu => ?_, fun e => ?_⟩
            · rw [hfst, hfst]; exact hall _ (fun he => hu (embedBohrWire_injective h he))
            · exact hall (Sum.inr e.val) (fun he => by
                cases hpw : p.val.2 with
                | inl i => rw [hpw] at he; simp [embedBohrWire] at he
                | inr j =>
                  rw [hpw] at he
                  have hlt := j.isLt; have hge := e.property
                  have hv : e.val.val = j.val := congrArg Fin.val (Sum.inr.inj he)
                  omega)
          · rintro ⟨h1, h2⟩ u hu
            cases u with
            | inl i => simpa [hfst, embedBohrWire] using h1 (.inl i) (fun he => hu (by rw [← he]; rfl))
            | inr j =>
              by_cases hj : j.val < h - 2
              · have := h1 (.inr ⟨j.val, hj⟩) (fun he => hu (by rw [← he]; simp [embedBohrWire]))
                simpa [hfst, embedBohrWire] using this
              · exact h2 ⟨j, by omega⟩
        by_cases hcond : ∀ u, u ≠ embedBohrWire h p.val.2 → f₁ u = f₂ u
        · obtain ⟨h1, h2⟩ := hall_iff.mp hcond
          rw [if_pos hcond, if_pos h1, if_pos h2, mul_one, hfst, hfst, hfst]
        · rw [if_neg hcond]
          by_cases h2 : (basisSplit f₁).2 = (basisSplit f₂).2
          · have h1 : ¬(∀ u, u ≠ p.val.2 → (basisSplit f₁).1 u = (basisSplit f₂).1 u) := fun h1 =>
              hcond (hall_iff.mpr ⟨h1, h2⟩)
            rw [if_neg h1, zero_mul]
          · rw [if_neg h2, mul_zero]
    have hgen : ∀ (ws : List (NativeLetter (BohrWorkSpace h))),
        nativeListMatrix (embedNativeWord h ws) =
          (nativeListMatrix ws ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit := by
      intro ws
      induction ws with
      | nil =>
        simp only [embedNativeWord, List.map_nil, nativeListMatrix, placedWordMatrix, Matrix.one_kronecker_one]
        exact (Matrix.submatrix_one_equiv basisSplit).symm
      | cons g gs ih =>
        have hconsL : embedNativeWord h (g :: gs) = [embedNativeLetter h g] ++ embedNativeWord h gs := rfl
        have hconsR : g :: gs = [g] ++ gs := rfl
        rw [hconsL, native_list_append, ih, hconsR, native_list_append]
        have h1 : nativeListMatrix [embedNativeLetter h g] = (embedNativeLetter h g).matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
        have h2 : nativeListMatrix [g] = g.matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
        rw [h1, h2, hletter g]
        calc
          (nativeListMatrix gs ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit *
              (g.matrix ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit
            = ((nativeListMatrix gs ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))) *
                (g.matrix ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra)))).submatrix basisSplit basisSplit :=
              Matrix.submatrix_mul_equiv _ _ _ basisSplit _
          _ = ((nativeListMatrix gs * g.matrix) ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    exact hgen outBohr
  -- Exact idealized embedded unitary M_full = (bohrMixedMatrix word ⊗ 1_Extra).submatrix basisSplit basisSplit
  let Mfull : CMatrix (Basis (ReceiverWorkSpace h)) (Basis (ReceiverWorkSpace h)) :=
    (bohrMixedMatrix word ⊗ₖ (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit
  have hMfull_inter : Mfull * receiverCleanPrepMatrix h =
      receiverCleanPrepMatrix h * A.submatrix bohrBitEquiv bohrBitEquiv := by
    ext y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (receiverCleanEmbed x)]
    · rw [receiverCleanPrepMatrix, if_pos rfl, mul_one]
      have hsplit_clean (x' : Basis (Fin h)) :
          basisSplit (receiverCleanEmbed x') = (bohrCleanEmbed x', fun _ => 0) := by
        apply Prod.ext
        · funext u; cases u with | inl i => rfl | inr j => simp [basisSplit, splitWire, receiverCleanEmbed, bohrCleanEmbed, embedBohrWire]
        · funext e; simp [basisSplit, splitWire, receiverCleanEmbed]
      rw [Matrix.mul_apply]
      dsimp [Mfull]
      rw [hsplit_clean x, Matrix.one_apply]
      by_cases hex : (basisSplit y).2 = fun _ => 0
      · rw [if_pos hex, mul_one]
        have hcomp := congrArg (fun M => M (basisSplit y).1 x) hinter
        dsimp only at hcomp
        rw [Matrix.mul_apply, Finset.sum_eq_single (bohrCleanEmbed x), bohrCleanPrepMatrix,
          if_pos rfl, mul_one, Matrix.mul_apply] at hcomp
        · rw [hcomp]
          refine Finset.sum_congr rfl fun x' _ => ?_
          have hiff : y = receiverCleanEmbed x' ↔ (basisSplit y).1 = bohrCleanEmbed x' := by
            rw [← basisSplit.apply_eq_iff_eq, hsplit_clean x', Prod.ext_iff, and_iff_left hex]
          by_cases h : y = receiverCleanEmbed x'
          · rw [bohrCleanPrepMatrix, receiverCleanPrepMatrix, if_pos (hiff.mp h), if_pos h]; rfl
          · rw [bohrCleanPrepMatrix, receiverCleanPrepMatrix, if_neg (hiff.not.mp h), if_neg h]; rfl
        · intro z' _ hz'; simp [bohrCleanPrepMatrix, hz']
        · simp
      · rw [if_neg hex, mul_zero]
        symm; refine Finset.sum_eq_zero fun x' _ => ?_
        have hne : y ≠ receiverCleanEmbed x' := fun h => hex (by rw [h, hsplit_clean])
        simp [receiverCleanPrepMatrix, hne]
    · intro z' _ hz'; simp [receiverCleanPrepMatrix, hz']
    · simp
  -- Operator norm error ‖nativeListMatrix out - z • Mfull‖ ≤ δ / 3
  have hout_err : ‖nativeListMatrix out - z • Mfull‖ ≤ δ / 3 := by
    have hsub : nativeListMatrix out - z • Mfull =
        ((nativeListMatrix outBohr - z • bohrMixedMatrix word) ⊗ₖ
          (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit := by
      rw [hout_split]; dsimp [Mfull]
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    have hrel : ‖((nativeListMatrix outBohr - z • bohrMixedMatrix word) ⊗ₖ
        (1 : CMatrix (Basis Extra) (Basis Extra))).submatrix basisSplit basisSplit‖ ≤
        ‖(nativeListMatrix outBohr - z • bohrMixedMatrix word) ⊗ₖ
          (1 : CMatrix (Basis Extra) (Basis Extra))‖ :=
      relocate_opNorm_le basisSplit.symm _
    have hkr := matrix_kronecker_opNorm_le (nativeListMatrix outBohr - z • bohrMixedMatrix word)
      (1 : CMatrix (Basis Extra) (Basis Extra))
    have h1 : ‖(1 : CMatrix (Basis Extra) (Basis Extra))‖ ≤ 1 :=
      matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup _ ℂ)
    have hnum : (bohrArbitrarySlots word : ℝ) * η ≤ δ / 3 := by
      dsimp [η]
      have harbR : (bohrArbitrarySlots word : ℝ) ≤ 4 * (4 ^ h : ℝ) := by exact_mod_cast harb
      have hpos4 : (0 : ℝ) < 12 * (4 ^ h : ℝ) := by positivity
      calc
        (bohrArbitrarySlots word : ℝ) * (δ / (12 * (4 ^ h : ℝ)))
          ≤ (4 * (4 ^ h : ℝ)) * (δ / (12 * (4 ^ h : ℝ))) :=
            mul_le_mul_of_nonneg_right harbR (div_nonneg hδ.le hpos4.le)
        _ = δ / 3 := by field_simp [hpos4.ne']; ring
    exact hrel.trans ((hkr.trans (mul_le_of_le_one_right (norm_nonneg _) h1)).trans (herr_op.trans hnum))
  -- Trace-norm comparison on full workspace and after discarding work wires
  let Mref := (1 : Matrix R R ℂ) ⊗ₖ Mfull
  have hMref_u : Mrefᴴ * Mref = 1 := by
    have hMfull_u : Mfullᴴ * Mfull = 1 := by
      have hbu : (bohrMixedMatrix word)ᴴ * bohrMixedMatrix word = 1 := by
        have hgen : ∀ (w : List (BohrMixedGate (BohrWorkSpace h))),
            (bohrMixedMatrix w)ᴴ * bohrMixedMatrix w = 1 := by
          intro w; induction w with
          | nil => simp [bohrMixedMatrix]
          | cons g gs ih =>
            cases g with
            | inl pg =>
              simp only [bohrMixedMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (bohrMixedMatrix gs)ᴴ, ih, Matrix.one_mul, pg.isometry]
            | inr p =>
              have hsu : (singleLift p.1 p.2.val)ᴴ * singleLift p.1 p.2.val = 1 := by
                apply relocate_isometry; apply relocate_isometry
                exact local_product_isometry _ _ (relocate_isometry _ _ p.2.property.1) (by simp [IsEncoding])
              simp only [bohrMixedMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (bohrMixedMatrix gs)ᴴ, ih, Matrix.one_mul, hsu]
        exact hgen word
      dsimp [Mfull]
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ basisSplit,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hbu, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    dsimp [Mref]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hMfull_u, Matrix.one_kronecker_one]
  have hN_u : Nᴴ * N = 1 := by
    dsimp [N]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, native_list_isometry out, Matrix.one_kronecker_one]
  have hP_iso : Pᴴ * P = 1 := by
    dsimp [P]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, receiverCleanPrep_isometry h, Matrix.one_kronecker_one]
  have hMP : Mref * P = P * MA := by
    dsimp [Mref, P, MA]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hMfull_inter]
  have hexact : Mref * (P * X * Pᴴ) * Mrefᴴ = P * (MA * X * MAᴴ) * Pᴴ := by
    calc
      Mref * (P * X * Pᴴ) * Mrefᴴ = (Mref * P) * X * (Mref * P)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (P * MA) * X * (P * MA)ᴴ := by rw [hMP]
      _ = P * (MA * X * MAᴴ) * Pᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hXpad_norm : traceNorm (P * X * Pᴴ) ≤ traceNorm X := by
    let prepKraus : KrausFamily (R × Basis (Fin h)) (R × Basis (ReceiverWorkSpace h)) Unit :=
      ⟨fun _ => P, by simpa using hP_iso⟩
    have hGram : (∑ k : Unit, (prepKraus.op k)ᴴ * prepKraus.op k) ≤
        (1 : ℝ) • (1 : Matrix (R × Basis (Fin h)) (R × Basis (Fin h)) ℂ) := by
      rw [prepKraus.complete, one_smul]
    simpa [prepKraus, krausMap] using
      bohr_rectangular_kraus_trace_norm_bound prepKraus.op (by norm_num : (0 : ℝ) ≤ 1) hGram X
  have hNM_err : ‖N - z • Mref‖ ≤ δ / 3 := by
    have hsp : N - z • Mref = (1 : Matrix R R ℂ) ⊗ₖ (nativeListMatrix out - z • Mfull) := by
      dsimp [N, Mref]
      ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
      simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsp]
    have hkr := matrix_kronecker_opNorm_le (1 : Matrix R R ℂ) (nativeListMatrix out - z • Mfull)
    have h1 : ‖(1 : Matrix R R ℂ)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup R ℂ)
    exact hkr.trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hout_err)
  have hfull_err : traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤ δ * traceNorm X := by
    rw [← hexact]
    let Y := P * X * Pᴴ
    have hzz : star z * z = 1 := by
      change (starRingEnd ℂ) z * z = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]; norm_num
    have hphase_eq : (z • Mref) * Y * (z • Mref)ᴴ = Mref * Y * Mrefᴴ := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        hzz, one_smul]
    have hdiff : N * Y * Nᴴ - Mref * Y * Mrefᴴ =
        (N - z • Mref) * Y * Nᴴ + (z • Mref) * Y * (N - z • Mref)ᴴ := by
      rw [← hphase_eq, Matrix.sub_mul, Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
      abel
    have hN_n : ‖N‖ ≤ 1 := matrix_unitary_norm_le_one ⟨N, Matrix.mem_unitaryGroup_iff'.mpr hN_u⟩
    have hzM_n : ‖z • Mref‖ ≤ 1 := by
      rw [norm_smul, hz, one_mul]
      exact matrix_unitary_norm_le_one ⟨Mref, Matrix.mem_unitaryGroup_iff'.mpr hMref_u⟩
    have h1 : traceNorm ((N - z • Mref) * Y * Nᴴ) ≤ (δ / 3) * traceNorm Y := by
      calc
        traceNorm ((N - z • Mref) * Y * Nᴴ)
          ≤ ‖N - z • Mref‖ * traceNorm (Y * Nᴴ) := by
              rw [Matrix.mul_assoc]; exact traceNorm_mul_left _ _
        _ ≤ ‖N - z • Mref‖ * (traceNorm Y * ‖Nᴴ‖) :=
            mul_le_mul_of_nonneg_left (traceNorm_mul_right _ _) (norm_nonneg _)
        _ ≤ (δ / 3) * traceNorm Y := by
            rw [Matrix.l2_opNorm_conjTranspose]
            have hYnn := traceNorm_nonneg_all Y
            have h2 : traceNorm Y * ‖N‖ ≤ traceNorm Y := mul_le_of_le_one_right hYnn hN_n
            nlinarith [norm_nonneg (N - z • Mref)]
    have h2 : traceNorm ((z • Mref) * Y * (N - z • Mref)ᴴ) ≤ (δ / 3) * traceNorm Y := by
      calc
        traceNorm ((z • Mref) * Y * (N - z • Mref)ᴴ)
          ≤ ‖z • Mref‖ * traceNorm (Y * (N - z • Mref)ᴴ) := by
              rw [Matrix.mul_assoc]; exact traceNorm_mul_left _ _
        _ ≤ ‖z • Mref‖ * (traceNorm Y * ‖(N - z • Mref)ᴴ‖) :=
            mul_le_mul_of_nonneg_left (traceNorm_mul_right _ _) (norm_nonneg _)
        _ ≤ (δ / 3) * traceNorm Y := by
            rw [Matrix.l2_opNorm_conjTranspose]
            have hYnn := traceNorm_nonneg_all Y
            have hstep : traceNorm Y * ‖N - z • Mref‖ ≤ traceNorm Y * (δ / 3) :=
              mul_le_mul_of_nonneg_left hNM_err hYnn
            exact (mul_le_of_le_one_left (mul_nonneg hYnn (norm_nonneg _)) hzM_n).trans (by linarith)
    have htri : traceNorm (N * Y * Nᴴ - Mref * Y * Mrefᴴ) ≤ (2 * (δ / 3)) * traceNorm Y := by
      rw [hdiff]
      exact (traceNorm_add_le _ _).trans (by linarith)
    have hXnn := traceNorm_nonneg_all X
    have hYnn := traceNorm_nonneg_all Y
    nlinarith
  refine ⟨hfull_err, ?_⟩
  -- Discarding the h + 4 work wires preserves the exact MA*X*MAᴴ and contracts trace norm
  have hdisc_exact : krausMap ((receiverWorkDiscardKraus h).withReference R).op
      (P * (MA * X * MAᴴ) * Pᴴ) = MA * X * MAᴴ := by
    let Z := MA * X * MAᴴ
    ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    unfold krausMap
    rw [Matrix.sum_apply, Finset.sum_eq_single (fun _ : Fin (h + 4) => (0 : Qubit))]
    · have hKP : ((receiverWorkDiscardKraus h).withReference R).op (fun _ => 0) * P = 1 := by
        ext ⟨ra, xa⟩ ⟨rb, xb⟩
        rw [Matrix.mul_apply, Finset.sum_eq_single (rb, receiverCleanEmbed xb)]
        · have hinj : receiverCleanEmbed xb = receiverCleanEmbed xa ↔ xb = xa :=
            ⟨fun he => funext fun i => congrFun he (Sum.inl i), fun he => by rw [he]⟩
          simp only [KrausFamily.withReference, receiverWorkDiscardKraus, P,
            receiverCleanPrepMatrix, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
          by_cases h1 : ra = rb <;> by_cases h2 : xa = xb
          · subst h1; subst h2; simp [receiverCleanEmbed]
          · have hne : receiverCleanEmbed xb ≠ receiverCleanEmbed xa := hinj.not.mpr (Ne.symm h2)
            simp [h1, h2]
            exact hne
          · simp [h1, h2]
          · simp [h1, h2]
        · intro z' _ hz'
          by_cases h1 : z'.1 = rb
          · have h2 : z'.2 ≠ receiverCleanEmbed xb := fun h2 => hz' (Prod.ext h1 h2)
            simp [P, receiverCleanPrepMatrix, h2]
          · simp [P, h1]
        · simp
      have hassoc :
          ((receiverWorkDiscardKraus h).withReference R).op (fun _ => 0) * (P * Z * Pᴴ) *
            (((receiverWorkDiscardKraus h).withReference R).op (fun _ => 0))ᴴ =
          (((receiverWorkDiscardKraus h).withReference R).op (fun _ => 0) * P) * Z *
            ((((receiverWorkDiscardKraus h).withReference R).op (fun _ => 0) * P)ᴴ) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hassoc, hKP, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    · intro w _ hw
      have hKP0 : ((receiverWorkDiscardKraus h).withReference R).op w * P = 0 := by
        ext ⟨ra, xa⟩ ⟨rb, xb⟩
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun z' _ => ?_
        by_cases hz' : z'.2 = receiverCleanEmbed xb
        · have hne : z'.2 ≠ Sum.elim xa w := fun he => hw (funext fun j => by
            have h1 := congrFun hz' (Sum.inr j); have h2 := congrFun he (Sum.inr j)
            simpa [receiverCleanEmbed] using h2.symm.trans h1)
          simp [KrausFamily.withReference, receiverWorkDiscardKraus, hne]
        · simp [P, receiverCleanPrepMatrix, hz']
      have hassoc :
          ((receiverWorkDiscardKraus h).withReference R).op w * (P * Z * Pᴴ) *
            (((receiverWorkDiscardKraus h).withReference R).op w)ᴴ =
          (((receiverWorkDiscardKraus h).withReference R).op w * P) * Z *
            ((((receiverWorkDiscardKraus h).withReference R).op w * P)ᴴ) := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [hassoc, hKP0, Matrix.zero_mul, Matrix.zero_mul]; rfl
    · simp
  rw [← hdisc_exact]
  have hlin : krausMap ((receiverWorkDiscardKraus h).withReference R).op (N * (P * X * Pᴴ) * Nᴴ) -
      krausMap ((receiverWorkDiscardKraus h).withReference R).op (P * (MA * X * MAᴴ) * Pᴴ) =
      krausMap ((receiverWorkDiscardKraus h).withReference R).op
        (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) := by
    unfold krausMap; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hlin]
  have hGram : (∑ k, (((receiverWorkDiscardKraus h).withReference R).op k)ᴴ *
      ((receiverWorkDiscardKraus h).withReference R).op k) ≤
      (1 : ℝ) • (1 : Matrix (R × Basis (ReceiverWorkSpace h)) (R × Basis (ReceiverWorkSpace h)) ℂ) := by
    rw [((receiverWorkDiscardKraus h).withReference R).complete, one_smul]
  have hcontr := bohr_rectangular_kraus_trace_norm_bound
    ((receiverWorkDiscardKraus h).withReference R).op (by norm_num : (0 : ℝ) ≤ 1) hGram
    (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ)
  have hcontr' : traceNorm (krausMap ((receiverWorkDiscardKraus h).withReference R).op
      (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ)) ≤
      traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) := by
    simpa only [one_mul] using hcontr
  exact hcontr'.trans hfull_err

/-- Trace-preserving Kraus channel on the 126 Hole wires implementing a strict `{H, S, T, CX}`
word on `ReceiverWorkSpace 126` (`126` Hole wires + `130` clean-zero work wires = `256` wires)
and discarding the `130` work wires. -/
def receiver256Kraus (out : List (NativeLetter (ReceiverWorkSpace 126))) :
    KrausFamily Inside Inside (Basis (Fin 130)) where
  op w := ((receiverWorkDiscardKraus 126).op w * nativeListMatrix out *
    receiverCleanPrepMatrix 126).submatrix insideBasisEquiv insideBasisEquiv
  complete := by
    let P := receiverCleanPrepMatrix 126
    let U := nativeListMatrix out
    have hP : Pᴴ * P = 1 := receiverCleanPrep_isometry 126
    have hU : Uᴴ * U = 1 := native_list_isometry out
    have hD := (receiverWorkDiscardKraus 126).complete
    have hsum : (∑ w : Basis (Fin 130),
        ((receiverWorkDiscardKraus 126).op w * U * P)ᴴ *
          ((receiverWorkDiscardKraus 126).op w * U * P)) = 1 := by
      have hterm (w : Basis (Fin 130)) :
          ((receiverWorkDiscardKraus 126).op w * U * P)ᴴ *
            ((receiverWorkDiscardKraus 126).op w * U * P) =
          Pᴴ * (Uᴴ * (((receiverWorkDiscardKraus 126).op w)ᴴ *
            (receiverWorkDiscardKraus 126).op w) * U) * P := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hD, Matrix.mul_one, hU, Matrix.mul_one, hP]
    have hmat : (∑ w : Basis (Fin 130),
        (((receiverWorkDiscardKraus 126).op w * U * P).submatrix insideBasisEquiv insideBasisEquiv)ᴴ *
          ((receiverWorkDiscardKraus 126).op w * U * P).submatrix insideBasisEquiv insideBasisEquiv) =
        (1 : CMatrix (Basis (Fin 126)) (Basis (Fin 126))).submatrix insideBasisEquiv insideBasisEquiv := by
      ext a b
      rw [Matrix.sum_apply, Matrix.submatrix_apply, ← hsum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ insideBasisEquiv,
        Matrix.submatrix_apply]
    exact hmat.trans (Matrix.submatrix_one_equiv insideBasisEquiv)

local instance : DecidableEq (FirstCell × Inside) :=
  @instDecidableEqProd FirstCell Inside Fintype.decidablePiFintype Fintype.decidablePiFintype

/-- Output state after the actual 127-qubit `sourceIsometry x` followed by a strict `{H, S, T, CX}`
256-wire (`2 * 126 + 4`) receiver word `out` on `Inside`. -/
def receiver256Output {L : ℕ} (x : History emissionOrder L)
    (out : List (NativeLetter (ReceiverWorkSpace 126)))
    {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)) :
    CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
  let S := sourceIsometry x ⊗ₖ (1 : CMatrix R R)
  let K : Basis (Fin 130) → CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
    fun w => ((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R)
  krausMap K (S * X * Sᴴ)

private theorem traceNorm_submatrix_equiv_eq {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (X : CMatrix J J) :
    traceNorm (X.submatrix e e) = traceNorm X := by
  have hle : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (f : A ≃ B) (M : CMatrix B B), traceNorm (M.submatrix f f) ≤ traceNorm M := by
    intro A B _ _ _ _ f M
    obtain ⟨T, hT, ht⟩ := traceNorm_attained (M.submatrix f f)
    let Q : CMatrix B A := fun b a => if f a = b then 1 else 0
    have hQ_iso : Qᴴ * Q = 1 := by
      ext a₁ a₂; rw [Matrix.mul_apply, Finset.sum_eq_single (f a₂)]
      · by_cases ha : a₁ = a₂
        · subst ha; simp [Q, Matrix.conjTranspose_apply]
        · simp [Q, Matrix.conjTranspose_apply, ha, f.injective.ne ha]
      · intro b _ hb; simp [Q, Ne.symm hb]
      · simp
    have hQ_norm : ‖Q‖ ≤ 1 := by
      have h1 : ‖(1 : CMatrix A A)‖ ≤ 1 := matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup A ℂ)
      rw [← hQ_iso, Matrix.l2_opNorm_conjTranspose_mul_self] at h1
      nlinarith [norm_nonneg Q]
    let T' : CMatrix B B := T.submatrix f.symm f.symm
    have hT'_eq : T' = Q * T * Qᴴ := by
      ext b₁ b₂; rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm b₂)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (f.symm b₁)]
        · simp [T', Q, Matrix.conjTranspose_apply]
        · intro a _ ha; simp [Q, show f a ≠ b₁ from fun h => ha (by rw [← h, Equiv.symm_apply_apply])]
        · simp
      · intro a _ ha; simp [Q, Matrix.conjTranspose_apply, show f a ≠ b₂ from fun h => ha (by rw [← h, Equiv.symm_apply_apply])]
      · simp
    have hT'_norm : ‖T'‖ ≤ 1 := by
      rw [hT'_eq]; have hQh : ‖Qᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
      exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hQh).trans
        ((Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ hQ_norm (norm_nonneg _) hT)))
    have htr : Matrix.trace (T' * M) = Matrix.trace (T * M.submatrix f f) := by
      have hsub : (T' * M).submatrix f f = T * M.submatrix f f := by
        rw [← Matrix.submatrix_mul_equiv T' M f f f]; congr 1; ext i j; simp [T']
      rw [← hsub]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv f _ _ (fun _ => rfl)).symm
    rw [← ht, ← htr]
    exact (trace_pair_le_traceNorm T' M).trans (mul_le_of_le_one_left (traceNorm_nonneg_all M) hT'_norm)
  apply le_antisymm (hle e X)
  have hinv : (X.submatrix e e).submatrix e.symm e.symm = X := by ext i j; simp
  simpa only [hinv] using hle e.symm (X.submatrix e e)

/-- Strict `{H, S, T, CX}` alphabet size on `m` wires: `m` each of `H, S, T` plus `m(m-1)` `CX` = `m^2 + 2m`. -/
def strictAlphabetSize (m : ℕ) : ℕ := m ^ 2 + 2 * m

/-- Finite admitted word-pool cardinality upper bound `(G + 1) · A_m^G`. -/
def admittedPoolCardBound (m G : ℕ) : ℕ :=
  (G + 1) * strictAlphabetSize m ^ G

/-- Exact finite admitted pool of strict `{H, S, T, CX}` words of length `≤ G` on wire type `W`. -/
abbrev AdmittedNativePool (W : Type) (G : ℕ) : Type :=
  Σ len : Fin (G + 1), NativeWord W len.val

/-- Embed any strict `{H, S, T, CX}` word `out` of length `≤ G` into `AdmittedNativePool W G`. -/
def toAdmittedPool {W : Type} {G : ℕ} (out : List (NativeLetter W)) (hout : out.length ≤ G) :
    AdmittedNativePool W G :=
  ⟨⟨out.length, Nat.lt_succ_of_le hout⟩, fun i => out.get i⟩

private theorem toAdmittedPool_matrix {W : Type} [Fintype W] [DecidableEq W] {G : ℕ}
    (out : List (NativeLetter W)) (hout : out.length ≤ G) :
    nativeWordMatrix (toAdmittedPool out hout).2 = nativeListMatrix out := by
  unfold nativeWordMatrix toAdmittedPool
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

/-- **Exact Admitted Word-Pool Cardinality Bound (`NativeWordSource` lift):**
Sums `NativeWordSource.native_word_card` over all lengths `0, ..., G` on any nonempty finite wire
set `W`, proving `Fintype.card (NativeLetter W) = m^2 + 2m`, the exact finite-pool cardinality sum,
and the upper bound `Fintype.card (AdmittedNativePool W G) ≤ (G + 1) (m^2 + 2m)^G`. -/
theorem admitted_native_pool_card_le {W : Type} [Fintype W] [DecidableEq W]
    (G : ℕ) (hW : 1 ≤ Fintype.card W) :
    Fintype.card (NativeLetter W) = strictAlphabetSize (Fintype.card W) ∧
    Fintype.card (AdmittedNativePool W G) =
      ∑ len : Fin (G + 1), strictAlphabetSize (Fintype.card W) ^ len.val ∧
    Fintype.card (AdmittedNativePool W G) ≤ admittedPoolCardBound (Fintype.card W) G := by
  have halpha : Fintype.card (NativeLetter W) = strictAlphabetSize (Fintype.card W) := by
    rw [native_alphabet_card]; unfold strictAlphabetSize; ring
  have hsum : Fintype.card (AdmittedNativePool W G) =
      ∑ len : Fin (G + 1), strictAlphabetSize (Fintype.card W) ^ len.val := by
    simp only [AdmittedNativePool, Fintype.card_sigma, native_word_card]
    refine Finset.sum_congr rfl fun len _ => ?_
    rw [← native_alphabet_card, halpha]
  have hA1 : 1 ≤ strictAlphabetSize (Fintype.card W) := by
    unfold strictAlphabetSize; nlinarith
  have hle : Fintype.card (AdmittedNativePool W G) ≤ admittedPoolCardBound (Fintype.card W) G := by
    rw [hsum]; unfold admittedPoolCardBound
    calc
      (∑ len : Fin (G + 1), strictAlphabetSize (Fintype.card W) ^ len.val)
        ≤ ∑ _len : Fin (G + 1), strictAlphabetSize (Fintype.card W) ^ G :=
            Finset.sum_le_sum fun len _ => Nat.pow_le_pow_right hA1 (Nat.le_of_lt_succ len.isLt)
      _ = (G + 1) * strictAlphabetSize (Fintype.card W) ^ G := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact ⟨halpha, hsum, hle⟩

/-- **Pillar 2b (127-Qubit Calibrated Receiver with Explicit Verbatim Cap `G_126(1/1024)` on `256` Wires):**
Compiles the actual 127-qubit `calibratedReceiver x` on `256 = 2 * 126 + 4` wires (`126` Hole +
`130` clean-zero work wires) into a strict `{H, S, T, CX}` word inside the finite admitted pool
`AdmittedNativePool (ReceiverWorkSpace 126) (receiverGateCap 126 (1 / 1024))` (whose cardinality is
explicitly bounded by `admittedPoolCardBound 256 (receiverGateCap 126 (1 / 1024))`), achieving:
- length and `T`-count at most the explicit zero-existential integer `receiverGateCap 126 (1 / 1024)`,
- arbitrary-reference full trace-norm synthesis error `≤ (1 / 1024) * traceNorm X`,
- half trace distance `≤ (1 / 4 + 1 / 1024) * traceNorm X` to `idealReceiverOutput X` on passing draws,
- compiled-receiver Bell YES lower bound `≥ 767 / 1024` in the ideal operation model (whereas the
  ideal diary comparison `idealReceiverOutput` scores identically `1`), and
- completed Bell YES floor `≥ 383 / 512 > 7 / 10` under any separate `≤ 1 / 1024` physical Bell-YES error. -/
theorem calibrated_receiver_explicit_cap_127 :
    Fintype.card (ReceiverWorkSpace 126) = 256 ∧
    Fintype.card (AdmittedNativePool (ReceiverWorkSpace 126) (receiverGateCap 126 (1 / 1024))) ≤
      admittedPoolCardBound 256 (receiverGateCap 126 (1 / 1024)) ∧
    ∀ {L : ℕ} (x : History emissionOrder L),
      ∃ out : List (NativeLetter (ReceiverWorkSpace 126)),
        out.length ≤ receiverGateCap 126 (1 / 1024) ∧
        bohrNativeTCount out ≤ receiverGateCap 126 (1 / 1024) ∧
        (∃ p : AdmittedNativePool (ReceiverWorkSpace 126) (receiverGateCap 126 (1 / 1024)),
          nativeWordMatrix p.2 = nativeListMatrix out) ∧
        (∀ {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)),
          traceNorm (receiver256Output x out X - alignedReceiverOutput x X) ≤
            (1 / 1024 : ℝ) * traceNorm X ∧
          (entranceDefect x ≤ 1 / 64 →
            traceNorm (receiver256Output x out X - idealReceiverOutput X) / 2 ≤
              ((1 / 4 : ℝ) + 1 / 1024) * traceNorm X)) ∧
        (entranceDefect x ≤ 1 / 64 →
          ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Diary × R)),
            (767 / 1024 : ℝ) ≤
              (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                receiver256Output x out ρ.matrix)).re ∧
            ∀ (σ : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R)),
              |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re -
                (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                  receiver256Output x out ρ.matrix)).re| ≤ (1 / 1024 : ℝ) →
              (383 / 512 : ℝ) ≤ (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re ∧
                (7 / 10 : ℝ) < (383 / 512 : ℝ)) := by
  have hpool256 :
      Fintype.card (AdmittedNativePool (ReceiverWorkSpace 126) (receiverGateCap 126 (1 / 1024))) ≤
        admittedPoolCardBound 256 (receiverGateCap 126 (1 / 1024)) := by
    have hcard := receiverWorkSpace_card 126
    have h := (admitted_native_pool_card_le (W := ReceiverWorkSpace 126)
      (receiverGateCap 126 (1 / 1024)) (by omega)).2.2
    rwa [hcard] at h
  refine ⟨receiverWorkSpace_card 126, hpool256, ?_⟩
  intro L x
  let A : Matrix (BohrBitWord 126) (BohrBitWord 126) ℂ :=
    (calibratedReceiver x).val.submatrix insideBitEquiv.symm insideBitEquiv.symm
  have hA : Aᴴ * A = 1 := by
    dsimp [A]
    have hU : (calibratedReceiver x).valᴴ * (calibratedReceiver x).val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (calibratedReceiver x).property
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ insideBitEquiv.symm,
      hU, Matrix.submatrix_one_equiv]
  obtain ⟨out, hlen, hT, herr⟩ :=
    explicit_multiqubit_2h_plus_4_synthesis (by decide : 0 < 126) A hA
      (δ := (1 / 1024 : ℝ)) (by norm_num) (by norm_num)
  have hsynth_all : ∀ {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)),
      traceNorm (receiver256Output x out X - alignedReceiverOutput x X) ≤
        (1 / 1024 : ℝ) * traceNorm X ∧
      (entranceDefect x ≤ 1 / 64 →
        traceNorm (receiver256Output x out X - idealReceiverOutput X) / 2 ≤
          ((1 / 4 : ℝ) + 1 / 1024) * traceNorm X) := by
    intro R _ _ X
    let eRef : (FirstCell × Inside) × R ≃ (FirstCell × R) × Basis (Fin 126) :=
      { toFun := fun p => ((p.1.1, p.2), insideBasisEquiv p.1.2)
        invFun := fun p => ((p.1.1, insideBasisEquiv.symm p.2), p.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
    let S : CMatrix ((FirstCell × Inside) × R) (Diary × R) := sourceIsometry x ⊗ₖ (1 : CMatrix R R)
    have hS_iso : Sᴴ * S = 1 := by
      dsimp [S]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        source_isometry x, Matrix.one_mul, Matrix.one_kronecker_one]
    let Y : Matrix ((FirstCell × R) × Basis (Fin 126)) ((FirstCell × R) × Basis (Fin 126)) ℂ :=
      (S * X * Sᴴ).submatrix eRef.symm eRef.symm
    have hY_norm : traceNorm Y ≤ traceNorm X := by
      dsimp [Y]; rw [traceNorm_submatrix_equiv_eq eRef.symm]
      let fam : KrausFamily (Diary × R) ((FirstCell × Inside) × R) Unit := ⟨fun _ => S, by simpa using hS_iso⟩
      have hGram : (∑ k : Unit, (fam.op k)ᴴ * fam.op k) ≤ (1 : ℝ) • (1 : CMatrix (Diary × R) (Diary × R)) := by
        rw [fam.complete, one_smul]
      simpa [fam, krausMap] using bohr_rectangular_kraus_trace_norm_bound fam.op (by norm_num : (0 : ℝ) ≤ 1) hGram X
    have hA_sub : A.submatrix bohrBitEquiv bohrBitEquiv =
        (calibratedReceiver x).val.submatrix insideBasisEquiv.symm insideBasisEquiv.symm := by
      ext a b; simp [A, insideBitEquiv]
    let P := (1 : Matrix (FirstCell × R) (FirstCell × R) ℂ) ⊗ₖ receiverCleanPrepMatrix 126
    let N := (1 : Matrix (FirstCell × R) (FirstCell × R) ℂ) ⊗ₖ nativeListMatrix out
    let MA := (1 : Matrix (FirstCell × R) (FirstCell × R) ℂ) ⊗ₖ A.submatrix bohrBitEquiv bohrBitEquiv
    have hK_eq (w : Basis (Fin 130)) :
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R)) =
          (((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P).submatrix eRef eRef := by
      ext ⟨⟨b₁, h₁⟩, r₁⟩ ⟨⟨b₂, h₂⟩, r₂⟩
      simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.submatrix_apply, eRef,
        Equiv.coe_fn_mk, KrausFamily.withReference, N, P]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
      simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq, receiver256Kraus,
        Matrix.submatrix_apply]
      by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;> simp [hb, hr]
    have hnat_sub :
        (krausMap ((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op
          (N * (P * Y * Pᴴ) * Nᴴ)).submatrix eRef eRef = receiver256Output x out X := by
      ext u v; unfold receiver256Output krausMap
      rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hassoc :
          ((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w * (N * (P * Y * Pᴴ) * Nᴴ) *
            (((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w)ᴴ =
          (((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P) * Y *
            ((((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P)ᴴ) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      dsimp only; rw [hassoc, hK_eq w]
      change (((((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P) * Y *
          (((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op w * N * P)ᴴ).submatrix eRef eRef) u v = _
      rw [← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef,
        ← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef, ← Matrix.conjTranspose_submatrix]
      have hY_back : Y.submatrix eRef eRef = S * X * Sᴴ := by ext a b; simp [Y]
      rw [hY_back]
    have halign_sub : (MA * Y * MAᴴ).submatrix eRef eRef = alignedReceiverOutput x X := by
      have hMA_eq : MA.submatrix eRef eRef =
          ((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R) := by
        ext ⟨⟨b₁, h₁⟩, r₁⟩ ⟨⟨b₂, h₂⟩, r₂⟩
        simp only [MA, hA_sub, Matrix.submatrix_apply, eRef, Equiv.coe_fn_mk,
          Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq, Equiv.symm_apply_apply]
        by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂ <;> simp [hb, hr]
      rw [← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef,
        ← Matrix.submatrix_mul_equiv _ _ eRef eRef eRef, ← Matrix.conjTranspose_submatrix, hMA_eq]
      have hY_back : Y.submatrix eRef eRef = S * X * Sᴴ := by ext a b; simp [Y]
      rw [hY_back]; unfold alignedReceiverOutput alignedIsometry; dsimp only
      have hprod : (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) * S =
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) * sourceIsometry x) ⊗ₖ (1 : CMatrix R R) := by
        dsimp [S]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      calc
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) *
            (S * X * Sᴴ) *
            (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R))ᴴ
          = ((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) * S) * X *
              ((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (calibratedReceiver x).val) ⊗ₖ (1 : CMatrix R R)) * S)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hprod]
    have hsynth : traceNorm (receiver256Output x out X - alignedReceiverOutput x X) ≤
        (1 / 1024 : ℝ) * traceNorm X := by
      have hsub : (krausMap ((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op
          (N * (P * Y * Pᴴ) * Nᴴ) - MA * Y * MAᴴ).submatrix eRef eRef =
          (krausMap ((receiverWorkDiscardKraus 126).withReference (FirstCell × R)).op
          (N * (P * Y * Pᴴ) * Nᴴ)).submatrix eRef eRef - (MA * Y * MAᴴ).submatrix eRef eRef := by
        ext a b; simp only [Matrix.submatrix_apply, Matrix.sub_apply]
      rw [← hnat_sub, ← halign_sub, ← hsub, traceNorm_submatrix_equiv_eq eRef]
      exact ((herr Y).2).trans (mul_le_mul_of_nonneg_left hY_norm (by norm_num))
    refine ⟨hsynth, ?_⟩
    intro hx
    have hcal : traceNorm (alignedReceiverOutput x X - idealReceiverOutput X) / 2 ≤
        (1 / 4 : ℝ) * traceNorm X := (calibrated_receiver_channel x hx X).2
    have htri : traceNorm (receiver256Output x out X - idealReceiverOutput X) ≤
        traceNorm (receiver256Output x out X - alignedReceiverOutput x X) +
          traceNorm (alignedReceiverOutput x X - idealReceiverOutput X) := by
      rw [show receiver256Output x out X - idealReceiverOutput X =
        (receiver256Output x out X - alignedReceiverOutput x X) +
          (alignedReceiverOutput x X - idealReceiverOutput X) by abel]
      exact traceNorm_add_le _ _
    have hXnn := traceNorm_nonneg_all X
    linarith
  refine ⟨out, hlen, hT, ⟨toAdmittedPool out hlen, toAdmittedPool_matrix out hlen⟩, hsynth_all, ?_⟩
  intro hx R _ _ ρ
  have hρ_norm : traceNorm ρ.matrix = 1 := by
    have habs : CFC.abs ρ.matrix = ρ.matrix := by
      have hpos : (0 : CMatrix (Diary × R) (Diary × R)) ≤ ρ.matrix := Matrix.nonneg_iff_posSemidef.mpr ρ.positive
      have hsq : ρ.matrixᴴ * ρ.matrix = ρ.matrix * ρ.matrix := by rw [ρ.positive.isHermitian.eq]
      change CFC.sqrt (ρ.matrixᴴ * ρ.matrix) = ρ.matrix; rw [hsq]; exact CFC.sqrt_mul_self ρ.matrix hpos
    change (Matrix.trace (CFC.abs ρ.matrix)).re = 1
    rw [habs, ρ.trace_one, Complex.one_re]
  have hdist : traceNorm (receiver256Output x out ρ.matrix - idealReceiverOutput ρ.matrix) / 2 ≤
      (1 / 4 : ℝ) + 1 / 1024 := by
    have h := (hsynth_all ρ.matrix).2 hx; rwa [hρ_norm, mul_one] at h
  have htr_nat : Matrix.trace (receiver256Output x out ρ.matrix) = 1 := by
    unfold receiver256Output krausMap; rw [Matrix.trace_sum]
    have hterm (w : Basis (Fin 130)) :
        Matrix.trace ((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R)) *
          ((sourceIsometry x ⊗ₖ (1 : CMatrix R R)) * ρ.matrix * (sourceIsometry x ⊗ₖ (1 : CMatrix R R))ᴴ) *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R))ᴴ) =
        Matrix.trace (((((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R))ᴴ *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R))) *
          ((sourceIsometry x ⊗ₖ (1 : CMatrix R R)) * ρ.matrix * (sourceIsometry x ⊗ₖ (1 : CMatrix R R))ᴴ)) := by
      rw [Matrix.trace_mul_cycle]
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul]
    have hcompK : (∑ w : Basis (Fin 130),
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R))ᴴ *
        (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R))) = 1 := by
      have hterm2 (w : Basis (Fin 130)) :
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R))ᴴ *
          (((1 : CMatrix FirstCell FirstCell) ⊗ₖ (receiver256Kraus out).op w) ⊗ₖ (1 : CMatrix R R)) =
          ((1 : CMatrix FirstCell FirstCell) ⊗ₖ (((receiver256Kraus out).op w)ᴴ * (receiver256Kraus out).op w)) ⊗ₖ
            (1 : CMatrix R R) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.one_mul]
      simp_rw [hterm2]
      ext ⟨⟨b₁, h₁⟩, r₁⟩ ⟨⟨b₂, h₂⟩, r₂⟩
      rw [Matrix.sum_apply]; simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hb : b₁ = b₂ <;> by_cases hr : r₁ = r₂
      · subst hb; subst hr
        simp only [↓reduceIte, one_mul, mul_one, true_and, and_true]
        rw [← Matrix.sum_apply, (receiver256Kraus out).complete, Matrix.one_apply]
      · simp [hb, hr]
      · simp [hb, hr]
      · simp [hb, hr]
    rw [hcompK, Matrix.one_mul, Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, source_isometry x, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul, ρ.trace_one]
  have htr_id : Matrix.trace (idealReceiverOutput ρ.matrix) = 1 := by
    unfold idealReceiverOutput
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ideal_isometry, Matrix.one_mul, Matrix.one_kronecker_one,
      Matrix.one_mul, ρ.trace_one]
  have h_id_prob :
      (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * idealReceiverOutput ρ.matrix)).re = 1 := by
    unfold idealReceiverOutput; dsimp only
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, ideal_bellYes_score,
      Matrix.one_kronecker_one, Matrix.one_mul, ρ.trace_one, Complex.one_re]
  have hhel := bellYes_helstrom_bound (receiver256Output x out ρ.matrix)
    (idealReceiverOutput ρ.matrix) (htr_nat.trans htr_id.symm)
  rw [h_id_prob] at hhel
  have hnat_diff :
      |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
          receiver256Output x out ρ.matrix)).re - 1| ≤ (1 / 4 : ℝ) + 1 / 1024 :=
    hhel.trans hdist
  have h1 := (abs_le.mp hnat_diff).1
  refine ⟨by linarith, ?_⟩
  intro σ hphys
  have h2 := (abs_le.mp hphys).1
  constructor <;> linarith

/-! ## Section 3: Occupied-Cell `H, S, T, CX` Positive Hermitian Generators & Matrix Exponentials -/

/-- Exact closed-form matrix exponential for ANY idempotent complex matrix `P * P = P`:
`NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P`. -/
theorem idempotent_matrix_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = 1 + (Complex.exp c - 1) • P := by
  have hpow : ∀ n : ℕ, (c • P) ^ (n + 1) = c ^ (n + 1) • P := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, ← pow_succ]
  rw [NormedSpace.exp_eq_tsum ℂ]; dsimp only
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (c • P) ^ n) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℂ) (c • P)
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  have htail : (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • (c • P) ^ (n + 1)) =
      (Complex.exp c - 1) • P := by
    have hterm (n : ℕ) : (((n + 1).factorial : ℂ)⁻¹) • (c • P) ^ (n + 1) =
        (((n + 1).factorial : ℂ)⁻¹ * c ^ (n + 1)) • P := by
      rw [hpow, smul_smul]
    simp_rw [hterm]
    have hsumC : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * c ^ n) := by
      simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul] using
        NormedSpace.expSeries_summable (𝕂 := ℂ) c
    have hsum_tail : Summable (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) * c ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsumC
    have htsum_C : (∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) * c ^ (n + 1)) = Complex.exp c - 1 := by
      have h0 := hsumC.tsum_eq_zero_add
      have hexp : Complex.exp c = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * c ^ n := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
        simp only [smul_eq_mul]
      rw [hexp, h0]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, add_sub_cancel_left]
    let smulCLM : ℂ →L[ℂ] Matrix ι ι ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) P
    have hmap := smulCLM.map_tsum hsum_tail
    simpa only [smulCLM, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, htsum_C]
      using hmap.symm
  rw [htail]

/-- Occupied-cell embedding `|0_logical⟩ ↦ |1⟩, |1_logical⟩ ↦ |2⟩` into `Fin 3` (`|0⟩ = |vac⟩`). -/
def occEmbed : Matrix (Fin 3) Qubit ℂ :=
  fun i b => if i.val = b.val + 1 then 1 else 0

/-- Single-cell occupation number projector `N_occ = occEmbed * occEmbedᴴ = diag(0, 1, 1)`. -/
def occNumber : Matrix (Fin 3) (Fin 3) ℂ := occEmbed * occEmbedᴴ

/-- Single-cell logical-`|1⟩` projector `P_1 = |2⟩⟨2|`. -/
def occMarkOne : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = 2 ∧ j = 2 then 1 else 0

/-- Occupied-cell spectral projections for `H`, `S`, `T` (on `Fin 3`) and `CX` (on `Fin 3 × Fin 3`). -/
def occProjH : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℂ) • (occNumber - occEmbed * OneGate.h.matrix * occEmbedᴴ)

def occProjS : Matrix (Fin 3) (Fin 3) ℂ := occMarkOne
def occProjT : Matrix (Fin 3) (Fin 3) ℂ := occMarkOne

def occProjCX : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1 / 2 : ℂ) • (occMarkOne ⊗ₖ (occNumber - occEmbed * OneGate.x.matrix * occEmbedᴴ))

/-- **Pillar 3 (Occupied-Cell `H, S, T, CX` Positive Hermitian Generators & Matrix Exponentials):**
Kernel-verified lift of `check_occupied_gates` (`scripts/check_selected_receiver_controls.py`), proving
Hermiticity and idempotence (positive spectral projections with coefficients `a ∈ {1, 3/2, 7/4}`),
occupied support vanishing, separate per-cell occupation conservation for `CX`, full-cell unitarity
of the literal matrix exponential `NormedSpace.exp ((-i π a) • P)`, and exact intertwining with the
literal native gates `H, S, T, CX`. -/
theorem occupied_cell_native_generators_and_exponentials :
    let pairEmbed : Matrix (Fin 3 × Fin 3) (Qubit × Qubit) ℂ := occEmbed ⊗ₖ occEmbed
    let pairNumber : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := occNumber ⊗ₖ occNumber
    let UH := NormedSpace.exp ((-Complex.I * (Real.pi * (1 : ℝ) : ℂ)) • occProjH)
    let US := NormedSpace.exp ((-Complex.I * (Real.pi * ((3 / 2 : ℝ) : ℂ))) • occProjS)
    let UT := NormedSpace.exp ((-Complex.I * (Real.pi * ((7 / 4 : ℝ) : ℂ))) • occProjT)
    let UCX := NormedSpace.exp ((-Complex.I * (Real.pi * (1 : ℝ) : ℂ)) • occProjCX)
    -- (1) Hermiticity and idempotence (positive spectral projections)
    (occProjHᴴ = occProjH ∧ occProjH * occProjH = occProjH) ∧
    (occProjSᴴ = occProjS ∧ occProjS * occProjS = occProjS) ∧
    (occProjTᴴ = occProjT ∧ occProjT * occProjT = occProjT) ∧
    (occProjCXᴴ = occProjCX ∧ occProjCX * occProjCX = occProjCX) ∧
    -- (2) Support vanishes outside occupied subspace
    occProjH * (1 - occNumber) = 0 ∧
    occProjS * (1 - occNumber) = 0 ∧
    occProjT * (1 - occNumber) = 0 ∧
    occProjCX * (1 - pairNumber) = 0 ∧
    -- (3) CX separately commutes with occupation number at each cell
    occProjCX * (occNumber ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      (occNumber ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * occProjCX ∧
    occProjCX * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ occNumber) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ occNumber) * occProjCX ∧
    -- (4) Exact matrix exponentials are unitary on the entire cell and implement literal H, S, T, CX
    (UHᴴ * UH = 1 ∧ UH * occEmbed = occEmbed * OneGate.h.matrix) ∧
    (USᴴ * US = 1 ∧ US * occEmbed = occEmbed * OneGate.s.matrix) ∧
    (UTᴴ * UT = 1 ∧ UT * occEmbed = occEmbed * OneGate.t.matrix) ∧
    (UCXᴴ * UCX = 1 ∧ UCX * pairEmbed = pairEmbed * cxMatrix) := by
  dsimp only
  have hE_iso : occEmbedᴴ * occEmbed = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [occEmbed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  have hN_H : occNumberᴴ = occNumber := by
    unfold occNumber; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hN_sq : occNumber * occNumber = occNumber := by
    unfold occNumber; rw [Matrix.mul_assoc, ← Matrix.mul_assoc occEmbedᴴ, hE_iso, Matrix.one_mul]
  have hN_E : occNumber * occEmbed = occEmbed := by
    unfold occNumber; rw [Matrix.mul_assoc, hE_iso, Matrix.mul_one]
  have hE_N : occEmbedᴴ * occNumber = occEmbedᴴ := by
    unfold occNumber; rw [← Matrix.mul_assoc, hE_iso, Matrix.one_mul]
  have hH_H : OneGate.h.matrixᴴ = OneGate.h.matrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OneGate.matrix, SingleClifford.matrix, Matrix.conjTranspose_apply, hadamardCoefficient_star]
  have hH_sq : OneGate.h.matrix * OneGate.h.matrix = 1 := by
    have := OneGate.isometry .h; rwa [IsEncoding, hH_H] at this
  have hX_H : OneGate.x.matrixᴴ = OneGate.x.matrix := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [OneGate.matrix, xMatrix, Matrix.conjTranspose_apply]
  have hX_sq : OneGate.x.matrix * OneGate.x.matrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [OneGate.matrix, xMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hM1_H : occMarkOneᴴ = occMarkOne := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [occMarkOne, Matrix.conjTranspose_apply]
  have hM1_sq : occMarkOne * occMarkOne = occMarkOne := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [occMarkOne, Matrix.mul_apply]
  have hM1_N : occMarkOne * occNumber = occMarkOne := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [occMarkOne, occNumber, occEmbed, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three]
  have hN_M1 : occNumber * occMarkOne = occMarkOne := by
    have := congrArg Matrix.conjTranspose hM1_N
    rw [Matrix.conjTranspose_mul, hN_H, hM1_H] at this; exact this
  -- H projector properties
  have hPH_H : occProjHᴴ = occProjH := by
    unfold occProjH
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hN_H, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_H, Matrix.mul_assoc]
    norm_num
  have hPH_sq : occProjH * occProjH = occProjH := by
    unfold occProjH
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hN_sq]
    have h1 : occNumber * (occEmbed * OneGate.h.matrix * occEmbedᴴ) =
        occEmbed * OneGate.h.matrix * occEmbedᴴ := by
      simp only [← Matrix.mul_assoc]; rw [hN_E]
    have h2 : (occEmbed * OneGate.h.matrix * occEmbedᴴ) * occNumber =
        occEmbed * OneGate.h.matrix * occEmbedᴴ := by
      simp only [Matrix.mul_assoc]; rw [hE_N]
    have h3 : (occEmbed * OneGate.h.matrix * occEmbedᴴ) * (occEmbed * OneGate.h.matrix * occEmbedᴴ) =
        occNumber := by
      calc
        occEmbed * OneGate.h.matrix * occEmbedᴴ * (occEmbed * OneGate.h.matrix * occEmbedᴴ)
          = occEmbed * OneGate.h.matrix * (occEmbedᴴ * occEmbed) * OneGate.h.matrix * occEmbedᴴ := by
              simp only [Matrix.mul_assoc]
        _ = occEmbed * (OneGate.h.matrix * OneGate.h.matrix) * occEmbedᴴ := by
              rw [hE_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = occNumber := by rw [hH_sq, Matrix.mul_one]; rfl
    rw [h1, h2, h3]
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPH_supp : occProjH * (1 - occNumber) = 0 := by
    unfold occProjH
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_one, hN_sq, sub_self, zero_sub]
    have h2 : (occEmbed * OneGate.h.matrix * occEmbedᴴ) * occNumber =
        occEmbed * OneGate.h.matrix * occEmbedᴴ := by simp only [Matrix.mul_assoc]; rw [hE_N]
    rw [h2, sub_self, neg_zero, smul_zero]
  have hM1_supp : occMarkOne * (1 - occNumber) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hM1_N, sub_self]
  -- CX projector properties (factor out P_X = (N - E X Eᴴ)/2)
  let PX : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (occNumber - occEmbed * OneGate.x.matrix * occEmbedᴴ)
  have hPX_H : PXᴴ = PX := by
    dsimp [PX]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hN_H, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX_H, Matrix.mul_assoc]
    norm_num
  have hPX_sq : PX * PX = PX := by
    dsimp [PX]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hN_sq]
    have h1 : occNumber * (occEmbed * OneGate.x.matrix * occEmbedᴴ) = occEmbed * OneGate.x.matrix * occEmbedᴴ := by
      simp only [← Matrix.mul_assoc]; rw [hN_E]
    have h2 : (occEmbed * OneGate.x.matrix * occEmbedᴴ) * occNumber = occEmbed * OneGate.x.matrix * occEmbedᴴ := by
      simp only [Matrix.mul_assoc]; rw [hE_N]
    have h3 : (occEmbed * OneGate.x.matrix * occEmbedᴴ) * (occEmbed * OneGate.x.matrix * occEmbedᴴ) = occNumber := by
      calc
        occEmbed * OneGate.x.matrix * occEmbedᴴ * (occEmbed * OneGate.x.matrix * occEmbedᴴ)
          = occEmbed * OneGate.x.matrix * (occEmbedᴴ * occEmbed) * OneGate.x.matrix * occEmbedᴴ := by
              simp only [Matrix.mul_assoc]
        _ = occEmbed * (OneGate.x.matrix * OneGate.x.matrix) * occEmbedᴴ := by
              rw [hE_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = occNumber := by rw [hX_sq, Matrix.mul_one]; rfl
    rw [h1, h2, h3]; ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPX_N : PX * occNumber = PX := by
    dsimp [PX]; rw [Matrix.smul_mul, Matrix.sub_mul, hN_sq]
    have h2 : (occEmbed * OneGate.x.matrix * occEmbedᴴ) * occNumber = occEmbed * OneGate.x.matrix * occEmbedᴴ := by
      simp only [Matrix.mul_assoc]; rw [hE_N]
    rw [h2]
  have hN_PX : occNumber * PX = PX := by
    have := congrArg Matrix.conjTranspose hPX_N
    rw [Matrix.conjTranspose_mul, hN_H, hPX_H] at this; exact this
  have hPCX_eq : occProjCX = occMarkOne ⊗ₖ PX := by
    unfold occProjCX; dsimp [PX]; rw [Matrix.kronecker_smul]
  have hPCX_H : occProjCXᴴ = occProjCX := by
    rw [hPCX_eq, Matrix.conjTranspose_kronecker, hM1_H, hPX_H]
  have hPCX_sq : occProjCX * occProjCX = occProjCX := by
    rw [hPCX_eq, ← Matrix.mul_kronecker_mul, hM1_sq, hPX_sq]
  have hPCX_supp : occProjCX * (1 - occNumber ⊗ₖ occNumber) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hPCX_eq, ← Matrix.mul_kronecker_mul, hM1_N, hPX_N, sub_self]
  have hPCX_comm1 : occProjCX * (occNumber ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      (occNumber ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) * occProjCX := by
    rw [hPCX_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hM1_N, hN_M1,
      Matrix.mul_one, Matrix.one_mul]
  have hPCX_comm2 : occProjCX * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ occNumber) =
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ occNumber) * occProjCX := by
    rw [hPCX_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPX_N, hN_PX,
      Matrix.mul_one, Matrix.one_mul]
  -- General unitarity helper for exp((-i θ) • P) with Pᴴ = P, P^2 = P
  have hexp_unit {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ)
      (hH : Pᴴ = P) (hsq : P * P = P) (θ : ℝ) :
      (NormedSpace.exp ((-Complex.I * (θ : ℂ)) • P))ᴴ *
        NormedSpace.exp ((-Complex.I * (θ : ℂ)) • P) = 1 := by
    rw [idempotent_matrix_exp P hsq]
    have hconj : star (Complex.exp (-Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
      change (starRingEnd ℂ) _ * _ = 1
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hsq]
    have hzero : (Complex.exp (-Complex.I * (θ : ℂ)) - 1) +
        (star (Complex.exp (-Complex.I * (θ : ℂ)) - 1)) +
        star (Complex.exp (-Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-Complex.I * (θ : ℂ)) - 1) = 0 := by
      rw [star_sub, star_one]
      linear_combination hconj
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination P i j * hzero
  -- Exact phases for H (-1), S (I), T (exp(i pi/4)), CX (-1)
  have hph_pi : Complex.exp (-Complex.I * ((Real.pi * (1 : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [show -Complex.I * ((Real.pi * (1 : ℝ) : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hph_S : Complex.exp (-Complex.I * ((Real.pi * (3 / 2 : ℝ) : ℝ) : ℂ)) = Complex.I := by
    rw [show -Complex.I * ((Real.pi * (3 / 2 : ℝ) : ℝ) : ℂ) =
        ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  have hph_T : Complex.exp (-Complex.I * ((Real.pi * (7 / 4 : ℝ) : ℝ) : ℂ)) =
      hadamardCoefficient * (1 + Complex.I) := by
    rw [ht_exp_pi_div_4]
    have harg : -Complex.I * ((Real.pi * (7 / 4 : ℝ) : ℝ) : ℂ) =
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨⟨hPH_H, hPH_sq⟩, ⟨hM1_H, hM1_sq⟩, ⟨hM1_H, hM1_sq⟩, ⟨hPCX_H, hPCX_sq⟩,
    hPH_supp, hM1_supp, hM1_supp, hPCX_supp, hPCX_comm1, hPCX_comm2, ?_, ?_, ?_, ?_⟩
  · -- H exponential
    refine ⟨by simpa [Complex.ofReal_mul] using hexp_unit occProjH hPH_H hPH_sq (Real.pi * 1), ?_⟩
    rw [idempotent_matrix_exp occProjH hPH_sq]
    have harg : -Complex.I * (Real.pi * (1 : ℝ) : ℂ) = -Complex.I * ((Real.pi * (1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, hph_pi]
    unfold occProjH
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      Matrix.sub_mul, hN_E, Matrix.mul_assoc (occEmbed * OneGate.h.matrix), hE_iso, Matrix.mul_one]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  · -- S exponential
    refine ⟨by simpa [Complex.ofReal_mul] using hexp_unit occProjS hM1_H hM1_sq (Real.pi * (3 / 2)), ?_⟩
    rw [idempotent_matrix_exp occProjS hM1_sq]
    have harg : -Complex.I * (Real.pi * ((3 / 2 : ℝ) : ℂ)) = -Complex.I * ((Real.pi * (3 / 2 : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, hph_S]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [occProjS, occMarkOne, occEmbed, OneGate.matrix, SingleClifford.matrix,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · -- T exponential
    refine ⟨by simpa [Complex.ofReal_mul] using hexp_unit occProjT hM1_H hM1_sq (Real.pi * (7 / 4)), ?_⟩
    rw [idempotent_matrix_exp occProjT hM1_sq]
    have harg : -Complex.I * (Real.pi * ((7 / 4 : ℝ) : ℂ)) = -Complex.I * ((Real.pi * (7 / 4 : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, hph_T]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [occProjT, occMarkOne, occEmbed, OneGate.matrix, tMatrix,
        Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  · -- CX exponential
    refine ⟨by simpa [Complex.ofReal_mul] using hexp_unit occProjCX hPCX_H hPCX_sq (Real.pi * 1), ?_⟩
    rw [idempotent_matrix_exp occProjCX hPCX_sq]
    have harg : -Complex.I * (Real.pi * (1 : ℝ) : ℂ) = -Complex.I * ((Real.pi * (1 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [harg, hph_pi, hPCX_eq]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul]
    have hPX_E : PX * occEmbed = (1 / 2 : ℂ) • (occEmbed - occEmbed * OneGate.x.matrix) := by
      dsimp [PX]
      rw [Matrix.smul_mul, Matrix.sub_mul, hN_E, Matrix.mul_assoc (occEmbed * OneGate.x.matrix),
        hE_iso, Matrix.mul_one]
    rw [hPX_E, Matrix.kronecker_smul, smul_smul]
    have hc : ((-1 - 1 : ℂ) * (1 / 2 : ℂ)) = -1 := by norm_num
    rw [hc]
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [occMarkOne, occEmbed, OneGate.matrix, xMatrix, cxMatrix, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

/-! ## Section 4: Prescribed Two-EPR 16-Kraus Fine Bell Readout Circuit -/

/-- Bell basis ket `|Φ_{z, x}⟩ = (|0, z⟩ + (-1)^x |1, 1 ⊕ z⟩) / √2` on `Qubit × Qubit`. -/
def bellParityKet (zPar xPar : Qubit) : Qubit × Qubit → ℂ :=
  fun q =>
    if q = (0, zPar) then hadamardCoefficient
    else if q = (1, 1 + zPar) then (if xPar = 0 then hadamardCoefficient else -hadamardCoefficient)
    else 0

/-- Rank-1 Bell-basis / Pauli-parity projector `|Φ_{z, x}⟩⟨Φ_{z, x}|` on `Qubit × Qubit`. -/
def bellParityProj (zPar xPar : Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  Matrix.vecMulVec (bellParityKet zPar xPar) (star (bellParityKet zPar xPar))

/-- Independent 2-wire EPR bank preparation `CX(0 → 1) (H ⊗ I) |00⟩`. -/
def fineBankKet : Qubit × Qubit → ℂ :=
  fun q => (cxMatrix * (OneGate.h.matrix ⊗ₖ (1 : CMatrix Qubit Qubit))) q (0, 0)

/-- 4-wire parity coupling `CX(dA → pA) CX(dB → pB)` on `(dA, dB) × (pA, pB)`. -/
def fineParityCoupling :
    CMatrix ((Qubit × Qubit) × (Qubit × Qubit)) ((Qubit × Qubit) × (Qubit × Qubit)) :=
  fun o i =>
    if o.1 = i.1 ∧ o.2.1 = i.2.1 + i.1.1 ∧ o.2.2 = i.2.2 + i.1.2 then 1 else 0

/-- `ZZ`-parity Kraus operator for visible pointer outcome `(zA, zB)`. -/
def fineZZKraus (zRec : Qubit × Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun dOut dIn =>
    ∑ p : Qubit × Qubit, fineParityCoupling (dOut, zRec) (dIn, p) * fineBankKet p

/-- `XX`-parity Kraus operator for visible pointer outcome `(xA, xB)`. -/
def fineXXKraus (xRec : Qubit × Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  (OneGate.h.matrix ⊗ₖ OneGate.h.matrix) * fineZZKraus xRec * (OneGate.h.matrix ⊗ₖ OneGate.h.matrix)

/-- Full 16-outcome visible Kraus operator `K_{zA, zB, xA, xB} = K^X_{xA, xB} K^Z_{zA, zB}`. -/
def fineBellKraus (ξ : (Qubit × Qubit) × (Qubit × Qubit)) :
    CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fineXXKraus ξ.2 * fineZZKraus ξ.1

/-- Aggregate YES effect summing `K_ξᴴ K_ξ` over the 4 YES records `zA = zB ∧ xA = xB`. -/
def fineBellYesEffect : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  ∑ ξ : (Qubit × Qubit) × (Qubit × Qubit),
    if ξ.1.1 = ξ.1.2 ∧ ξ.2.1 = ξ.2.2 then (fineBellKraus ξ)ᴴ * fineBellKraus ξ else 0

/-- Ideal diary comparison isometry `|d⟩ ↦ |Φ⁺⟩_{B,A} ⊗ |d⟩_{D'}` on `(Qubit × Qubit) × Qubit`. -/
def fineIdealDiaryIsometry : CMatrix ((Qubit × Qubit) × Qubit) Qubit :=
  fun o d => if o.2 = d then bellParityKet 0 0 o.1 else 0

/-- Literal 2-wire `NativeLetter` preparation word `[H(0), CX(0 → 1)]` for each private EPR bank. -/
def fineBankPrepWord : List (NativeLetter (Fin 2)) :=
  [.single .h 0, .cx ⟨(0, 1), by decide⟩]

/-- Literal 4-wire `NativeLetter` parity-coupling word `[CX(0 → 2), CX(1 → 3)]` (`dA → pA, dB → pB`). -/
def fineParityCouplingWord : List (NativeLetter (Fin 4)) :=
  [.cx ⟨(0, 2), by decide⟩, .cx ⟨(1, 3), by decide⟩]

/-- Literal 2-wire `NativeLetter` Hadamard basis-change word `[H(0), H(1)]` for `XX` parity. -/
def fineBasisChangeWord : List (NativeLetter (Fin 2)) :=
  [.single .h 0, .single .h 1]

/-- Coordinate equivalence `Basis (Fin 2) ≃ Qubit × Qubit`. -/
def fineFin2Equiv : Basis (Fin 2) ≃ Qubit × Qubit where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

/-- Coordinate equivalence `Basis (Fin 4) ≃ (Qubit × Qubit) × (Qubit × Qubit)`. -/
def fineFin4Equiv : Basis (Fin 4) ≃ (Qubit × Qubit) × (Qubit × Qubit) where
  toFun f := ((f 0, f 1), (f 2, f 3))
  invFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

set_option maxHeartbeats 800000 in
/-- **Pillar 4 (Prescribed Two-EPR 16-Kraus Fine Bell Readout Circuit & Exact Resource Counts):**
Complete kernel-verified lift of `check_fine_readout` (`scripts/check_selected_receiver_controls.py`),
proving:
1. Independent EPR bank preparation produces `|Φ⁺⟩`, realized literally by `fineBankPrepWord`.
2. `fineParityCouplingWord` and `fineBasisChangeWord` literally realize `fineParityCoupling` and
   `H ⊗ H`, giving the exact resource counts: `16` visible records, `4` YES records, `2` private
   EPR pairs, `4` private pointer qubits, `12` native gate calls (`2 * 2 + 2 * 2 + 2 * 2`), and `4`
   local `Z` reads.
3. Every one of the 16 visible Kraus operators equals `(1/2) • |Φ_{zA⊕zB, xA⊕xB}⟩⟨Φ_{zA⊕zB, xA⊕xB}|`.
4. All 16 records form a complete trace-preserving instrument (`∑ K_ξᴴ K_ξ = 1`).
5. The sum of the 4 YES effects equals `|Φ⁺⟩⟨Φ⁺|`.
6. On the ideal diary comparison isometry `|Φ⁺⟩ ⊗ I_2`, the YES effect scores identically `1` on
   every diary input AND every normalized joint density `ρ : Density (Qubit × R)` with arbitrary
   finite untouched reference `R`. -/
theorem fine_bell_readout_16_kraus_complete :
    fineBankKet = bellParityKet 0 0 ∧
    (∀ ξ : (Qubit × Qubit) × (Qubit × Qubit),
      fineBellKraus ξ = (1 / 2 : ℂ) • bellParityProj (ξ.1.1 + ξ.1.2) (ξ.2.1 + ξ.2.2)) ∧
    (∑ ξ : (Qubit × Qubit) × (Qubit × Qubit), (fineBellKraus ξ)ᴴ * fineBellKraus ξ) = 1 ∧
    fineBellYesEffect = bellParityProj 0 0 ∧
    fineIdealDiaryIsometryᴴ * (fineBellYesEffect ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      fineIdealDiaryIsometry = 1 ∧
    (∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Qubit × R)),
      let V := fineIdealDiaryIsometry ⊗ₖ (1 : CMatrix R R)
      let E := (fineBellYesEffect ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix R R)
      Matrix.trace (E * (V * ρ.matrix * Vᴴ)) = 1) ∧
    -- Literal NativeLetter circuit realizations and exact resource counts (16, 4, 2, 4, 12, 4)
    ((∀ q : Qubit × Qubit,
        (nativeListMatrix fineBankPrepWord).submatrix fineFin2Equiv.symm fineFin2Equiv.symm q (0, 0) =
          fineBankKet q) ∧
      (nativeListMatrix fineParityCouplingWord).submatrix fineFin4Equiv.symm fineFin4Equiv.symm =
        fineParityCoupling ∧
      (nativeListMatrix fineBasisChangeWord).submatrix fineFin2Equiv.symm fineFin2Equiv.symm =
        OneGate.h.matrix ⊗ₖ OneGate.h.matrix ∧
      Fintype.card ((Qubit × Qubit) × (Qubit × Qubit)) = 16 ∧
      (Finset.univ.filter fun ξ : (Qubit × Qubit) × (Qubit × Qubit) =>
        ξ.1.1 = ξ.1.2 ∧ ξ.2.1 = ξ.2.2).card = 4 ∧
      2 * Fintype.card (Fin 2) = 4 ∧
      2 * fineBankPrepWord.length + 2 * fineParityCouplingWord.length +
        2 * fineBasisChangeWord.length = 12) := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hh_star : star hadamardCoefficient = hadamardCoefficient := hadamardCoefficient_star
  have hbank : fineBankKet = bellParityKet 0 0 := by
    funext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [fineBankKet, bellParityKet, cxMatrix, OneGate.matrix, SingleClifford.matrix,
        Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hzz (zRec : Qubit × Qubit) (dOut dIn : Qubit × Qubit) :
      fineZZKraus zRec dOut dIn =
        if dOut = dIn ∧ dIn.1 + dIn.2 = zRec.1 + zRec.2 then hadamardCoefficient else 0 := by
    unfold fineZZKraus; rw [hbank]
    let p0 : Qubit × Qubit := (zRec.1 + dIn.1, zRec.2 + dIn.2)
    have hfin2 (a b : Qubit) : (a + b) + b = a := by fin_cases a <;> fin_cases b <;> rfl
    have hfin2_eq (a b c : Qubit) : a = c + b ↔ c = a + b := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rw [Finset.sum_eq_single p0]
    · unfold fineParityCoupling
      have h1 : zRec.1 = p0.1 + dIn.1 := (hfin2 zRec.1 dIn.1).symm
      have h2 : zRec.2 = p0.2 + dIn.2 := (hfin2 zRec.2 dIn.2).symm
      by_cases hd : dOut = dIn
      · rw [if_pos ⟨hd, h1, h2⟩, one_mul]
        have hpar : (dIn.1 + dIn.2 = zRec.1 + zRec.2) ↔ (p0 = (0, 0) ∨ p0 = (1, 1)) := by
          dsimp [p0]; rcases dIn with ⟨i1, i2⟩; rcases zRec with ⟨z1, z2⟩
          fin_cases i1 <;> fin_cases i2 <;> fin_cases z1 <;> fin_cases z2 <;> decide
        by_cases hp : dIn.1 + dIn.2 = zRec.1 + zRec.2
        · rw [if_pos ⟨hd, hp⟩]
          rcases hpar.mp hp with h0 | h11
          · simp [bellParityKet, h0]
          · simp [bellParityKet, h11]
        · rw [if_neg (fun h => hp h.2)]
          have hne0 : p0 ≠ (0, 0) := fun h => hp (hpar.mpr (Or.inl h))
          have hne1 : p0 ≠ (1, 1) := fun h => hp (hpar.mpr (Or.inr h))
          simp [bellParityKet, hne0, hne1]
      · rw [if_neg (fun h => hd h.1), zero_mul, if_neg (fun h => hd h.1)]
    · intro p _ hp
      unfold fineParityCoupling
      have hne : ¬(dOut = dIn ∧ zRec.1 = p.1 + dIn.1 ∧ zRec.2 = p.2 + dIn.2) := by
        rintro ⟨_, h1, h2⟩
        exact hp (Prod.ext ((hfin2_eq _ _ _).mp h1) ((hfin2_eq _ _ _).mp h2))
      rw [if_neg hne, zero_mul]
    · simp
  have hh2 : hadamardCoefficient ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hh
  have hxx (xRec : Qubit × Qubit) (dOut dIn : Qubit × Qubit) :
      fineXXKraus xRec dOut dIn =
        if dOut = dIn then hadamardCoefficient / 2
        else if dOut = (dIn.1 + 1, dIn.2 + 1) then
          (if xRec.1 + xRec.2 = 0 then hadamardCoefficient / 2 else -(hadamardCoefficient / 2))
        else 0 := by
    have hD (a b : Qubit × Qubit) :
        fineZZKraus xRec a b =
          if a = b ∧ b.1 + b.2 = xRec.1 + xRec.2 then hadamardCoefficient else 0 := hzz xRec a b
    have hmul : fineXXKraus xRec dOut dIn =
        ∑ k : Qubit × Qubit,
          (OneGate.h.matrix ⊗ₖ OneGate.h.matrix) dOut k *
            (if k.1 + k.2 = xRec.1 + xRec.2 then hadamardCoefficient else 0) *
            (OneGate.h.matrix ⊗ₖ OneGate.h.matrix) k dIn := by
      unfold fineXXKraus
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp [hD]
      · intro l _ hl; simp [hD, hl]
      · simp
    rw [hmul]
    generalize hxp : xRec.1 + xRec.2 = xp
    rcases dOut with ⟨o1, o2⟩; rcases dIn with ⟨i1, i2⟩
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply]
    have h5 : hadamardCoefficient ^ 5 = hadamardCoefficient / 4 := by
      calc hadamardCoefficient ^ 5 = (hadamardCoefficient ^ 2) ^ 2 * hadamardCoefficient := by ring
        _ = (1 / 2 : ℂ) ^ 2 * hadamardCoefficient := by rw [hh2]
        _ = hadamardCoefficient / 4 := by ring
    fin_cases xp <;> fin_cases o1 <;> fin_cases o2 <;> fin_cases i1 <;> fin_cases i2 <;>
      simp [OneGate.matrix, SingleClifford.matrix] <;>
      (first | ring1 | linear_combination 2 * h5 | linear_combination -2 * h5)
  have hkraus : ∀ ξ : (Qubit × Qubit) × (Qubit × Qubit),
      fineBellKraus ξ = (1 / 2 : ℂ) • bellParityProj (ξ.1.1 + ξ.1.2) (ξ.2.1 + ξ.2.2) := by
    rintro ⟨zRec, xRec⟩
    ext dOut dIn
    unfold fineBellKraus
    rw [Matrix.mul_apply, Finset.sum_eq_single dIn]
    · rw [hzz, hxx]
      generalize hzp : zRec.1 + zRec.2 = zp
      generalize hxp : xRec.1 + xRec.2 = xp
      rcases dOut with ⟨o1, o2⟩; rcases dIn with ⟨i1, i2⟩
      fin_cases zp <;> fin_cases xp <;> fin_cases o1 <;> fin_cases o2 <;> fin_cases i1 <;> fin_cases i2 <;>
        simp [bellParityProj, bellParityKet, Matrix.vecMulVec_apply, hh_star] <;> ring
    · intro k _ hk; rw [hzz, if_neg (fun h => hk h.1), mul_zero]
    · simp
  have hproj_H (zp xp : Qubit) : (bellParityProj zp xp)ᴴ = bellParityProj zp xp := by
    ext a b
    simp only [bellParityProj, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', star_star, mul_comm]
  have hh_conj : (starRingEnd ℂ) hadamardCoefficient = hadamardCoefficient := hadamardCoefficient_star
  have hproj_sq (zp xp : Qubit) : bellParityProj zp xp * bellParityProj zp xp = bellParityProj zp xp := by
    have hnorm : (∑ k : Qubit × Qubit, star (bellParityKet zp xp k) * bellParityKet zp xp k) = 1 := by
      fin_cases zp <;> fin_cases xp <;>
        simp [bellParityKet, Fintype.sum_prod_type, Fin.sum_univ_two, hh_conj, hh] <;>
        norm_num
    ext a b
    simp only [bellParityProj, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ k : Qubit × Qubit,
          bellParityKet zp xp a * star (bellParityKet zp xp k) *
            (bellParityKet zp xp k * star (bellParityKet zp xp b)))
        = bellParityKet zp xp a *
            (∑ k : Qubit × Qubit, star (bellParityKet zp xp k) * bellParityKet zp xp k) *
            star (bellParityKet zp xp b) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = bellParityKet zp xp a * star (bellParityKet zp xp b) := by rw [hnorm, mul_one]
  have hterm_sq (ξ : (Qubit × Qubit) × (Qubit × Qubit)) :
      (fineBellKraus ξ)ᴴ * fineBellKraus ξ =
        (1 / 4 : ℂ) • bellParityProj (ξ.1.1 + ξ.1.2) (ξ.2.1 + ξ.2.2) := by
    rw [hkraus ξ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hproj_H, hproj_sq]
    norm_num
  have hcomp : (∑ ξ : (Qubit × Qubit) × (Qubit × Qubit), (fineBellKraus ξ)ᴴ * fineBellKraus ξ) = 1 := by
    simp_rw [hterm_sq]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [bellParityProj, bellParityKet, Matrix.vecMulVec_apply, hh_star, hh] <;>
      norm_num
  have hyes : fineBellYesEffect = bellParityProj 0 0 := by
    unfold fineBellYesEffect
    simp_rw [hterm_sq]
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [bellParityProj, bellParityKet, Matrix.vecMulVec_apply, hh_star] <;> ring
  have hideal : fineIdealDiaryIsometryᴴ * (fineBellYesEffect ⊗ₖ (1 : CMatrix Qubit Qubit)) *
      fineIdealDiaryIsometry = 1 := by
    rw [hyes]
    have h4 : hadamardCoefficient ^ 4 = (1 / 4 : ℂ) := by
      calc hadamardCoefficient ^ 4 = (hadamardCoefficient * hadamardCoefficient) ^ 2 := by ring
        _ = (1 / 2 : ℂ) ^ 2 := by rw [hh]
        _ = 1 / 4 := by norm_num
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [fineIdealDiaryIsometry, bellParityProj, bellParityKet, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, hh_conj] <;>
      (first | ring1 | linear_combination 4 * h4)
  have hsingleLift_eval {W : Type} [Fintype W] [DecidableEq W] (q : W) (U : CMatrix Qubit Qubit)
      (f₁ f₂ : Basis W) :
      singleLift q U f₁ f₂ = if ∀ u, u ≠ q → f₁ u = f₂ u then U (f₁ q) (f₂ q) else 0 := by
    change relocate (wireBasisEquiv (singleSplit q))
      (tensorOnSum (relocate unitBasisEquiv.symm U) 1) f₁ f₂ = _
    unfold tensorOnSum
    simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
      wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
      Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Equiv.symm_symm]
    have hEq :
        ((fun u : {u : W // u ≠ q} => f₁ u.val) = (fun u : {u : W // u ≠ q} => f₂ u.val)) ↔
          (∀ u, u ≠ q → f₁ u = f₂ u) :=
      ⟨fun h u hu => congrFun h ⟨u, hu⟩, fun h => funext fun u => h u.val u.property⟩
    by_cases h : ∀ u, u ≠ q → f₁ u = f₂ u
    · rw [if_pos h, if_pos (hEq.mpr h), mul_one]
    · rw [if_neg h, if_neg (fun he => h (hEq.mp he)), mul_zero]
  have hcx_eval {W : Type} [Fintype W] [DecidableEq W] (c t : W) (hct : c ≠ t) (a b : Basis W) :
      (NativeLetter.cx ⟨(c, t), hct⟩).matrix a b =
        if ∀ u, u ≠ t → a u = b u then
          (if a t = b t + b c then 1 else 0)
        else 0 := by
    change (CliffordGate.cx c t hct).matrix a b = _
    unfold CliffordGate.matrix tensorOnSum cxWireMatrix cxMatrix
    simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
      wireBasisEquiv, sumBasisEquiv, twoBasisEquiv, pairSplit,
      Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, Equiv.symm_symm]
    by_cases hrest : ∀ u, u ≠ t → a u = b u
    · rw [if_pos hrest]
      have hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => a u.val) =
          (fun u : {u : W // u ≠ c ∧ u ≠ t} => b u.val) :=
        funext fun u => hrest u.val u.property.2
      rw [if_pos hpair, mul_one, hrest c hct]
      generalize hbc : b c = bbc; generalize hat : a t = bat; generalize hbt : b t = bbt
      fin_cases bbc <;> fin_cases bat <;> fin_cases bbt <;> simp
    · rw [if_neg hrest]
      by_cases hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => a u.val) =
          (fun u : {u : W // u ≠ c ∧ u ≠ t} => b u.val)
      · have hac : a c ≠ b c := fun he => hrest fun u hu =>
          if huc : u = c then huc ▸ he else congrFun hpair ⟨u, huc, hu⟩
        rw [if_pos hpair, mul_one, if_neg (fun he => hac he.1)]
      · rw [if_neg hpair, mul_zero]
  have hbank_word : ∀ q : Qubit × Qubit,
      (nativeListMatrix fineBankPrepWord).submatrix fineFin2Equiv.symm fineFin2Equiv.symm q (0, 0) =
        fineBankKet q := by
    intro ⟨q0, q1⟩
    rw [Matrix.submatrix_apply, show fineBankPrepWord = [.single .h 0] ++ [.cx ⟨(0, 1), by decide⟩] from rfl,
      native_list_append]
    have h1 : nativeListMatrix [.cx ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩] =
        (NativeLetter.cx ⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩).matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
    have h2 : nativeListMatrix [.single .h (0 : Fin 2)] = singleLift (0 : Fin 2) OneGate.h.matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, embedSingle]
    rw [h1, h2, Matrix.mul_apply, Fintype.sum_equiv fineFin2Equiv _ (fun p : Qubit × Qubit =>
      (NativeLetter.cx ⟨(0, 1), by decide⟩).matrix (fineFin2Equiv.symm (q0, q1)) (fineFin2Equiv.symm p) *
        singleLift (0 : Fin 2) OneGate.h.matrix (fineFin2Equiv.symm p) (fineFin2Equiv.symm (0, 0)))
      (fun f => by simp)]
    simp_rw [hcx_eval, hsingleLift_eval]
    rw [hbank]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.forall_fin_two]
    fin_cases q0 <;> fin_cases q1 <;>
      simp [fineFin2Equiv, bellParityKet, OneGate.matrix, SingleClifford.matrix]
  have hcoup_word :
      (nativeListMatrix fineParityCouplingWord).submatrix fineFin4Equiv.symm fineFin4Equiv.symm =
        fineParityCoupling := by
    ext ⟨⟨o0, o1⟩, ⟨o2, o3⟩⟩ ⟨⟨i0, i1⟩, ⟨i2, i3⟩⟩
    rw [Matrix.submatrix_apply,
      show fineParityCouplingWord = [.cx ⟨(0, 2), by decide⟩] ++ [.cx ⟨(1, 3), by decide⟩] from rfl,
      native_list_append]
    have h1 : nativeListMatrix [.cx ⟨((1 : Fin 4), (3 : Fin 4)), by decide⟩] =
        (NativeLetter.cx ⟨((1 : Fin 4), (3 : Fin 4)), by decide⟩).matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
    have h2 : nativeListMatrix [.cx ⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩] =
        (NativeLetter.cx ⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩).matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
    rw [h1, h2, Matrix.mul_apply]
    let mid : Basis (Fin 4) := fineFin4Equiv.symm ((i0, i1), (i2 + i0, i3))
    rw [Finset.sum_eq_single mid]
    · rw [hcx_eval, hcx_eval]
      have hmid_eq : (∀ u : Fin 4, u ≠ 2 → mid u = fineFin4Equiv.symm ((i0, i1), (i2, i3)) u) ∧
          mid 2 = fineFin4Equiv.symm ((i0, i1), (i2, i3)) 2 + fineFin4Equiv.symm ((i0, i1), (i2, i3)) 0 := by
        refine ⟨fun u hu => ?_, by rfl⟩
        fin_cases u <;> (try exact (hu rfl).elim) <;> rfl
      rw [if_pos hmid_eq.1, if_pos hmid_eq.2, mul_one]
      have hiff : ((∀ u : Fin 4, u ≠ 3 → fineFin4Equiv.symm ((o0, o1), (o2, o3)) u = mid u) ∧
          fineFin4Equiv.symm ((o0, o1), (o2, o3)) 3 = mid 3 + mid 1) ↔
          ((o0, o1) = (i0, i1) ∧ o2 = i2 + i0 ∧ o3 = i3 + i1) := by
        constructor
        · rintro ⟨hrest, h3⟩
          exact ⟨Prod.ext (hrest 0 (by decide)) (hrest 1 (by decide)), hrest 2 (by decide), h3⟩
        · rintro ⟨hpair, h2, h3⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨fun u hu => ?_, h3⟩
          fin_cases u <;> (try exact (hu rfl).elim) <;> first | rfl | exact h2
      unfold fineParityCoupling; dsimp only
      by_cases hcond : (o0, o1) = (i0, i1) ∧ o2 = i2 + i0 ∧ o3 = i3 + i1
      · obtain ⟨hr, h3⟩ := hiff.mpr hcond
        rw [if_pos hr, if_pos h3, if_pos hcond]
      · rw [if_neg hcond]
        by_cases hr : ∀ u : Fin 4, u ≠ 3 → fineFin4Equiv.symm ((o0, o1), (o2, o3)) u = mid u
        · have h3 : fineFin4Equiv.symm ((o0, o1), (o2, o3)) 3 ≠ mid 3 + mid 1 :=
            fun h3 => hcond (hiff.mp ⟨hr, h3⟩)
          rw [if_pos hr, if_neg h3]
        · rw [if_neg hr]
    · intro k _ hk
      rw [hcx_eval (0 : Fin 4) 2]
      by_cases hr : ∀ u : Fin 4, u ≠ 2 → k u = fineFin4Equiv.symm ((i0, i1), (i2, i3)) u
      · have hne2 : k 2 ≠ fineFin4Equiv.symm ((i0, i1), (i2, i3)) 2 +
            fineFin4Equiv.symm ((i0, i1), (i2, i3)) 0 := by
          intro h2; apply hk; funext u
          fin_cases u
          · exact hr 0 (by decide)
          · exact hr 1 (by decide)
          · exact h2
          · exact hr 3 (by decide)
        rw [if_pos hr, if_neg hne2, mul_zero]
      · rw [if_neg hr, mul_zero]
    · simp
  have hbasis_word :
      (nativeListMatrix fineBasisChangeWord).submatrix fineFin2Equiv.symm fineFin2Equiv.symm =
        OneGate.h.matrix ⊗ₖ OneGate.h.matrix := by
    ext ⟨o0, o1⟩ ⟨i0, i1⟩
    rw [Matrix.submatrix_apply,
      show fineBasisChangeWord = [.single .h 0] ++ [.single .h 1] from rfl,
      native_list_append]
    have h0 : nativeListMatrix [.single .h (0 : Fin 2)] = singleLift (0 : Fin 2) OneGate.h.matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, embedSingle]
    have h1 : nativeListMatrix [.single .h (1 : Fin 2)] = singleLift (1 : Fin 2) OneGate.h.matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, embedSingle]
    rw [h0, h1, Matrix.mul_apply, Fintype.sum_equiv fineFin2Equiv _ (fun p : Qubit × Qubit =>
      singleLift (1 : Fin 2) OneGate.h.matrix (fineFin2Equiv.symm (o0, o1)) (fineFin2Equiv.symm p) *
        singleLift (0 : Fin 2) OneGate.h.matrix (fineFin2Equiv.symm p) (fineFin2Equiv.symm (i0, i1)))
      (fun f => by simp)]
    simp_rw [hsingleLift_eval]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.forall_fin_two, Matrix.kronecker_apply]
    fin_cases o0 <;> fin_cases o1 <;> fin_cases i0 <;> fin_cases i1 <;>
      simp [fineFin2Equiv, OneGate.matrix, SingleClifford.matrix]
  refine ⟨hbank, hkraus, hcomp, hyes, hideal, ?_,
    hbank_word, hcoup_word, hbasis_word, by decide, by decide, by decide, by decide⟩
  intro R _ _ ρ V E
  dsimp only [V, E]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, hideal, Matrix.one_kronecker_one, Matrix.one_mul, ρ.trace_one]

/-! ## Section 5: Smooth Bump Drive Cap `16π G / Δτ`, Early-Slot Reservation, CQ Header Bills & K9 Budget -/

/-- Standard smooth bump `b(x) = exp(-1/(x(1-x)))` on `(0, 1)`, zero outside. -/
def receiverBump (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then Real.exp (-1 / (x * (1 - x))) else 0

/-- Fixed-program CQ header gate cap `G_prog = 2^b (100 G + 200 (b + 1))`. -/
def fixedProgramGateCap (G b : ℕ) : ℕ :=
  2 ^ b * (100 * G + 200 * (b + 1))

/-- Fixed-program CQ header fresh-ancilla cap `a_prog = 3 h + 2 b + 32`. -/
def fixedProgramAncillaCap (h b : ℕ) : ℕ :=
  3 * h + 2 * b + 32

/-- **Pillar 5 (Smooth Bump Drive Cap, Early-Slot Reservation, Admitted Pool Cardinality & K9 Budget):**
Kernel-verified lift of `check_drive_budget` (`scripts/check_selected_receiver_controls.py`) together
with the receiver chronology, drive-rate scaling, actual finite-type alphabet and admitted-word-pool
cardinality bounds (`NativeWordSource`), and exact K9 budget propagation (`767/1024` compiled
ideal-operation floor, `383/512 > 7/10` with margin `123/2560`). -/
theorem smooth_bump_drive_and_early_reservation :
    -- (1) Quadratic identity and bump supremum exp(-4) attained at x = 1/2
    (∀ x : ℝ, x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2) ∧
    (∀ x : ℝ, 0 ≤ receiverBump x ∧ receiverBump x ≤ Real.exp (-4)) ∧
    receiverBump (1 / 2) = Real.exp (-4) ∧
    -- (2) Integrability and lower bound ∫_(0,1) b(x) dx ≥ (1/2) exp(-16/3) > 0, and ratio < 8
    IntegrableOn receiverBump (Set.Ioo (0 : ℝ) 1) volume ∧
    (1 / 2 : ℝ) * Real.exp (-16 / 3) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, receiverBump x ∧
    (0 : ℝ) < ∫ x in Set.Ioo (0 : ℝ) 1, receiverBump x ∧
    (∀ x : ℝ, receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t) < 8) ∧
    -- (3) Proper drive norm cap 16π G / Δτ on slots of duration Δτ / G with generator norm ≤ 2π
    (∀ (Δτ : ℝ) (G : ℕ) (A_norm x : ℝ), 0 < Δτ → 1 ≤ G → 0 ≤ A_norm → A_norm ≤ 2 * Real.pi →
      A_norm * (receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t)) / (Δτ / (G : ℝ)) ≤
        16 * Real.pi * (G : ℝ) / Δτ) ∧
    -- (4) Early-slot coordinate reservation M / 2^16 < M / 10000 and positive lapse scaling
    (∀ (M : ℝ) (G_eff a_eff C_old : ℕ) (N_inf N_A : ℝ),
      0 < M → 0 < N_inf → N_inf ≤ N_A →
      let C_all : ℕ := 1 + 10 * (G_eff + a_eff + C_old)
      let δ_t : ℝ := M / ((2 ^ 16 : ℝ) * (C_all : ℝ))
      (C_all : ℝ) * δ_t = M / (2 ^ 16 : ℝ) ∧
      (C_all : ℝ) * δ_t < M / 10000 ∧
      16 * Real.pi / (δ_t * N_A) ≤ 16 * Real.pi / (δ_t * N_inf)) ∧
    -- (5) Exact alphabet identity 3m + m(m-1) = m^2 + 2m and actual finite-type admitted-pool cardinality bound
    (∀ m : ℕ, 1 ≤ m → strictAlphabetSize m = 3 * m + m * (m - 1)) ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W] (G : ℕ), 1 ≤ Fintype.card W →
      Fintype.card (NativeLetter W) = strictAlphabetSize (Fintype.card W) ∧
      Fintype.card (AdmittedNativePool W G) =
        ∑ len : Fin (G + 1), strictAlphabetSize (Fintype.card W) ^ len.val ∧
      Fintype.card (AdmittedNativePool W G) ≤ admittedPoolCardBound (Fintype.card W) G) ∧
    -- (6) Exact K9 error-budget propagation: 1 - 1/4 - 1/1024 - ε_phys ≥ 383/512 > 7/10
    (1 - (1 / 4 : ℝ) - 1 / 1024 = 767 / 1024 ∧
     1 - (1 / 4 : ℝ) - 1 / 1024 - 1 / 1024 = 383 / 512 ∧
     (383 / 512 : ℝ) - 7 / 10 = 123 / 2560 ∧
     (7 / 10 : ℝ) < 383 / 512 ∧
     ∀ ε_phys : ℝ, ε_phys ≤ 1 / 1024 →
       (383 / 512 : ℝ) ≤ 1 - 1 / 4 - 1 / 1024 - ε_phys) := by
  have hquad (x : ℝ) : x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 := by ring
  have hbump_bounds (x : ℝ) : 0 ≤ receiverBump x ∧ receiverBump x ≤ Real.exp (-4) := by
    unfold receiverBump
    split_ifs with hx
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      have hpos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
      have hle : x * (1 - x) ≤ 1 / 4 := by rw [hquad]; nlinarith [sq_nonneg (x - 1 / 2)]
      rw [div_le_iff₀ hpos]
      linarith
    · exact ⟨le_rfl, (Real.exp_pos _).le⟩
  have hbump_half : receiverBump (1 / 2) = Real.exp (-4) := by
    unfold receiverBump; rw [if_pos (by norm_num : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1)]
    congr 1; norm_num
  -- Continuity of receiverBump on Set.Ioo 0 1 ⇒ IntegrableOn on Set.Ioo 0 1 (bounded by exp(-4))
  have hcont_on : ContinuousOn receiverBump (Set.Ioo (0 : ℝ) 1) := by
    have hfun : ContinuousOn (fun x : ℝ => Real.exp (-1 / (x * (1 - x)))) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.rexp (ContinuousOn.div continuousOn_const
        (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) fun x hx => ?_)
      exact (mul_pos hx.1 (by linarith [hx.2])).ne'
    refine hfun.congr fun x hx => ?_
    simp [receiverBump, hx.1, hx.2]
  have hint_Ioo : IntegrableOn receiverBump (Set.Ioo (0 : ℝ) 1) volume := by
    have hmeas : AEStronglyMeasurable receiverBump (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hcont_on.aestronglyMeasurable measurableSet_Ioo
    refine Integrable.mono' (integrableOn_const (C := Real.exp (-4)) (hs := by simp)) hmeas ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hbump_bounds x).1]
    exact (hbump_bounds x).2
  have hsub : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcenter_lb : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), Real.exp (-16 / 3) ≤ receiverBump x := by
    intro x hx
    have hxoo := hsub hx
    unfold receiverBump; rw [if_pos ⟨hxoo.1, hxoo.2⟩]
    apply Real.exp_le_exp.mpr
    have hpos : 0 < x * (1 - x) := mul_pos hxoo.1 (by linarith [hxoo.2])
    have hge : 3 / 16 ≤ x * (1 - x) := by
      rw [hquad]
      have hsq : (x - 1 / 2) ^ 2 ≤ (1 / 4) ^ 2 := by
        have h1 : -(1 / 4 : ℝ) ≤ x - 1 / 2 := by linarith [hx.1]
        have h2 : x - 1 / 2 ≤ 1 / 4 := by linarith [hx.2]
        nlinarith
      linarith
    rw [le_div_iff₀ hpos]; linarith
  have hint_lb : (1 / 2 : ℝ) * Real.exp (-16 / 3) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, receiverBump x := by
    have h1 : ∫ x in Set.Icc (1 / 4 : ℝ) (3 / 4), Real.exp (-16 / 3) ≤
        ∫ x in Set.Icc (1 / 4 : ℝ) (3 / 4), receiverBump x :=
      setIntegral_mono_on (integrableOn_const (hs := by simp)) (hint_Ioo.mono_set hsub)
        measurableSet_Icc hcenter_lb
    have hconst : (∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), Real.exp (-16 / 3)) =
        (1 / 2 : ℝ) * Real.exp (-16 / 3) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
      norm_num
    have h2 : ∫ x in Set.Icc (1 / 4 : ℝ) (3 / 4), receiverBump x ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, receiverBump x :=
      setIntegral_mono_set hint_Ioo (Filter.Eventually.of_forall fun x => (hbump_bounds x).1)
        (Filter.Eventually.of_forall hsub)
    linarith
  have hint_pos : (0 : ℝ) < ∫ x in Set.Ioo (0 : ℝ) 1, receiverBump x :=
    lt_of_lt_of_le (by positivity) hint_lb
  have hratio_lt8 : ∀ x : ℝ, receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t) < 8 := by
    -- e < 2.72 ⇒ e^4 < 64 = 4^3 ⇒ exp(4/3) < 4 ⇒ 2 exp(4/3) < 8
    have he4 : Real.exp 4 < 64 := by
      have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h1 : (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 := by
        gcongr
      have h2 : (272 / 100 : ℝ) ^ 4 < 64 := by norm_num
      exact lt_trans h1 h2
    have he43 : Real.exp (4 / 3) < 4 := by
      have h3 : (Real.exp (4 / 3)) ^ 3 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hge
      push_neg at hge
      have hge3 : (4 : ℝ) ^ 3 ≤ (Real.exp (4 / 3)) ^ 3 := by gcongr
      rw [h3] at hge3; norm_num at hge3; linarith
    intro x
    calc
      receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t)
        ≤ Real.exp (-4) / ((1 / 2 : ℝ) * Real.exp (-16 / 3)) :=
          div_le_div₀ (Real.exp_pos _).le (hbump_bounds x).2 (by positivity) hint_lb
      _ = 2 * Real.exp (4 / 3) := by
          rw [show Real.exp (-4) / ((1 / 2 : ℝ) * Real.exp (-16 / 3)) =
                2 * (Real.exp (-4) / Real.exp (-16 / 3)) by ring, ← Real.exp_sub]
          norm_num
      _ < 8 := by linarith
  refine ⟨hquad, hbump_bounds, hbump_half, hint_Ioo, hint_lb, hint_pos, hratio_lt8, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δτ G A_norm x hΔτ hG hAnn hAle
    have hGR : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
    have hslot : 0 < Δτ / (G : ℝ) := div_pos hΔτ hGR
    have hnum : A_norm * (receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t)) ≤
        (2 * Real.pi) * 8 :=
      mul_le_mul hAle (hratio_lt8 x).le (div_nonneg (hbump_bounds x).1 hint_pos.le) (by linarith [Real.pi_pos])
    calc
      A_norm * (receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t)) / (Δτ / (G : ℝ))
        ≤ ((2 * Real.pi) * 8) / (Δτ / (G : ℝ)) := div_le_div_of_nonneg_right hnum hslot.le
      _ = 16 * Real.pi * (G : ℝ) / Δτ := by field_simp [hΔτ.ne', hGR.ne']; ring
  · intro M G_eff a_eff C_old N_inf N_A hM hNinf hNle C_all δ_t
    have hCall_pos : (0 : ℝ) < (C_all : ℝ) := by dsimp [C_all]; positivity
    have hδ_pos : 0 < δ_t := by dsimp [δ_t]; positivity
    have heq : (C_all : ℝ) * δ_t = M / (2 ^ 16 : ℝ) := by
      dsimp [δ_t]; field_simp [hCall_pos.ne']
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; linarith
    · exact div_le_div_of_nonneg_left (by linarith [Real.pi_pos]) (mul_pos hδ_pos hNinf)
        (mul_le_mul_of_nonneg_left hNle hδ_pos.le)
  · intro m hm
    unfold strictAlphabetSize
    cases m with
    | zero => omega
    | succ k => simp; ring
  · intro W _ _ G hW
    exact admitted_native_pool_card_le G hW
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ε_phys hε => by linarith⟩

/-! ## Master Return Bundle -/

/-- Master return bundling core outputs from all five finite-dimensional / explicit-cap pillars for
`prop:instance` (iii) and `K9`:
1. Explicit Diophantine floor and one-qubit `{H, T}` synthesis cap `L_1(η) = 2^20 Q(η) 2^(8 Q(η))`
   with explicit `{H, T}` letter-membership (`isHTLetter`) (`receiver_ht_diophantine_floor`,
   `explicit_one_qubit_ht_synthesis`),
2. Exact 256-wire (`2 * 126 + 4`) compilation of the 127-qubit calibrated receiver into the finite
   admitted pool `AdmittedNativePool (ReceiverWorkSpace 126) (G_126(1/1024))` (cardinality bounded
   by `admittedPoolCardBound 256 (G_126(1/1024))`), yielding compiled-receiver Bell YES score
   `≥ 767/1024` in the ideal operation model and completed Bell YES score `≥ 383/512 > 7/10` under
   any separate `≤ 1/1024` physical Bell-YES error (`calibrated_receiver_explicit_cap_127`),
3. Occupied-cell `H, S, T, CX` matrix exponentials intertwining the literal native gates
   (`occupied_cell_native_generators_and_exponentials`),
4. Prescribed two-EPR 16-Kraus fine Bell readout completeness, aggregate YES projector `|Φ⁺⟩⟨Φ⁺|`,
   unit ideal diary comparison score (`= 1`), and exact resource counts (`16` records, `4` YES
   records, `4` private pointer qubits / local `Z` reads, `12` native gate calls)
   (`fine_bell_readout_16_kraus_complete`),
5. Smooth bump supremum-to-integral ratio `< 8` (`smooth_bump_drive_and_early_reservation`). -/
theorem receiver_numeric_cap_and_controls_master_return :
    (∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ (-(8 * (m : ℤ) + 7)) ≤ ‖htEigenvalue ^ m - 1‖) ∧
    (∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) {η : ℝ}, 0 < η → η < 1 →
      ∃ (w : List (NativeLetter Unit)) (z : ℂ),
        (∀ g ∈ w, isHTLetter g) ∧
        ‖z‖ = 1 ∧ w.length ≤ receiverL1 η ∧ ‖(bohr_qubit_word w).val - z • U.val‖ < η) ∧
    (Fintype.card (ReceiverWorkSpace 126) = 256 ∧
      Fintype.card (AdmittedNativePool (ReceiverWorkSpace 126) (receiverGateCap 126 (1 / 1024))) ≤
        admittedPoolCardBound 256 (receiverGateCap 126 (1 / 1024)) ∧
      ∀ {L : ℕ} (x : History emissionOrder L),
        ∃ out : List (NativeLetter (ReceiverWorkSpace 126)),
          out.length ≤ receiverGateCap 126 (1 / 1024) ∧
          bohrNativeTCount out ≤ receiverGateCap 126 (1 / 1024) ∧
          (∃ p : AdmittedNativePool (ReceiverWorkSpace 126) (receiverGateCap 126 (1 / 1024)),
            nativeWordMatrix p.2 = nativeListMatrix out) ∧
          (entranceDefect x ≤ 1 / 64 →
            ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Diary × R)),
              (767 / 1024 : ℝ) ≤
                (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                  receiver256Output x out ρ.matrix)).re ∧
              ∀ (σ : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R)),
                |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re -
                  (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                    receiver256Output x out ρ.matrix)).re| ≤ (1 / 1024 : ℝ) →
                (383 / 512 : ℝ) ≤ (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re ∧
                  (7 / 10 : ℝ) < (383 / 512 : ℝ))) ∧
    (NormedSpace.exp ((-Complex.I * (Real.pi * (1 : ℝ) : ℂ)) • occProjH) * occEmbed =
        occEmbed * OneGate.h.matrix ∧
      NormedSpace.exp ((-Complex.I * (Real.pi * ((3 / 2 : ℝ) : ℂ))) • occProjS) * occEmbed =
        occEmbed * OneGate.s.matrix ∧
      NormedSpace.exp ((-Complex.I * (Real.pi * ((7 / 4 : ℝ) : ℂ))) • occProjT) * occEmbed =
        occEmbed * OneGate.t.matrix ∧
      NormedSpace.exp ((-Complex.I * (Real.pi * (1 : ℝ) : ℂ)) • occProjCX) * (occEmbed ⊗ₖ occEmbed) =
        (occEmbed ⊗ₖ occEmbed) * cxMatrix) ∧
    ((∑ ξ : (Qubit × Qubit) × (Qubit × Qubit), (fineBellKraus ξ)ᴴ * fineBellKraus ξ) = 1 ∧
      fineBellYesEffect = bellParityProj 0 0 ∧
      fineIdealDiaryIsometryᴴ * (fineBellYesEffect ⊗ₖ (1 : CMatrix Qubit Qubit)) *
        fineIdealDiaryIsometry = 1 ∧
      Fintype.card ((Qubit × Qubit) × (Qubit × Qubit)) = 16 ∧
      (Finset.univ.filter fun ξ : (Qubit × Qubit) × (Qubit × Qubit) =>
        ξ.1.1 = ξ.1.2 ∧ ξ.2.1 = ξ.2.2).card = 4 ∧
      2 * Fintype.card (Fin 2) = 4 ∧
      2 * fineBankPrepWord.length + 2 * fineParityCouplingWord.length +
        2 * fineBasisChangeWord.length = 12) ∧
    (∀ x : ℝ, receiverBump x / (∫ t in Set.Ioo (0 : ℝ) 1, receiverBump t) < 8) := by
  obtain ⟨hcard, hpool, hrec⟩ := calibrated_receiver_explicit_cap_127
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hUH, hUS, hUT, hUCX⟩ :=
    occupied_cell_native_generators_and_exponentials
  obtain ⟨_, _, hcomp, hyes, hideal, _, _, _, _, hrec16, hyes4, hptr4, hgate12⟩ :=
    fine_bell_readout_16_kraus_complete
  obtain ⟨_, _, _, _, _, _, hratio, _, _, _, _, _⟩ := smooth_bump_drive_and_early_reservation
  refine ⟨fun m hm => (receiver_ht_diophantine_floor m hm).1,
    fun U {η} hη hη1 => explicit_one_qubit_ht_synthesis U hη hη1,
    ⟨hcard, hpool, fun {L} x => ?_⟩, ⟨hUH.2, hUS.2, hUT.2, hUCX.2⟩,
    ⟨hcomp, hyes, hideal, hrec16, hyes4, hptr4, hgate12⟩, hratio⟩
  obtain ⟨out, hlen, hT, hmem, _, hbell⟩ := hrec x
  exact ⟨out, hlen, hT, hmem, fun hx {R} _ _ ρ => hbell hx ρ⟩

#print axioms receiver_ht_diophantine_floor
#print axioms explicit_one_qubit_ht_synthesis
#print axioms receiverWorkSpace_card
#print axioms receiverCleanPrep_isometry
#print axioms explicit_multiqubit_2h_plus_4_synthesis
#print axioms admitted_native_pool_card_le
#print axioms calibrated_receiver_explicit_cap_127
#print axioms idempotent_matrix_exp
#print axioms occupied_cell_native_generators_and_exponentials
#print axioms fine_bell_readout_16_kraus_complete
#print axioms smooth_bump_drive_and_early_reservation
#print axioms receiver_numeric_cap_and_controls_master_return

end SixBirdsBH.Closure.Approximate.ReceiverNumericCap
