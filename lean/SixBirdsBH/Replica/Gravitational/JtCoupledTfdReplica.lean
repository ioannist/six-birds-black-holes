import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SixBirdsBH.Replica.PhysicalCycles
import SixBirdsBH.Replica.PhysicalThermofield
import SixBirdsBH.Replica.SpectralDensity

/-!
# Interacting Two-JT Thermofield Double: Cycle Replica Moments, Own-Partition Sandwich, Nuclear Continuation, and Ordinary Entropy (`prop:replica` (vi))

This module mechanizes the fixed-regulator interacting two-JT thermofield double replica tower,
noncommuting own-partition sandwich, Dyson/exponential complex-cap remainder and multilinear
`m`-overlap (`F_22`) contraction error, nuclear-norm realignment continuation, finite and countable
integer-moment entropy polynomials with Wallis/Beta tail and precision amplification, supplied-law
annealed/quenched `n = 1` derivative equality and Hoeffding gap, and trace-rescaling blindness
split pair (`app_o.tex:667-669`, `app_d.tex:441-445`,
`bridges/replica/gravitational_return/JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json`):

1. **Own-partition nuclear realignment, Dyson/exponential cap remainder, and multilinear `F_22`
   contraction error** (`jt_tfd_nuclear_sqrt_bound`, `jt_tfd_dyson_cap_tail_bound`,
   `jt_tfd_dyson_cap_and_f22_error`, `jt_tfd_noncomm_prod_error`): from `e^{-β w} Z_1 Z_2 ≤ Z_12`
   and realigned nuclear norm `‖R_X‖_1 = ∑ √(Z_12 p_i) ≤ √(Z_1 Z_2) e^{w |z|}`, proves
   `Tr(√ρ_A) = ∑ √p_i ≤ L = e^{(|z|+β/2)w}`; proves the factorial Taylor/Dyson tail, Banach-algebra
   exponential truncation `≤ e^{‖A‖} ‖A‖^{K+1} / (K+1)!`, and complex-cap L2 remainder
   `≤ e^{β w / 2} (w |z|)^{K+1} / (K+1)!` (no real-time exponential multiplier); and proves the
   `(1 + ε)^m - 1` error for general continuous `m`-multilinear operator/overlap contractions
   (covering the 8-overlap `F_22` contraction at `m = 8`) and noncommutative normed-ring products.
2. **Nuclear-controlled entropy ceiling and holomorphic replica continuation**
   (`jt_tfd_entropy_le_two_log_nuclear`, `jt_tfd_countable_replica_moment_hasDerivAt`,
   `jt_tfd_countable_replica_deriv_at_one`): for any finite or countable positive spectral measure
   `p` with `∑ p = 1` and `∑ √p ≤ L` (`1 ≤ L`), proves `P(s) = ∑ p^s` is holomorphic on
   `{s : ℂ | 1/2 < s.re}` with `P(1) = 1`, `-P'(1) = S`, and `0 ≤ S ≤ 2 log L`.
3. **Finite and countable integer-moment entropy polynomial with sharp Wallis/Beta tail and
   precision bill** (`jt_tfd_scalar_entropy_poly_wallis_bound`,
   `jt_tfd_entropy_poly_from_moments_and_tail`,
   `jt_tfd_countable_entropy_poly_from_moments_and_tail`,
   `jt_tfd_entropy_poly_precision_amplification`): proves
   `H_K = ∑_{k=1}^K (1/k) ∑_{j=0}^k (-1)^j C(k, j) P(j + 1)` satisfies
   `0 ≤ S - H_K ≤ L √(π / K)` on both finite AND countable spectral measures (via the exact Wallis
   identity `I_K^2 = 4 W_K / (2K+1) ≤ π/(K+1/2)`) and exact perturbation amplification
   `|H_K(P̃) - H_K(P)| ≤ C_K δ` with `C_K = ∑_{k=1}^K (2^k - 1)/k`.
4. **Supplied-law annealed/quenched `n = 1` derivative equality and Hoeffding gap**
   (`jt_tfd_hoeffding_lemma`, `jt_tfd_supplied_law_annealed_quenched_gap`,
   `jt_tfd_supplied_law_deriv_at_one`): proves the general bounded-variable Hoeffding lemma and
   applies it to any probability law over densities with common nuclear bound `L`, yielding
   `0 ≤ log E[P(n)] - E[log P(n)] ≤ (n - 1)^2 (2 log L)^2 / 8` for all `n > 1` AND proving that
   both annealed and quenched normalized `n = 1` derivatives equal `-E[S]`.
5. **Noncommuting own-partition sandwich, Gram realignment, trace-rescaling blindness split pair,
   and composed finite-matrix physical TFD cycle return**
   (`jt_tfd_coupled_own_partition_sandwich`, `jt_tfd_physical_gram_realignment`,
   `jt_tfd_trace_rescaling_blindness`, `jt_tfd_physical_disk_cycle_entropy_return`):
   proves the two-sided own-partition sandwich `e^{-β w} Z_1 Z_2 ≤ Z_12 ≤ e^{β w} Z_1 Z_2` for
   coupled noncommuting Hermitian `H = H_1 ⊗ I + I ⊗ H_2 + V_12` (`-w I ≤ V_12 ≤ w I`) via trace
   differentiation, proves `Z_12 • ρ_A = R_X * R_Xᴴ`, proves invariance of every normalized TFD
   readout under arbitrary positive trace rescaling `lam > 0` while raw connected-cylinder
   coefficients scale by `c = e^{-2 S_{01}} ≠ 1`, and composes `PhysicalCycles` +
   `PhysicalThermofield` + `SpectralDensity` on ONE coupled two-JT thermal amplitude (with the
   realigned nuclear bound `hnuc` kept as an explicit interface premise; continuum regulated JT
   Schwarzian graded algebras and positive-arc disk-amplitude sewing remain outside this
   finite-matrix theorem).
-/

noncomputable section

open Finset MeasureTheory Matrix Real SixBirdsBH.Replica SixBirdsQGGR
open scoped BigOperators Topology Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica

/-! ### 1. Own-partition nuclear realignment and `m`-overlap product error -/

/-- Nuclear-norm realignment bound for `Tr(√ρ_A)`: given `Z_12 ≥ e^{-β w} Z_1 Z_2` (`Z_1, Z_2 > 0`)
and realigned nuclear norm `∑ √(Z_12 p_i) ≤ √(Z_1 Z_2) e^{w |z|}`, dividing by `√Z_12` yields
`∑ √p_i ≤ L = e^{(|z| + β / 2) w}` with `1 ≤ L`. -/
theorem jt_tfd_nuclear_sqrt_bound
    {I : Type*} [Fintype I] (p : I → ℝ) (_hp : ∀ i, 0 ≤ p i)
    (Z_1 Z_2 Z_12 β w abs_z : ℝ)
    (_hZ1 : 0 < Z_1) (_hZ2 : 0 < Z_2) (hZ12 : 0 < Z_12)
    (hβ : 0 ≤ β) (hw : 0 ≤ w) (hz : 0 ≤ abs_z)
    (hpart : Real.exp (-β * w) * (Z_1 * Z_2) ≤ Z_12)
    (hnuc : (∑ i : I, Real.sqrt (Z_12 * p i)) ≤ Real.sqrt (Z_1 * Z_2) * Real.exp (w * abs_z)) :
    let L := Real.exp ((abs_z + β / 2) * w)
    1 ≤ L ∧ (∑ i : I, Real.sqrt (p i)) ≤ L := by
  dsimp only
  set L := Real.exp ((abs_z + β / 2) * w)
  have hL1 : 1 ≤ L := Real.one_le_exp (mul_nonneg (by linarith) hw)
  have hsqrtZ12 : 0 < Real.sqrt Z_12 := Real.sqrt_pos.mpr hZ12
  have hsum_eq : (∑ i : I, Real.sqrt (Z_12 * p i)) = Real.sqrt Z_12 * ∑ i : I, Real.sqrt (p i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Real.sqrt_mul hZ12.le (p i)
  have hZ12_sqrt_lb : Real.exp (-(β / 2) * w) * Real.sqrt (Z_1 * Z_2) ≤ Real.sqrt Z_12 := by
    have hlhs : Real.exp (-(β / 2) * w) * Real.sqrt (Z_1 * Z_2) =
        Real.sqrt (Real.exp (-β * w) * (Z_1 * Z_2)) := by
      rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half]
      congr 1; congr 1; ring
    rw [hlhs]
    exact Real.sqrt_le_sqrt hpart
  have hratio : Real.sqrt (Z_1 * Z_2) / Real.sqrt Z_12 ≤ Real.exp ((β / 2) * w) := by
    rw [div_le_iff₀ hsqrtZ12]
    have hmul := mul_le_mul_of_nonneg_left hZ12_sqrt_lb (Real.exp_pos ((β / 2) * w)).le
    have hcancel : Real.exp ((β / 2) * w) * (Real.exp (-(β / 2) * w) * Real.sqrt (Z_1 * Z_2)) =
        Real.sqrt (Z_1 * Z_2) := by
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : (β / 2) * w + -(β / 2) * w = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    linarith
  have hsum_le : ∑ i : I, Real.sqrt (p i) ≤ L := by
    rw [hsum_eq] at hnuc
    have h1 : ∑ i : I, Real.sqrt (p i) ≤ (Real.sqrt (Z_1 * Z_2) / Real.sqrt Z_12) * Real.exp (w * abs_z) := by
      rw [mul_comm (Real.sqrt Z_12)] at hnuc
      calc ∑ i : I, Real.sqrt (p i)
          ≤ (Real.sqrt (Z_1 * Z_2) * Real.exp (w * abs_z)) / Real.sqrt Z_12 :=
            (le_div_iff₀ hsqrtZ12).mpr hnuc
        _ = (Real.sqrt (Z_1 * Z_2) / Real.sqrt Z_12) * Real.exp (w * abs_z) := by ring
    calc ∑ i : I, Real.sqrt (p i)
        ≤ Real.exp ((β / 2) * w) * Real.exp (w * abs_z) :=
          h1.trans (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le)
      _ = L := by
          rw [← Real.exp_add]
          dsimp [L]; congr 1; ring
  exact ⟨hL1, hsum_le⟩

/-- Dyson/Taylor complex-cap remainder bounds
(`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:70`):
1. Exact factorial series tail: `∑' n, r^(K+1+n) / (K+1+n)! ≤ e^r * r^(K+1) / (K+1)!` for `r ≥ 0`.
2. Banach-algebra exponential truncation:
   `‖exp A - ∑_{k ≤ K} (k!)⁻¹ • A^k‖ ≤ e^{‖A‖} * ‖A‖^(K+1) / (K+1)!`.
3. No-real-time-exponential-multiplier complex-cap L2 remainder: from the own-partition lower
   bound `e^{-β w} Z_1 Z_2 ≤ Z_12` and any simplex remainder `‖R_K‖ ≤ max(√Z_12, √(Z_1 Z_2)) *
   (w |z|)^(K+1) / (K+1)!`, dividing by `√Z_12` gives
   `‖R_K‖ / √Z_12 ≤ e^{β w / 2} * (w |z|)^(K+1) / (K+1)!` with no `e^{w |t|}` multiplier. -/
theorem jt_tfd_dyson_cap_tail_bound
    {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormOneClass R]
    [SeminormedAddCommGroup E]
    (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (A : R)
    (R_K : E) (Z_1 Z_2 Z_12 β w abs_z : ℝ)
    (_hZ1 : 0 < Z_1) (_hZ2 : 0 < Z_2) (hZ12 : 0 < Z_12)
    (hβ : 0 ≤ β) (hw : 0 ≤ w) (_hz : 0 ≤ abs_z)
    (hpart : Real.exp (-β * w) * (Z_1 * Z_2) ≤ Z_12)
    (hRK : ‖R_K‖ ≤ max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) *
      ((w * abs_z) ^ (K + 1) / ((K + 1).factorial : ℝ))) :
    Summable (fun n : ℕ => r ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)) ∧
    (∑' n : ℕ, r ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)) ≤
      Real.exp r * (r ^ (K + 1) / ((K + 1).factorial : ℝ)) ∧
    ‖NormedSpace.exp A - ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℝ)⁻¹ • A ^ k)‖ ≤
      Real.exp ‖A‖ * (‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) ∧
    ‖R_K‖ / Real.sqrt Z_12 ≤
      Real.exp (β * w / 2) * ((w * abs_z) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
  have hfact_tail : ∀ x : ℝ, 0 ≤ x →
      Summable (fun n : ℕ => x ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)) ∧
      (∑' n : ℕ, x ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)) ≤
        Real.exp x * (x ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
    intro x hx
    have hdom (n : ℕ) : x ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ) ≤
        (x ^ (K + 1) / ((K + 1).factorial : ℝ)) * (x ^ n / (n.factorial : ℝ)) := by
      have hfac_le : ((K + 1).factorial : ℝ) * (n.factorial : ℝ) ≤ ((K + 1 + n).factorial : ℝ) := by
        have hnat : (K + 1).factorial * n.factorial ≤ (K + 1 + n).factorial := by
          have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (K + 1) n)
          have hpos : 1 ≤ Nat.choose (K + 1 + n) (K + 1) :=
            Nat.choose_pos (Nat.le_add_right (K + 1) n)
          have hsub : K + 1 + n - (K + 1) = n := by omega
          rw [hsub] at hchoose
          nlinarith
        exact_mod_cast hnat
      have hf1 : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hf12 : (0 : ℝ) < ((K + 1).factorial : ℝ) * (n.factorial : ℝ) := mul_pos hf1 hf2
      have hpow : x ^ (K + 1 + n) = x ^ (K + 1) * x ^ n := pow_add x (K + 1) n
      rw [hpow]
      calc x ^ (K + 1) * x ^ n / ((K + 1 + n).factorial : ℝ)
          ≤ x ^ (K + 1) * x ^ n / (((K + 1).factorial : ℝ) * (n.factorial : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hx _) (pow_nonneg hx _)) hf12 hfac_le
        _ = (x ^ (K + 1) / ((K + 1).factorial : ℝ)) * (x ^ n / (n.factorial : ℝ)) := by ring
    have hexp_sum : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial x
    have hmaj : Summable (fun n : ℕ =>
        (x ^ (K + 1) / ((K + 1).factorial : ℝ)) * (x ^ n / (n.factorial : ℝ))) :=
      hexp_sum.mul_left _
    have hsum : Summable (fun n : ℕ => x ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hdom hmaj
    have hle : (∑' n : ℕ, x ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)) ≤
        Real.exp x * (x ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
      calc ∑' n : ℕ, x ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ)
          ≤ ∑' n : ℕ, (x ^ (K + 1) / ((K + 1).factorial : ℝ)) * (x ^ n / (n.factorial : ℝ)) :=
            hsum.tsum_le_tsum hdom hmaj
        _ = (x ^ (K + 1) / ((K + 1).factorial : ℝ)) * ∑' n : ℕ, x ^ n / (n.factorial : ℝ) :=
            tsum_mul_left
        _ = Real.exp x * (x ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, mul_comm]
    exact ⟨hsum, hle⟩
  obtain ⟨hr_sum, hr_le⟩ := hfact_tail r hr
  obtain ⟨hA_tail_sum, hA_tail_le⟩ := hfact_tail ‖A‖ (norm_nonneg A)
  have hA_trunc : ‖NormedSpace.exp A - ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℝ)⁻¹ • A ^ k)‖ ≤
      Real.exp ‖A‖ * (‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
    have hseries_sum : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • A ^ k)) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖A‖) fun k => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      cases k with
      | zero => simp
      | succ k' => exact norm_pow_le A (k' + 1)
    have hexp_eq : NormedSpace.exp A = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • A ^ k) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsplit := hseries_sum.sum_add_tsum_nat_add (K + 1)
    have hdiff : NormedSpace.exp A - ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℝ)⁻¹ • A ^ k) =
        ∑' n : ℕ, (((K + 1 + n).factorial : ℝ)⁻¹ • A ^ (K + 1 + n)) := by
      rw [hexp_eq, ← hsplit, add_sub_cancel_left]
      congr 1; ext n; rw [add_comm n (K + 1)]
    rw [hdiff]
    have hnorm_le (n : ℕ) : ‖((K + 1 + n).factorial : ℝ)⁻¹ • A ^ (K + 1 + n)‖ ≤
        ‖A‖ ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (norm_pow_le A (K + 1 + n)) (Nat.cast_nonneg _)
    have htail_norm_sum : Summable (fun n : ℕ => ‖((K + 1 + n).factorial : ℝ)⁻¹ • A ^ (K + 1 + n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hA_tail_sum
    calc ‖∑' n : ℕ, (((K + 1 + n).factorial : ℝ)⁻¹ • A ^ (K + 1 + n))‖
        ≤ ∑' n : ℕ, ‖((K + 1 + n).factorial : ℝ)⁻¹ • A ^ (K + 1 + n)‖ :=
          norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' n : ℕ, ‖A‖ ^ (K + 1 + n) / ((K + 1 + n).factorial : ℝ) :=
          htail_norm_sum.tsum_le_tsum hnorm_le hA_tail_sum
      _ ≤ Real.exp ‖A‖ * (‖A‖ ^ (K + 1) / ((K + 1).factorial : ℝ)) := hA_tail_le
  have hcap : ‖R_K‖ / Real.sqrt Z_12 ≤
      Real.exp (β * w / 2) * ((w * abs_z) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by
    have hsqrtZ12 : 0 < Real.sqrt Z_12 := Real.sqrt_pos.mpr hZ12
    have hmax_le : max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) / Real.sqrt Z_12 ≤
        Real.exp (β * w / 2) := by
      rw [div_le_iff₀ hsqrtZ12]
      refine max_le ?_ ?_
      · have h1 : 1 ≤ Real.exp (β * w / 2) := Real.one_le_exp (by positivity)
        nlinarith
      · have h1 : Z_1 * Z_2 ≤ Real.exp (β * w) * Z_12 := by
          have hmul := mul_le_mul_of_nonneg_left hpart (Real.exp_pos (β * w)).le
          have hcan : Real.exp (β * w) * (Real.exp (-β * w) * (Z_1 * Z_2)) = Z_1 * Z_2 := by
            rw [← mul_assoc, ← Real.exp_add]
            have : β * w + -β * w = 0 := by ring
            rw [this, Real.exp_zero, one_mul]
          linarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at h2
        exact h2
    calc ‖R_K‖ / Real.sqrt Z_12
        ≤ (max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) *
            ((w * abs_z) ^ (K + 1) / ((K + 1).factorial : ℝ))) / Real.sqrt Z_12 :=
          div_le_div_of_nonneg_right hRK hsqrtZ12.le
      _ = (max (Real.sqrt Z_12) (Real.sqrt (Z_1 * Z_2)) / Real.sqrt Z_12) *
            ((w * abs_z) ^ (K + 1) / ((K + 1).factorial : ℝ)) := by ring
      _ ≤ Real.exp (β * w / 2) * ((w * abs_z) ^ (K + 1) / ((K + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hmax_le (by positivity)
  exact ⟨hr_sum, hr_le, hA_trunc, hcap⟩

/-- General `m`-multilinear operator/overlap contraction perturbation bound: for ANY continuous
`m`-multilinear map `M : ContinuousMultilinearMap ℂ (fun _ : Fin m => E) F` (such as an `m`-amplitude
Hilbert-space/operator contraction, specializing at `m = 8` to the 8-overlap `F_22` contraction),
if `‖a k‖ ≤ 1` and `‖b k - a k‖ ≤ ε` (`ε ≥ 0`) for every `k : Fin m`, then
`‖M b - M a‖ ≤ ‖M‖ * ((1 + ε) ^ m - 1)`. -/
theorem jt_tfd_dyson_cap_and_f22_error
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (m : ℕ) (M : ContinuousMultilinearMap ℂ (fun _ : Fin m => E) F)
    (a b : Fin m → E) (ε : ℝ) (_hε : 0 ≤ ε)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hdiff : ∀ k, ‖b k - a k‖ ≤ ε) :
    ‖M b - M a‖ ≤ ‖M‖ * ((1 + ε) ^ m - 1) := by
  let c : ℕ → Fin m → E := fun k i => if i.val < k then b i else a i
  have hc0 : c 0 = a := by ext i; simp [c]
  have hcm : c m = b := by ext i; simp [c, i.isLt]
  have htele : M b - M a = ∑ k ∈ Finset.range m, (M (c (k + 1)) - M (c k)) := by
    rw [Finset.sum_range_sub (fun k => M (c k)) m, hcm, hc0]
  have hb (k : Fin m) : ‖b k‖ ≤ 1 + ε := by
    calc ‖b k‖ = ‖a k + (b k - a k)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a k‖ + ‖b k - a k‖ := norm_add_le _ _
      _ ≤ 1 + ε := add_le_add (ha k) (hdiff k)
  have hstep (k : ℕ) (hk : k < m) :
      ‖M (c (k + 1)) - M (c k)‖ ≤ ‖M‖ * (ε * (1 + ε) ^ k) := by
    let idx : Fin m := ⟨k, hk⟩
    have hupd_succ : c (k + 1) = Function.update (c k) idx (b idx) := by
      ext i
      by_cases hi : i = idx
      · subst hi; simp [c, idx]
      · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        have hlt : (i.val < k + 1) ↔ (i.val < k) := by omega
        simp [c, Function.update_of_ne hi, hlt]
    have hupd_cur : c k = Function.update (c k) idx (a idx) := by
      ext i
      by_cases hi : i = idx
      · subst hi; simp [c, idx]
      · simp [Function.update_of_ne hi]
    have hsub : M (c (k + 1)) - M (c k) = M (Function.update (c k) idx (b idx - a idx)) := by
      rw [M.map_update_sub, ← hupd_succ, ← hupd_cur]
    rw [hsub]
    have hnorm := M.le_opNorm (Function.update (c k) idx (b idx - a idx))
    have hprod : (∏ i : Fin m, ‖Function.update (c k) idx (b idx - a idx) i‖) ≤
        ε * (1 + ε) ^ k := by
      have hcard_lt : (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
        have hbij : (Finset.univ.filter (fun i : Fin m => i.val < k)).card =
            (Finset.range k).card := by
          refine Finset.card_bij (fun (i : Fin m) _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro j hj
            have hj' : j < k := Finset.mem_range.mp hj
            exact ⟨⟨j, lt_trans hj' hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
        simpa using hbij
      have hbound_i (i : Fin m) :
          ‖Function.update (c k) idx (b idx - a idx) i‖ ≤
            if i = idx then ε else if i.val < k then (1 + ε) else 1 := by
        by_cases hi : i = idx
        · subst hi; simp [hdiff idx]
        · rw [if_neg hi, Function.update_of_ne hi]
          dsimp [c]; split_ifs
          · exact hb i
          · exact ha i
      calc ∏ i : Fin m, ‖Function.update (c k) idx (b idx - a idx) i‖
          ≤ ∏ i : Fin m, (if i = idx then ε else if i.val < k then (1 + ε) else 1) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hbound_i i)
        _ = ε * ∏ i ∈ Finset.univ.erase idx, (if i.val < k then (1 + ε) else (1 : ℝ)) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), if_pos rfl]
            congr 1
            exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
        _ = ε * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), (1 + ε) := by
            congr 1
            rw [← Finset.prod_filter]
            refine Finset.prod_congr ?_ (fun _ _ => rfl)
            ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
            constructor
            · intro h; exact h.2
            · intro hlt; refine ⟨?_, hlt⟩; intro heq; subst heq; exact Nat.lt_irrefl k hlt
        _ = ε * (1 + ε) ^ k := by rw [Finset.prod_const, hcard_lt]
    exact hnorm.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg M))
  rw [htele]
  calc ‖∑ k ∈ Finset.range m, (M (c (k + 1)) - M (c k))‖
      ≤ ∑ k ∈ Finset.range m, ‖M (c (k + 1)) - M (c k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m, ‖M‖ * (ε * (1 + ε) ^ k) :=
        Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
    _ = ‖M‖ * ∑ k ∈ Finset.range m, ((1 + ε) ^ (k + 1) - (1 + ε) ^ k) := by
        rw [← Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]; ring
    _ = ‖M‖ * ((1 + ε) ^ m - 1) := by
        rw [Finset.sum_range_sub (fun k => (1 + ε) ^ k) m, pow_zero]

/-- Noncommutative `m`-fold ordered product perturbation bound in any `[NormedRing R] [NormOneClass R]`
(covering matrices and bounded operators in operator norm): if `‖a k‖ ≤ 1` and `‖b k - a k‖ ≤ ε`
for every `k : Fin m`, then `‖(List.ofFn b).prod - (List.ofFn a).prod‖ ≤ (1 + ε)^m - 1`. -/
theorem jt_tfd_noncomm_prod_error
    {R : Type*} [NormedRing R] [NormOneClass R]
    (m : ℕ) (a b : Fin m → R) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ k, ‖a k‖ ≤ 1) (hdiff : ∀ k, ‖b k - a k‖ ≤ ε) :
    ‖(List.ofFn b).prod - (List.ofFn a).prod‖ ≤ (1 + ε) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    set pa := (List.ofFn (fun k : Fin m => a k.succ)).prod
    set pb := (List.ofFn (fun k : Fin m => b k.succ)).prod
    have hsplit : b 0 * pb - a 0 * pa =
        (b 0 - a 0) * (pb - pa) + (b 0 - a 0) * pa + a 0 * (pb - pa) := by noncomm_ring
    rw [hsplit]
    have htail := ih (fun k => a k.succ) (fun k => b k.succ) (fun k => ha k.succ) (fun k => hdiff k.succ)
    have hprod_a : ‖pa‖ ≤ 1 := by
      have hlist : ∀ l : List R, (∀ x ∈ l, ‖x‖ ≤ 1) → ‖l.prod‖ ≤ 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ihx =>
          rw [List.prod_cons]
          have hx : ‖x‖ ≤ 1 := hl x (by simp)
          have hxs : ‖xs.prod‖ ≤ 1 := ihx (fun y hy => hl y (by simp [hy]))
          exact (norm_mul_le x xs.prod).trans (by nlinarith [norm_nonneg x, norm_nonneg xs.prod])
      refine hlist _ fun x hx => ?_
      rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
      exact ha k.succ
    have ht1 : ‖(b 0 - a 0) * (pb - pa)‖ ≤ ε * ((1 + ε) ^ m - 1) :=
      (norm_mul_le _ _).trans (mul_le_mul (hdiff 0) htail (norm_nonneg _) hε)
    have ht2 : ‖(b 0 - a 0) * pa‖ ≤ ε * 1 :=
      (norm_mul_le _ _).trans (mul_le_mul (hdiff 0) hprod_a (norm_nonneg _) hε)
    have ht3 : ‖a 0 * (pb - pa)‖ ≤ 1 * ((1 + ε) ^ m - 1) :=
      (norm_mul_le _ _).trans (mul_le_mul (ha 0) htail (norm_nonneg _) zero_le_one)
    have htri : ‖(b 0 - a 0) * (pb - pa) + (b 0 - a 0) * pa + a 0 * (pb - pa)‖ ≤
        ε * ((1 + ε) ^ m - 1) + ε * 1 + 1 * ((1 + ε) ^ m - 1) :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add ht1 ht2) ht3)
    have halg : ε * ((1 + ε) ^ m - 1) + ε * 1 + 1 * ((1 + ε) ^ m - 1) = (1 + ε) ^ (m + 1) - 1 := by
      rw [pow_succ]; ring
    linarith

/-! ### 2. Nuclear-controlled entropy ceiling & holomorphic continuation on `Re s > 1/2` -/

/-- Elementary scalar inequality: for every `x ∈ [0, 1]` and `L > 0`,
`Real.negMulLog x ≤ 2 * (Real.sqrt x / L - x) + 2 * x * Real.log L`.
Proof: at `x = 0` both sides reduce to `0 ≤ 2 * 0 = 0`; at `x > 0`, use `log u ≤ u - 1` at
`u = 1 / (L * √x)`. Summing over a trace-one measure with `∑ √x ≤ L` gives `S ≤ 2 log L`
immediately for both finite and countable measures! -/
private theorem negMulLog_le_nuclear_linear (x L : ℝ) (hx0 : 0 ≤ x) (hL : 0 < L) :
    Real.negMulLog x ≤ 2 * (Real.sqrt x / L - x) + 2 * x * Real.log L := by
  by_cases hx : x = 0
  · subst hx; simp [Real.negMulLog]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hu_pos : 0 < 1 / (L * Real.sqrt x) := div_pos one_pos (mul_pos hL hsq_pos)
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    have hlog_eq : Real.log (1 / (L * Real.sqrt x)) = -(Real.log L + (1 / 2 : ℝ) * Real.log x) := by
      rw [one_div, Real.log_inv, Real.log_mul hL.ne' hsq_pos.ne', Real.log_sqrt hx_pos.le]
      ring
    rw [hlog_eq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ 2 * x)
    have hcancel : 2 * x * (1 / (L * Real.sqrt x) - 1) = 2 * (Real.sqrt x / L - x) := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp [hL.ne', hsq_pos.ne']
      nlinarith
    have hneg : 2 * x * -(Real.log L + (1 / 2 : ℝ) * Real.log x) =
        Real.negMulLog x - 2 * x * Real.log L := by
      unfold Real.negMulLog; ring
    linarith

/-- Nuclear-controlled entropy ceiling for any finite positive spectral measure:
if `0 ≤ p i`, `∑ p i = 1`, and `∑ √(p i) ≤ L` (`1 ≤ L`), then
`0 ≤ spectralOrdinaryEntropy p ≤ 2 * Real.log L`. -/
theorem jt_tfd_entropy_le_two_log_nuclear
    {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : I, p i = 1) (L : ℝ) (hL : 1 ≤ L)
    (hnuc : ∑ i : I, Real.sqrt (p i) ≤ L) :
    0 ≤ spectralOrdinaryEntropy p ∧ spectralOrdinaryEntropy p ≤ 2 * Real.log L := by
  have hLpos : 0 < L := by linarith
  have hp1 (i : I) : p i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hnn : 0 ≤ spectralOrdinaryEntropy p := by
    unfold spectralOrdinaryEntropy
    refine Finset.sum_nonneg fun i _ => ?_
    simpa only [Real.negMulLog, neg_mul] using Real.negMulLog_nonneg (hp i) (hp1 i)
  have hub : spectralOrdinaryEntropy p ≤ 2 * Real.log L := by
    have hrew : spectralOrdinaryEntropy p = ∑ i : I, Real.negMulLog (p i) := by
      unfold spectralOrdinaryEntropy; exact Finset.sum_congr rfl fun i _ => by simp [Real.negMulLog]
    rw [hrew]
    calc ∑ i : I, Real.negMulLog (p i)
        ≤ ∑ i : I, (2 * (Real.sqrt (p i) / L - p i) + 2 * p i * Real.log L) :=
          Finset.sum_le_sum fun i _ => negMulLog_le_nuclear_linear (p i) L (hp i) hLpos
      _ = 2 * ((∑ i : I, Real.sqrt (p i)) / L - ∑ i : I, p i) +
            2 * (∑ i : I, p i) * Real.log L := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = 2 * ((∑ i : I, Real.sqrt (p i)) / L - 1) + 2 * Real.log L := by rw [hsum, mul_one]
      _ ≤ 2 * Real.log L := by
          have hdiv : (∑ i : I, Real.sqrt (p i)) / L ≤ 1 := (div_le_one hLpos).mpr hnuc
          linarith
  exact ⟨hnn, hub⟩

/-- Complex replica power term `p^s` with `0^s := 0` (so zero eigenvalues contribute zero
identically on `{s : ℂ | 1/2 < s.re}`). -/
def replicaTerm (x : ℝ) (s : ℂ) : ℂ :=
  if x = 0 then 0 else (x : ℂ) ^ s

/-- Complex derivative term `p^s * log p` with `0` at `p = 0`. -/
def replicaDerivTerm (x : ℝ) (s : ℂ) : ℂ :=
  if x = 0 then 0 else (x : ℂ) ^ s * (Real.log x : ℂ)

/-- Countable/infinite-dimensional replica moment function `P(s) = ∑' n, p_n^s`. -/
def countableReplicaFn (p : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, replicaTerm (p n) s

private theorem norm_replicaTerm_le_sqrt (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (s : ℂ) (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖replicaTerm x s‖ ≤ Real.sqrt x := by
  unfold replicaTerm
  split_ifs with h0
  · subst h0; simp
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hs

private theorem norm_replicaDerivTerm_le_sqrt (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs : (1 / 2 : ℝ) + δ ≤ s.re) :
    ‖replicaDerivTerm x s‖ ≤ (1 / δ) * Real.sqrt x := by
  unfold replicaDerivTerm
  split_ifs with h0
  · subst h0; simp
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.norm_real, Real.norm_eq_abs]
    have hlog_np : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx1
    rw [abs_of_nonpos hlog_np]
    have hpow : x ^ s.re ≤ x ^ ((1 / 2 : ℝ) + δ) :=
      Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hs
    have hsplit : x ^ ((1 / 2 : ℝ) + δ) = Real.sqrt x * x ^ δ := by
      rw [Real.rpow_add hx_pos, Real.sqrt_eq_rpow]
    have hcore : x ^ δ * (-Real.log x) ≤ 1 / δ := by
      set y := -δ * Real.log x
      have hy : 0 ≤ y := mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog_np
      have hexp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have hxd : x ^ δ = (Real.exp y)⁻¹ := by
        rw [← Real.exp_neg, Real.rpow_def_of_pos hx_pos]
        congr 1; dsimp [y]; ring
      rw [hxd]
      have hy_le : y ≤ Real.exp y := by linarith
      have hdiv : (Real.exp y)⁻¹ * y ≤ 1 := by
        rw [inv_mul_le_iff₀ (Real.exp_pos y), mul_one]; exact hy_le
      have hrew : (Real.exp y)⁻¹ * (-Real.log x) = ((Real.exp y)⁻¹ * y) / δ := by
        dsimp [y]; field_simp [hδ.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right hdiv hδ.le
    calc x ^ s.re * -Real.log x
        ≤ x ^ ((1 / 2 : ℝ) + δ) * -Real.log x :=
          mul_le_mul_of_nonneg_right hpow (by linarith)
      _ = Real.sqrt x * (x ^ δ * (-Real.log x)) := by rw [hsplit]; ring
      _ ≤ Real.sqrt x * (1 / δ) := mul_le_mul_of_nonneg_left hcore (Real.sqrt_nonneg _)
      _ = (1 / δ) * Real.sqrt x := by ring

/-- Holomorphic replica continuation on `{s : ℂ | 1/2 < s.re}` (`app_d.tex:443-444`):
for ANY countable positive spectral measure `p : ℕ → ℝ` with `0 ≤ p n ≤ 1` and nuclear
summability `Summable (fun n => Real.sqrt (p n))`, the replica moment function
`P(s) = ∑' n, p_n^s` is complex-differentiable at EVERY `s₀ : ℂ` with `1/2 < s₀.re`,
with exact complex derivative `P'(s₀) = ∑' n, p_n^{s₀} log p_n`. -/
theorem jt_tfd_countable_replica_moment_hasDerivAt
    (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (hsqrt : Summable fun n => Real.sqrt (p n))
    (s₀ : ℂ) (hs₀ : (1 / 2 : ℝ) < s₀.re) :
    HasDerivAt (countableReplicaFn p) (∑' n : ℕ, replicaDerivTerm (p n) s₀) s₀ := by
  set r := (s₀.re - 1 / 2) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  have hre_on_ball : ∀ s ∈ Metric.ball s₀ r, (1 / 2 : ℝ) + 2 * r ≤ s.re := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre_diff : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
    have hlt : |s.re - s₀.re| < r := hre_diff.trans_lt hs
    have := (abs_lt.mp hlt).1
    dsimp [r] at *; linarith
  have hu : Summable fun n => (1 / (2 * r)) * Real.sqrt (p n) := hsqrt.mul_left _
  have hg : ∀ n s, s ∈ Metric.ball s₀ r → HasDerivAt (replicaTerm (p n)) (replicaDerivTerm (p n) s) s := by
    intro n s _
    unfold replicaTerm replicaDerivTerm
    by_cases h0 : p n = 0
    · simp only [h0, ↓reduceIte]; exact hasDerivAt_const s (0 : ℂ)
    · simp only [h0, ↓reduceIte]
      have hx_pos : 0 < p n := lt_of_le_of_ne (hp0 n) (Ne.symm h0)
      have hne : (p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hcpow := (hasDerivAt_id s).const_cpow (Or.inl hne)
      rw [← Complex.ofReal_log hx_pos.le] at hcpow
      simpa only [mul_one, id_eq] using hcpow
  have hg' : ∀ n s, s ∈ Metric.ball s₀ r → ‖replicaDerivTerm (p n) s‖ ≤ (1 / (2 * r)) * Real.sqrt (p n) := by
    intro n s hs
    exact norm_replicaDerivTerm_le_sqrt (p n) (hp0 n) (hp1 n) (2 * r) (by linarith) s (hre_on_ball s hs)
  have hg0 : Summable fun n => replicaTerm (p n) s₀ :=
    Summable.of_norm_bounded hsqrt fun n =>
      norm_replicaTerm_le_sqrt (p n) (hp0 n) (hp1 n) s₀ hs₀.le
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball s₀ r).isPreconnected hg hg' (Metric.mem_ball_self hr) hg0 (Metric.mem_ball_self hr)

/-- Ordinary entropy from the replica continuation at `s = 1` (`app_d.tex:443-444`):
for any countable positive spectral measure `p : ℕ → ℝ` with `0 ≤ p n`, `∑' p n = 1`, and
`∑' √(p n) ≤ L` (`1 ≤ L`), `P(1) = 1`, `P'(1) = -(S : ℂ)` where `S = ∑' n, Real.negMulLog (p n)`,
and `0 ≤ S ≤ 2 * Real.log L`. -/
theorem jt_tfd_countable_replica_deriv_at_one
    (p : ℕ → ℝ) (hp0 : ∀ n, 0 ≤ p n)
    (hsum_p : Summable p) (htrace : ∑' n, p n = 1)
    (L : ℝ) (hL : 1 ≤ L)
    (hsqrt : Summable fun n => Real.sqrt (p n)) (hnuc : ∑' n, Real.sqrt (p n) ≤ L) :
    let S := ∑' n : ℕ, Real.negMulLog (p n)
    countableReplicaFn p 1 = 1 ∧
    HasDerivAt (countableReplicaFn p) (-(S : ℂ)) 1 ∧
    0 ≤ S ∧ S ≤ 2 * Real.log L := by
  have hp1 (n : ℕ) : p n ≤ 1 := by
    rw [← htrace]
    exact Summable.le_tsum hsum_p n (fun k _ => hp0 k)
  have hP1 : countableReplicaFn p 1 = 1 := by
    unfold countableReplicaFn replicaTerm
    have hterm : (fun n : ℕ => if p n = 0 then (0 : ℂ) else (p n : ℂ) ^ (1 : ℂ)) =
        fun n => (p n : ℂ) := by
      ext n; split_ifs with h0
      · simp [h0]
      · simp
    rw [hterm, ← Complex.ofReal_tsum, htrace, Complex.ofReal_one]
  have hderiv := jt_tfd_countable_replica_moment_hasDerivAt p hp0 hp1 hsqrt 1 (by norm_num)
  have hderiv_term : (fun n : ℕ => replicaDerivTerm (p n) 1) =
      fun n => (-(Real.negMulLog (p n)) : ℂ) := by
    ext n
    unfold replicaDerivTerm Real.negMulLog
    split_ifs with h0
    · simp [h0]
    · simp only [Complex.cpow_one, Complex.ofReal_neg, Complex.ofReal_mul]; ring
  rw [hderiv_term, tsum_neg, ← Complex.ofReal_tsum] at hderiv
  have hS_summable : Summable fun n => Real.negMulLog (p n) := by
    refine Summable.of_nonneg_of_le (fun n => Real.negMulLog_nonneg (hp0 n) (hp1 n)) (fun n => ?_)
      (hsqrt.mul_left 2)
    have h1 := negMulLog_le_nuclear_linear (p n) 1 (hp0 n) zero_lt_one
    rw [div_one, Real.log_one, mul_zero, add_zero] at h1
    linarith [hp0 n]
  have hS_nn : 0 ≤ ∑' n : ℕ, Real.negMulLog (p n) :=
    tsum_nonneg fun n => Real.negMulLog_nonneg (hp0 n) (hp1 n)
  have hS_ub : (∑' n : ℕ, Real.negMulLog (p n)) ≤ 2 * Real.log L := by
    have hLpos : 0 < L := by linarith
    have hrhs_sum : Summable fun n => 2 * (Real.sqrt (p n) / L - p n) + 2 * p n * Real.log L := by
      have h1 : Summable fun n => Real.sqrt (p n) / L := hsqrt.div_const L
      have h2 : Summable fun n => 2 * (Real.sqrt (p n) / L - p n) := (h1.sub hsum_p).mul_left 2
      have h3 : Summable fun n => 2 * p n * Real.log L := by
        simpa only [mul_assoc] using (hsum_p.mul_right (Real.log L)).mul_left 2
      exact h2.add h3
    have hle := hS_summable.tsum_le_tsum
      (fun n => negMulLog_le_nuclear_linear (p n) L (hp0 n) hLpos) hrhs_sum
    have heval : (∑' n, (2 * (Real.sqrt (p n) / L - p n) + 2 * p n * Real.log L)) =
        2 * ((∑' n, Real.sqrt (p n)) / L - 1) + 2 * Real.log L := by
      have h1 : Summable fun n => Real.sqrt (p n) / L := hsqrt.div_const L
      have h2 : Summable fun n => 2 * (Real.sqrt (p n) / L - p n) := (h1.sub hsum_p).mul_left 2
      have h3 : Summable fun n => 2 * p n * Real.log L := by
        simpa only [mul_assoc] using (hsum_p.mul_right (Real.log L)).mul_left 2
      rw [h2.tsum_add h3, tsum_mul_left, h1.tsum_sub hsum_p, tsum_div_const, htrace]
      have h3eq : (∑' n, 2 * p n * Real.log L) = 2 * (∑' n, p n) * Real.log L := by
        have : (fun n => 2 * p n * Real.log L) = fun n => (2 * Real.log L) * p n := by ext n; ring
        rw [this, tsum_mul_left]; ring
      rw [h3eq, htrace, mul_one]
    rw [heval] at hle
    have hdiv : (∑' n, Real.sqrt (p n)) / L ≤ 1 := (div_le_one hLpos).mpr hnuc
    linarith
  exact ⟨hP1, hderiv, hS_nn, hS_ub⟩

/-! ### 3. Integer-moment entropy polynomial `H_K`, sharp Wallis/Beta tail, and `C_K` precision bill -/

/-- Exact Beta integral `I_K = ∫_0^1 t^K / √(1 - t) dt = 2 ∏_{i < K} (2i + 2)/(2i + 3)`.
Using `Real.Wallis.W_le`, `I_K^2 = 4 W_K / (2K + 1) ≤ 2 π / (2K + 1) ≤ π / K`. -/
private def wallisBetaVal (K : ℕ) : ℝ :=
  2 * ∏ i ∈ Finset.range K, ((2 : ℝ) * i + 2) / (2 * i + 3)

private theorem wallisBetaVal_sq_eq (K : ℕ) :
    wallisBetaVal K ^ 2 = 4 * Real.Wallis.W K / (2 * (K : ℝ) + 1) := by
  induction K with
  | zero =>
    simp [wallisBetaVal, Real.Wallis.W]; norm_num
  | succ K ih =>
    unfold wallisBetaVal at ih ⊢
    rw [Finset.prod_range_succ, Real.Wallis.W_succ]
    have hden1 : (2 : ℝ) * K + 1 ≠ 0 := by positivity
    have hden3 : (2 : ℝ) * K + 3 ≠ 0 := by positivity
    calc (2 * ((∏ i ∈ Finset.range K, ((2 : ℝ) * i + 2) / (2 * i + 3)) *
            ((2 * (K : ℝ) + 2) / (2 * K + 3)))) ^ 2
        = (2 * ∏ i ∈ Finset.range K, ((2 : ℝ) * i + 2) / (2 * i + 3)) ^ 2 *
            ((2 * (K : ℝ) + 2) / (2 * K + 3)) ^ 2 := by ring
      _ = (4 * Real.Wallis.W K / (2 * (K : ℝ) + 1)) *
            ((2 * (K : ℝ) + 2) / (2 * K + 3)) ^ 2 := by rw [ih]
      _ = 4 * (Real.Wallis.W K * ((2 * (K : ℝ) + 2) / (2 * K + 1) * ((2 * K + 2) / (2 * K + 3)))) /
            (2 * ((K + 1 : ℕ) : ℝ) + 1) := by
          push_cast; field_simp [hden1, hden3]; ring

private theorem wallisBetaVal_le_sqrt_pi_div (K : ℕ) (hK : 1 ≤ K) :
    wallisBetaVal K ≤ Real.sqrt (Real.pi / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsq : wallisBetaVal K ^ 2 ≤ Real.pi / (K : ℝ) := by
    rw [wallisBetaVal_sq_eq]
    have hW := Real.Wallis.W_le K
    have hden : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
    calc 4 * Real.Wallis.W K / (2 * (K : ℝ) + 1)
        ≤ 4 * (Real.pi / 2) / (2 * (K : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ = 2 * Real.pi / (2 * (K : ℝ) + 1) := by ring
      _ ≤ 2 * Real.pi / (2 * (K : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = Real.pi / (K : ℝ) := by field_simp [hKpos.ne']
  exact Real.le_sqrt_of_sq_le hsq

private theorem integral_pow_div_sqrt_one_sub_le (K : ℕ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (∫ t in (0 : ℝ)..(1 - x), t ^ K / Real.sqrt (1 - t)) ≤ wallisBetaVal K := by
  -- Evaluate exactly via substitution `t = 1 - u^2` (or direct antiderivative by induction on K)!
  -- By induction on K, we compute the exact closed-form integral on `[0, b]` for any `0 ≤ b < 1`
  -- using integration by parts:
  --   ∫_0^b t^{K+1} / √(1-t) dt = -2 b^{K+1} √(1-b) + ((2K+2)/(2K+3)) ∫_0^b t^K / √(1-t) dt
  -- Wait: check d/dt [-2 t^{K+1} √(1-t)] = -2(K+1) t^K √(1-t) + t^{K+1} / √(1-t)
  --       = -2(K+1) t^K (1-t) / √(1-t) + t^{K+1} / √(1-t)
  --       = -2(K+1) t^K / √(1-t) + (2K+3) t^{K+1} / √(1-t) !!
  -- SO (2K+3) ∫_0^b t^{K+1}/√(1-t) = -2 b^{K+1} √(1-b) + (2K+2) ∫_0^b t^K/√(1-t) ≤ (2K+2) ∫_0^b t^K/√(1-t)!!
  set b := 1 - x
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hint : ∀ n : ℕ, IntervalIntegrable (fun t => t ^ n / Real.sqrt (1 - t)) volume 0 b := by
    intro n
    apply ContinuousOn.intervalIntegrable_of_Icc hb0
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    exact ((continuous_pow n).continuousAt.div
      ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt)
      (Real.sqrt_pos.mpr h1mt).ne').continuousWithinAt
  induction K with
  | zero =>
    unfold wallisBetaVal
    simp only [Finset.prod_range_zero, mul_one, pow_zero]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun s => -2 * Real.sqrt (1 - s)) (1 / Real.sqrt (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hb0] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s)) ((-1) / (2 * Real.sqrt (1 - t))) t :=
        h1.sqrt h1mt.ne'
      have h3 := h2.const_mul (-2 : ℝ)
      convert h3 using 1
      field_simp [(Real.sqrt_pos.mpr h1mt).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint 0)]
    have hsq : 0 ≤ Real.sqrt (1 - b) := Real.sqrt_nonneg _
    simp only [sub_zero, Real.sqrt_one]
    linarith
  | succ K ih =>
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun s => -2 * s ^ (K + 1) * Real.sqrt (1 - s))
          ((2 * (K : ℝ) + 3) * (t ^ (K + 1) / Real.sqrt (1 - t)) -
            (2 * (K : ℝ) + 2) * (t ^ K / Real.sqrt (1 - t))) t := by
      intro t ht
      rw [Set.uIcc_of_le hb0] at ht
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hsq_ne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1mt).ne'
      have h1 : HasDerivAt (fun s : ℝ => -2 * s ^ (K + 1)) (-2 * ((K + 1 : ℕ) * t ^ K)) t :=
        ((hasDerivAt_pow (K + 1) t).const_mul (-2 : ℝ))
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (1 - s)) ((-1) / (2 * Real.sqrt (1 - t))) t :=
        ((hasDerivAt_id t).const_sub 1).sqrt h1mt.ne'
      have hprod := h1.mul h2
      convert hprod using 1
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1mt.le
      push_cast
      field_simp [hsq_ne]
      rw [hsq]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((hint (K + 1)).const_mul _).sub ((hint K).const_mul _))
    rw [intervalIntegral.integral_sub ((hint (K + 1)).const_mul _) ((hint K).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have h0val : -2 * (0 : ℝ) ^ (K + 1) * Real.sqrt (1 - 0) = 0 := by simp
    rw [h0val, sub_zero] at hftc
    have hb_nonpos : -2 * b ^ (K + 1) * Real.sqrt (1 - b) ≤ 0 := by
      have : 0 ≤ 2 * b ^ (K + 1) * Real.sqrt (1 - b) := by positivity
      linarith
    have hden : (0 : ℝ) < 2 * (K : ℝ) + 3 := by positivity
    have hstep : (∫ t in (0 : ℝ)..b, t ^ (K + 1) / Real.sqrt (1 - t)) ≤
        ((2 * (K : ℝ) + 2) / (2 * K + 3)) * (∫ t in (0 : ℝ)..b, t ^ K / Real.sqrt (1 - t)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm _ (2 * (K : ℝ) + 3)]
      linarith
    have hrec : wallisBetaVal (K + 1) = ((2 * (K : ℝ) + 2) / (2 * K + 3)) * wallisBetaVal K := by
      unfold wallisBetaVal
      rw [Finset.prod_range_succ]; ring
    rw [hrec]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Sharp scalar entropy polynomial remainder bound (`app_d.tex:443-444`):
for every `x ∈ [0, 1]` and every `K ≥ 1`,
`0 ≤ Real.negMulLog x - x * (∑ k ∈ Finset.Icc 1 K, (1 - x)^k / k) ≤ √x * √(π / K)`. -/
theorem jt_tfd_scalar_entropy_poly_wallis_bound
    (K : ℕ) (hK : 1 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.negMulLog x - x * (∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)) ∧
    Real.negMulLog x - x * (∑ k ∈ Finset.Icc 1 K, (1 - x) ^ k / (k : ℝ)) ≤
      Real.sqrt x * Real.sqrt (Real.pi / (K : ℝ)) := by
  by_cases hx : x = 0
  · subst hx; simp [Real.negMulLog]
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    set b := 1 - x
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hb1 : b < 1 := by dsimp [b]; linarith
    -- Exact integral identity: -log x - ∑_{k=1}^K (1-x)^k / k = ∫_0^{1-x} t^K / (1 - t) dt
    have htail_eq : -Real.log x - ∑ k ∈ Finset.Icc 1 K, b ^ k / (k : ℝ) =
        ∫ t in (0 : ℝ)..b, t ^ K / (1 - t) := by
      have hint_main : IntervalIntegrable (fun t => t ^ K / (1 - t)) volume 0 b := by
        apply ContinuousOn.intervalIntegrable_of_Icc hb0
        intro t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        exact ((continuous_pow K).continuousAt.div
          (continuous_const.sub continuous_id).continuousAt h1mt.ne').continuousWithinAt
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt (fun s => -Real.log (1 - s) - ∑ k ∈ Finset.Icc 1 K, s ^ k / (k : ℝ))
            (t ^ K / (1 - t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hb0] at ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        have hlog : HasDerivAt (fun s => -Real.log (1 - s)) (1 / (1 - t)) t := by
          have h1 := ((hasDerivAt_id t).const_sub 1).log h1mt.ne'
          simp only [id_eq] at h1
          convert h1.neg using 1; field_simp [h1mt.ne']
        have hsum : HasDerivAt (fun s => ∑ k ∈ Finset.Icc 1 K, s ^ k / (k : ℝ))
            (∑ k ∈ Finset.Icc 1 K, t ^ (k - 1)) t := by
          have hterm : ∀ k ∈ Finset.Icc 1 K,
              HasDerivAt (fun s : ℝ => s ^ k / (k : ℝ)) (t ^ (k - 1)) t := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hp := (hasDerivAt_pow k t).div_const (k : ℝ)
            convert hp using 1
            field_simp [hk0]
          simpa using HasDerivAt.fun_sum hterm
        have hsub := hlog.sub hsum
        convert hsub using 1
        -- 1 / (1 - t) - ∑_{k=1}^K t^{k-1} = t^K / (1 - t)
        have hgeom : (∑ k ∈ Finset.Icc 1 K, t ^ (k - 1)) * (1 - t) = 1 - t ^ K := by
          have hshift : (∑ k ∈ Finset.Icc 1 K, t ^ (k - 1)) = ∑ j ∈ Finset.range K, t ^ j := by
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; dsimp only; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
            · intro a ha b' hb' hab; dsimp only at hab; rw [Finset.mem_Icc] at ha hb'; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
            · intro k _; rfl
          rw [hshift]
          have hg := geom_sum_mul t K
          linarith
        field_simp [h1mt.ne']
        linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_main
      have h0val : -Real.log (1 - (0 : ℝ)) - ∑ k ∈ Finset.Icc 1 K, (0 : ℝ) ^ k / (k : ℝ) = 0 := by
        have hzero : ∑ k ∈ Finset.Icc 1 K, (0 : ℝ) ^ k / (k : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            simp [zero_pow hk0]
        simp [hzero]
      have h1mb : 1 - b = x := by dsimp [b]; ring
      rw [h0val, sub_zero, h1mb] at hftc
      exact hftc.symm
    have hdiff_eq : Real.negMulLog x - x * (∑ k ∈ Finset.Icc 1 K, b ^ k / (k : ℝ)) =
        x * (∫ t in (0 : ℝ)..b, t ^ K / (1 - t)) := by
      rw [← htail_eq]; unfold Real.negMulLog; ring
    rw [hdiff_eq]
    have hnn : 0 ≤ x * (∫ t in (0 : ℝ)..b, t ^ K / (1 - t)) := by
      refine mul_nonneg hx0 (intervalIntegral.integral_nonneg hb0 fun t ht => ?_)
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      exact div_nonneg (pow_nonneg ht.1 K) h1mt.le
    have hub : x * (∫ t in (0 : ℝ)..b, t ^ K / (1 - t)) ≤
        Real.sqrt x * Real.sqrt (Real.pi / (K : ℝ)) := by
      have hint1 : IntervalIntegrable (fun t => t ^ K / (1 - t)) volume 0 b := by
        apply ContinuousOn.intervalIntegrable_of_Icc hb0
        intro t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        exact ((continuous_pow K).continuousAt.div
          (continuous_const.sub continuous_id).continuousAt h1mt.ne').continuousWithinAt
      have hint2 : IntervalIntegrable (fun t => (1 / Real.sqrt x) * (t ^ K / Real.sqrt (1 - t))) volume 0 b := by
        apply IntervalIntegrable.const_mul
        apply ContinuousOn.intervalIntegrable_of_Icc hb0
        intro t ht
        have h1mt : 0 < 1 - t := by linarith [ht.2]
        exact ((continuous_pow K).continuousAt.div
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt)
          (Real.sqrt_pos.mpr h1mt).ne').continuousWithinAt
      have hmono : (∫ t in (0 : ℝ)..b, t ^ K / (1 - t)) ≤
          (1 / Real.sqrt x) * (∫ t in (0 : ℝ)..b, t ^ K / Real.sqrt (1 - t)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hb0 hint1 hint2 fun t ht => ?_
        have h1mt : x ≤ 1 - t := by dsimp [b] at ht; linarith [ht.2]
        have h1mt_pos : 0 < 1 - t := lt_of_lt_of_le hx_pos h1mt
        have hsq_le : Real.sqrt x ≤ Real.sqrt (1 - t) := Real.sqrt_le_sqrt h1mt
        have h1mt_sq : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt h1mt_pos.le
        have hprod : Real.sqrt x * Real.sqrt (1 - t) ≤ 1 - t :=
          (mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg (1 - t))).trans_eq h1mt_sq
        rw [one_div_mul_eq_div, div_div, mul_comm (Real.sqrt (1 - t))]
        exact div_le_div_of_nonneg_left (pow_nonneg ht.1 K)
          (mul_pos (Real.sqrt_pos.mpr hx_pos) (Real.sqrt_pos.mpr h1mt_pos)) hprod
      have hsq_x : x * (1 / Real.sqrt x) = Real.sqrt x := by
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
        field_simp [(Real.sqrt_pos.mpr hx_pos).ne']; linarith
      calc x * (∫ t in (0 : ℝ)..b, t ^ K / (1 - t))
          ≤ x * ((1 / Real.sqrt x) * (∫ t in (0 : ℝ)..b, t ^ K / Real.sqrt (1 - t))) :=
            mul_le_mul_of_nonneg_left hmono hx0
        _ = Real.sqrt x * (∫ t in (0 : ℝ)..b, t ^ K / Real.sqrt (1 - t)) := by
            rw [← mul_assoc, hsq_x]
        _ ≤ Real.sqrt x * wallisBetaVal K :=
            mul_le_mul_of_nonneg_left (integral_pow_div_sqrt_one_sub_le K x hx_pos hx1) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt x * Real.sqrt (Real.pi / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (wallisBetaVal_le_sqrt_pi_div K hK) (Real.sqrt_nonneg _)
    exact ⟨hnn, hub⟩

/-- Integer-moment entropy polynomial `H_K(P) = ∑_{k=1}^K (1/k) ∑_{j=0}^k (-1)^j C(k, j) P(j + 1)`
built purely from integer replica moments `P(1), ..., P(K + 1)`. -/
def integerEntropyPoly (K : ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    (1 / (k : ℝ)) * ∑ j ∈ Finset.range (k + 1), ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * P (j + 1)

/-- Precision amplification factor `C_K = ∑_{k=1}^K (2^k - 1) / k` (`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:68`). -/
def entropyPolyAmplification (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k - 1) / (k : ℝ)

/-- Exact identity and sharp Wallis/Beta tail for `integerEntropyPoly`:
for any finite positive spectral measure `p : I → ℝ` with `0 ≤ p i`, `∑ p i = 1`, and
`∑ √(p i) ≤ L`, `H_K(spectralPowerSum p)` satisfies
`0 ≤ spectralOrdinaryEntropy p - H_K ≤ L * √(π / K)` for every `K ≥ 1`. -/
theorem jt_tfd_entropy_poly_from_moments_and_tail
    {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : I, p i = 1) (L : ℝ) (hnuc : ∑ i : I, Real.sqrt (p i) ≤ L)
    (K : ℕ) (hK : 1 ≤ K) :
    0 ≤ spectralOrdinaryEntropy p - integerEntropyPoly K (spectralPowerSum p) ∧
    spectralOrdinaryEntropy p - integerEntropyPoly K (spectralPowerSum p) ≤
      L * Real.sqrt (Real.pi / (K : ℝ)) := by
  have hp1 (i : I) : p i ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  -- Express integerEntropyPoly in terms of eigenvalues via binomial theorem
  have hpoly_eq : integerEntropyPoly K (spectralPowerSum p) =
      ∑ i : I, p i * (∑ k ∈ Finset.Icc 1 K, (1 - p i) ^ k / (k : ℝ)) := by
    unfold integerEntropyPoly spectralPowerSum
    calc ∑ k ∈ Finset.Icc 1 K,
          (1 / (k : ℝ)) * ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * ∑ i : I, p i ^ (j + 1)
        = ∑ k ∈ Finset.Icc 1 K,
          ∑ i : I, (1 / (k : ℝ)) * (p i * ∑ j ∈ Finset.range (k + 1),
            (-p i) ^ j * 1 ^ (k - j) * (Nat.choose k j : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          have h1 : ∀ j, (1 / (k : ℝ)) * (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * ∑ i : I, p i ^ (j + 1)) =
              ∑ i : I, (1 / (k : ℝ)) * (p i * ((-p i) ^ j * 1 ^ (k - j) * (Nat.choose k j : ℝ))) := by
            intro j
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [one_pow, mul_one, pow_succ', neg_pow]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc 1 K, ∑ i : I, p i * ((1 - p i) ^ k / (k : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
          have hbin := add_pow (-p i) (1 : ℝ) k
          have h1mp : -p i + 1 = 1 - p i := by ring
          rw [h1mp] at hbin
          rw [← hbin]; ring
      _ = ∑ i : I, ∑ k ∈ Finset.Icc 1 K, p i * ((1 - p i) ^ k / (k : ℝ)) := Finset.sum_comm
      _ = ∑ i : I, p i * (∑ k ∈ Finset.Icc 1 K, (1 - p i) ^ k / (k : ℝ)) :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hdiff_eq : spectralOrdinaryEntropy p - integerEntropyPoly K (spectralPowerSum p) =
      ∑ i : I, (Real.negMulLog (p i) - p i * (∑ k ∈ Finset.Icc 1 K, (1 - p i) ^ k / (k : ℝ))) := by
    rw [hpoly_eq, Finset.sum_sub_distrib]
    congr 1; unfold spectralOrdinaryEntropy
    exact Finset.sum_congr rfl fun i _ => by simp [Real.negMulLog]
  rw [hdiff_eq]
  refine ⟨Finset.sum_nonneg fun i _ =>
    (jt_tfd_scalar_entropy_poly_wallis_bound K hK (p i) (hp i) (hp1 i)).1, ?_⟩
  calc ∑ i : I, (Real.negMulLog (p i) - p i * (∑ k ∈ Finset.Icc 1 K, (1 - p i) ^ k / (k : ℝ)))
      ≤ ∑ i : I, Real.sqrt (p i) * Real.sqrt (Real.pi / (K : ℝ)) :=
        Finset.sum_le_sum fun i _ =>
          (jt_tfd_scalar_entropy_poly_wallis_bound K hK (p i) (hp i) (hp1 i)).2
    _ = (∑ i : I, Real.sqrt (p i)) * Real.sqrt (Real.pi / (K : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ L * Real.sqrt (Real.pi / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hnuc (Real.sqrt_nonneg _)

/-- Countable infinite-dimensional version of `jt_tfd_entropy_poly_from_moments_and_tail`:
for any countable positive spectral measure `p : ℕ → ℝ` with `0 ≤ p n`, `∑' p = 1`,
`Summable (√p)`, and `∑' √(p n) ≤ L`, both the ordinary entropy `∑' n, negMulLog (p n)` and
every integer replica moment `P(m) = ∑' n, p n ^ m` (`m ≥ 1`) are summable, and
`0 ≤ (∑' n, negMulLog (p n)) - integerEntropyPoly K (fun m => ∑' n, p n ^ m) ≤ L * √(π / K)`
for every `K ≥ 1`. -/
theorem jt_tfd_countable_entropy_poly_from_moments_and_tail
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hp_sum : Summable p) (hsum1 : ∑' n, p n = 1)
    (hsqrt_sum : Summable (fun n => Real.sqrt (p n)))
    (L : ℝ) (hnuc : ∑' n, Real.sqrt (p n) ≤ L)
    (K : ℕ) (hK : 1 ≤ K) :
    Summable (fun n => Real.negMulLog (p n)) ∧
    (∀ m : ℕ, 1 ≤ m → Summable (fun n => p n ^ m)) ∧
    0 ≤ (∑' n, Real.negMulLog (p n)) - integerEntropyPoly K (fun m => ∑' n, p n ^ m) ∧
    (∑' n, Real.negMulLog (p n)) - integerEntropyPoly K (fun m => ∑' n, p n ^ m) ≤
      L * Real.sqrt (Real.pi / (K : ℝ)) := by
  have hp1 (n : ℕ) : p n ≤ 1 := by
    rw [← hsum1]; exact hp_sum.le_tsum n (fun j _ => hp j)
  have hS_sum : Summable (fun n => Real.negMulLog (p n)) := by
    refine Summable.of_nonneg_of_le (fun n => Real.negMulLog_nonneg (hp n) (hp1 n))
      (fun n => ?_) (hsqrt_sum.mul_left 2)
    have h1 := negMulLog_le_nuclear_linear (p n) 1 (hp n) zero_lt_one
    rw [div_one, Real.log_one, mul_zero, add_zero] at h1
    linarith [hp n]
  have hpow_sum : ∀ m : ℕ, 1 ≤ m → Summable (fun n => p n ^ m) := by
    intro m hm
    refine Summable.of_nonneg_of_le (fun n => pow_nonneg (hp n) m) (fun n => ?_) hp_sum
    have h1 : p n ^ m ≤ p n ^ 1 := pow_le_pow_of_le_one (hp n) (hp1 n) hm
    simpa using h1
  let g (n : ℕ) : ℝ := p n * ∑ k ∈ Finset.Icc 1 K, (1 - p n) ^ k / (k : ℝ)
  have hg_nn (n : ℕ) : 0 ≤ g n := by
    refine mul_nonneg (hp n) (Finset.sum_nonneg fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1mp : 0 ≤ 1 - p n := sub_nonneg.mpr (hp1 n)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (pow_nonneg h1mp k) hk_pos.le
  have hg_le (n : ℕ) : g n ≤ Real.negMulLog (p n) := by
    linarith [(jt_tfd_scalar_entropy_poly_wallis_bound K hK (p n) (hp n) (hp1 n)).1]
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn hg_le hS_sum
  have hpoly_eq : integerEntropyPoly K (fun m => ∑' n, p n ^ m) = ∑' n, g n := by
    unfold integerEntropyPoly
    have hstep1 (k : ℕ) :
        (1 / (k : ℝ)) * ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (∑' n, p n ^ (j + 1)) =
        ∑' n, p n * ((1 - p n) ^ k / (k : ℝ)) := by
      have hterm_sum (j : ℕ) :
          Summable (fun n => (((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * p n ^ (j + 1))) :=
        (hpow_sum (j + 1) (by omega)).mul_left _
      have hinner :
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (∑' n, p n ^ (j + 1)) =
          ∑' n, p n * (1 - p n) ^ k := by
        calc ∑ j ∈ Finset.range (k + 1),
              ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (∑' n, p n ^ (j + 1))
            = ∑ j ∈ Finset.range (k + 1),
              ∑' n, ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * p n ^ (j + 1) :=
              Finset.sum_congr rfl fun j _ => tsum_mul_left.symm
          _ = ∑' n, ∑ j ∈ Finset.range (k + 1),
              ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * p n ^ (j + 1) :=
              (Summable.tsum_finsetSum fun j _ => hterm_sum j).symm
          _ = ∑' n, p n * (1 - p n) ^ k := by
              congr 1; ext n
              have hbin := add_pow (-p n) (1 : ℝ) k
              have h1mp : -p n + 1 = 1 - p n := by ring
              rw [h1mp] at hbin
              rw [hbin, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [one_pow, mul_one, pow_succ', neg_pow]; ring
      rw [hinner, ← tsum_mul_left]
      congr 1; ext n; ring
    have hgk_sum (k : ℕ) : Summable (fun n => p n * ((1 - p n) ^ k / (k : ℝ))) := by
      by_cases hk : k = 0
      · subst hk; simp
      · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hp_sum
        · exact mul_nonneg (hp n) (div_nonneg (pow_nonneg (sub_nonneg.mpr (hp1 n)) k) (Nat.cast_nonneg k))
        · have h1 : (1 - p n) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (hp1 n)) (by linarith [hp n])
          have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
          have h3 : (1 - p n) ^ k / (k : ℝ) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          nlinarith [hp n]
    calc ∑ k ∈ Finset.Icc 1 K,
          (1 / (k : ℝ)) * ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (∑' n, p n ^ (j + 1))
        = ∑ k ∈ Finset.Icc 1 K, ∑' n, p n * ((1 - p n) ^ k / (k : ℝ)) :=
          Finset.sum_congr rfl fun k _ => hstep1 k
      _ = ∑' n, ∑ k ∈ Finset.Icc 1 K, p n * ((1 - p n) ^ k / (k : ℝ)) :=
          (Summable.tsum_finsetSum fun k _ => hgk_sum k).symm
      _ = ∑' n, g n := by
          congr 1; ext n; dsimp [g]; rw [Finset.mul_sum]
  have hdiff_eq :
      (∑' n, Real.negMulLog (p n)) - integerEntropyPoly K (fun m => ∑' n, p n ^ m) =
      ∑' n, (Real.negMulLog (p n) - g n) := by
    rw [hpoly_eq, ← hS_sum.tsum_sub hg_sum]
  rw [hdiff_eq]
  have hdiff_sum : Summable (fun n => Real.negMulLog (p n) - g n) := hS_sum.sub hg_sum
  have hnn : 0 ≤ ∑' n, (Real.negMulLog (p n) - g n) :=
    tsum_nonneg fun n => (jt_tfd_scalar_entropy_poly_wallis_bound K hK (p n) (hp n) (hp1 n)).1
  have hub : ∑' n, (Real.negMulLog (p n) - g n) ≤ L * Real.sqrt (Real.pi / (K : ℝ)) := by
    calc ∑' n, (Real.negMulLog (p n) - g n)
        ≤ ∑' n, Real.sqrt (p n) * Real.sqrt (Real.pi / (K : ℝ)) :=
          hdiff_sum.tsum_le_tsum
            (fun n => (jt_tfd_scalar_entropy_poly_wallis_bound K hK (p n) (hp n) (hp1 n)).2)
            (hsqrt_sum.mul_right _)
      _ = (∑' n, Real.sqrt (p n)) * Real.sqrt (Real.pi / (K : ℝ)) := tsum_mul_right
      _ ≤ L * Real.sqrt (Real.pi / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hnuc (Real.sqrt_nonneg _)
  exact ⟨hS_sum, hpow_sum, hnn, hub⟩

/-- Exact perturbation amplification of `integerEntropyPoly` under approximate replica moments
(`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:68`):
if `P_approx 1 = P 1` (normalization exact) and `|P_approx (j + 1) - P (j + 1)| ≤ δ` for all
`1 ≤ j ≤ K`, then `|H_K(P_approx) - H_K(P)| ≤ C_K * δ` where `C_K = ∑_{k=1}^K (2^k - 1) / k`. -/
theorem jt_tfd_entropy_poly_precision_amplification
    (K : ℕ) (P P_approx : ℕ → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (h1 : P_approx 1 = P 1)
    (herr : ∀ j, 1 ≤ j → j ≤ K → |P_approx (j + 1) - P (j + 1)| ≤ δ) :
    |integerEntropyPoly K P_approx - integerEntropyPoly K P| ≤
      entropyPolyAmplification K * δ := by
  unfold integerEntropyPoly entropyPolyAmplification
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hk_pos), ← Finset.sum_sub_distrib]
  have hinner : |∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * P_approx (j + 1) -
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * P (j + 1))| ≤ ((2 : ℝ) ^ k - 1) * δ := by
    have hsplit : ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * P_approx (j + 1) -
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * P (j + 1)) =
        ∑ j ∈ Finset.Icc 1 k,
          ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (P_approx (j + 1) - P (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, zero_add, h1, sub_self, add_zero]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; dsimp only; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro j _; ring
    rw [hsplit]
    calc |∑ j ∈ Finset.Icc 1 k, ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (P_approx (j + 1) - P (j + 1))|
        ≤ ∑ j ∈ Finset.Icc 1 k,
            |((-1 : ℝ) ^ j * (Nat.choose k j : ℝ)) * (P_approx (j + 1) - P (j + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ) * δ := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
          exact mul_le_mul_of_nonneg_left (herr j hj1 (hjk.trans hkK)) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ)) * δ := (Finset.sum_mul _ _ _).symm
      _ = ((2 : ℝ) ^ k - 1) * δ := by
          congr 1
          have hbin : ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) = (2 : ℝ) ^ k := by
            have := Nat.sum_range_choose k
            exact_mod_cast this
          rw [Finset.sum_range_succ'] at hbin
          simp only [Nat.choose_zero_right, Nat.cast_one] at hbin
          have hshift : (∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ)) =
              ∑ j ∈ Finset.range k, (Nat.choose k (j + 1) : ℝ) := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; dsimp only; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb hab; dsimp only at hab; rw [Finset.mem_Icc] at ha hb; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
            · intro j hj; dsimp only; rw [Finset.mem_Icc] at hj
              have hjj : j - 1 + 1 = j := by omega
              rw [hjj]
          linarith
  calc (1 / (k : ℝ)) * |∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * P_approx (j + 1) -
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * P (j + 1))|
      ≤ (1 / (k : ℝ)) * (((2 : ℝ) ^ k - 1) * δ) :=
        mul_le_mul_of_nonneg_left hinner (one_div_pos.mpr hk_pos).le
    _ = ((2 : ℝ) ^ k - 1) / (k : ℝ) * δ := by ring

/-! ### 4. General Hoeffding lemma and supplied-law annealed/quenched gap -/

/-- Exact scalar Hoeffding MGF exponent bound: for every `p ∈ [0, 1]` and every `u ∈ ℝ`,
`-p * u + Real.log (1 - p + p * Real.exp u) ≤ u ^ 2 / 8`. -/
private theorem hoeffding_scalar_log_bound (p u : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -p * u + Real.log (1 - p + p * Real.exp u) ≤ u ^ 2 / 8 := by
  let g : ℝ → ℝ := fun s => 1 - p + p * Real.exp s
  have hg_pos : ∀ s : ℝ, 0 < g s := by
    intro s
    dsimp [g]
    by_cases h : p = 0
    · subst h; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h)
      have : 0 < p * Real.exp s := mul_pos hp_pos (Real.exp_pos s)
      linarith
  let φ : ℝ → ℝ := fun s => -p * s + Real.log (g s)
  let φ' : ℝ → ℝ := fun s => -p + (p * Real.exp s) / g s
  let φ'' : ℝ → ℝ := fun s => ((p * Real.exp s) / g s) * (1 - (p * Real.exp s) / g s)
  have hd1 : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have h1 : HasDerivAt (fun x => -p * x) (-p) s := by
      simpa using (hasDerivAt_id s).const_mul (-p)
    have hg_d : HasDerivAt g (p * Real.exp s) s := by
      have := (Real.hasDerivAt_exp s).const_mul p
      simpa [g] using this.const_add (1 - p)
    exact h1.add (hg_d.log (hg_pos s).ne')
  have hd2 : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := by
    intro s
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    have hg_d : HasDerivAt g (p * Real.exp s) s := by
      have := (Real.hasDerivAt_exp s).const_mul p
      simpa [g] using this.const_add (1 - p)
    have hdiv := hnum.div hg_d (hg_pos s).ne'
    have hadd := hdiv.const_add (-p)
    convert hadd using 1
    dsimp [φ'']
    field_simp [(hg_pos s).ne']
  have hφ''_le : ∀ s : ℝ, φ'' s ≤ 1 / 4 := by
    intro s
    set q := (p * Real.exp s) / g s
    have hq_sq : 0 ≤ (q - 1 / 2) ^ 2 := sq_nonneg _
    dsimp [φ'']; change q * (1 - q) ≤ 1 / 4; linarith
  -- Compare ψ(s) := s^2 / 8 - φ(s): ψ(0) = 0, ψ'(0) = 0, ψ''(s) = 1/4 - φ''(s) ≥ 0
  let ψ : ℝ → ℝ := fun s => s ^ 2 / 8 - φ s
  let ψ' : ℝ → ℝ := fun s => s / 4 - φ' s
  have hψ1 : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := by
    intro s
    have hp2 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (s / 4) s := by
      have := (hasDerivAt_pow 2 s).div_const (8 : ℝ)
      convert this using 1; ring
    exact hp2.sub (hd1 s)
  have hψ2 : ∀ s : ℝ, HasDerivAt ψ' (1 / 4 - φ'' s) s := by
    intro s
    have hl : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) s := by
      simpa using (hasDerivAt_id s).div_const (4 : ℝ)
    exact hl.sub (hd2 s)
  have hψ'_mono : Monotone ψ' := by
    exact monotone_of_deriv_nonneg (fun s => (hψ2 s).differentiableAt)
      (fun s => by rw [(hψ2 s).deriv]; linarith [hφ''_le s])
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ, g]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', φ', g]
  have hψ_nn : 0 ≤ ψ u := by
    rcases le_or_gt 0 u with hu | hu
    · have hmono : MonotoneOn ψ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hψ1 s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Ici] at hs
            rw [(hψ1 s).deriv, ← hψ'0]
            exact hψ'_mono hs.le)
      rw [← hψ0]
      exact hmono (Set.self_mem_Ici) hu hu
    · have hanti : AntitoneOn ψ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ => (hψ1 s).continuousAt.continuousWithinAt)
          (fun s _ => (hψ1 s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [interior_Iic] at hs
            rw [(hψ1 s).deriv, ← hψ'0]
            exact hψ'_mono hs.le)
      rw [← hψ0]
      exact hanti hu.le (Set.self_mem_Iic) hu.le
  dsimp [ψ, φ, g] at hψ_nn
  linarith

/-- General Hoeffding lemma on any probability space:
if `a ≤ X ω ≤ b` for all `ω` with `X` and `exp(t X)` integrable, then for every `t : ℝ`,
`0 ≤ Real.log (∫ ω, Real.exp (t * X ω) ∂μ) - t * (∫ ω, X ω ∂μ) ≤ t ^ 2 * (b - a) ^ 2 / 8`. -/
theorem jt_tfd_hoeffding_lemma
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (a b t : ℝ) (hab : a ≤ b)
    (hX_bnd : ∀ ω, a ≤ X ω ∧ X ω ≤ b)
    (hX_int : Integrable X μ)
    (hexp_int : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    0 ≤ Real.log (∫ ω, Real.exp (t * X ω) ∂μ) - t * (∫ ω, X ω ∂μ) ∧
    Real.log (∫ ω, Real.exp (t * X ω) ∂μ) - t * (∫ ω, X ω ∂μ) ≤
      t ^ 2 * (b - a) ^ 2 / 8 := by
  set m := ∫ ω, X ω ∂μ
  have hm_lb : a ≤ m := by
    have h := integral_mono (integrable_const a) hX_int (fun ω => (hX_bnd ω).1)
    rw [integral_const] at h
    simpa only [probReal_univ, smul_eq_mul, one_mul] using h
  have hm_ub : m ≤ b := by
    have h := integral_mono hX_int (integrable_const b) (fun ω => (hX_bnd ω).2)
    rw [integral_const] at h
    simpa only [probReal_univ, smul_eq_mul, one_mul] using h
  have hshift_int : Integrable (fun ω => Real.exp (t * (X ω - m))) μ := by
    have hrew : (fun ω => Real.exp (t * (X ω - m))) =
        fun ω => Real.exp (-t * m) * Real.exp (t * X ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; exact hexp_int.const_mul _
  have hshift_eq : ∫ ω, Real.exp (t * (X ω - m)) ∂μ =
      Real.exp (-t * m) * ∫ ω, Real.exp (t * X ω) ∂μ := by
    have hrew : (fun ω => Real.exp (t * (X ω - m))) =
        fun ω => Real.exp (-t * m) * Real.exp (t * X ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rw [hrew, integral_const_mul]
  -- Lower bound: 1 ≤ ∫ exp(t (X - m)) via 1 + t (X - m) ≤ exp(t (X - m))
  have hlb_one : 1 ≤ ∫ ω, Real.exp (t * (X ω - m)) ∂μ := by
    have hsub : Integrable (fun ω => X ω - m) μ := hX_int.sub (integrable_const m)
    have hmul : Integrable (fun ω => t * (X ω - m)) μ := hsub.const_mul t
    have hlin_int : Integrable (fun ω => 1 + t * (X ω - m)) μ := (integrable_const 1).add hmul
    have hmono := integral_mono hlin_int hshift_int fun ω => by linarith [Real.add_one_le_exp (t * (X ω - m))]
    rw [integral_add (integrable_const 1) hmul,
      integral_const, integral_const_mul, integral_sub hX_int (integrable_const m), integral_const] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    change 1 + t * (m - m) ≤ ∫ ω, Real.exp (t * (X ω - m)) ∂μ at hmono
    linarith
  have hexp_pos : 0 < ∫ ω, Real.exp (t * X ω) ∂μ := by
    have h1 : 0 < Real.exp (-t * m) * ∫ ω, Real.exp (t * X ω) ∂μ := by linarith
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have hlog_eq : Real.log (∫ ω, Real.exp (t * X ω) ∂μ) - t * m =
      Real.log (∫ ω, Real.exp (t * (X ω - m)) ∂μ) := by
    rw [hshift_eq, Real.log_mul (Real.exp_pos _).ne' hexp_pos.ne', Real.log_exp]; ring
  rw [hlog_eq]
  refine ⟨Real.log_nonneg hlb_one, ?_⟩
  by_cases heq : a = b
  · have hX_const : ∀ ω, X ω = m := fun ω => by linarith [(hX_bnd ω).1, (hX_bnd ω).2]
    have hint1 : ∫ ω, Real.exp (t * (X ω - m)) ∂μ = 1 := by
      have : (fun ω => Real.exp (t * (X ω - m))) = fun _ => (1 : ℝ) := by
        ext ω; rw [hX_const ω, sub_self, mul_zero, Real.exp_zero]
      rw [this, integral_const]; simp [probReal_univ]
    rw [hint1, Real.log_one]; positivity
  · have hh : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
    set h := b - a
    set p := (m - a) / h
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hh.le
    have hp1 : p ≤ 1 := (div_le_one hh).mpr (by linarith)
    -- Convexity of exp on [a - m, b - m]:
    have hconv_pw : ∀ ω, Real.exp (t * (X ω - m)) ≤
        ((b - X ω) / h) * Real.exp (t * (a - m)) + ((X ω - a) / h) * Real.exp (t * (b - m)) := by
      intro ω
      set w₁ := (b - X ω) / h
      set w₂ := (X ω - a) / h
      have hw1 : 0 ≤ w₁ := div_nonneg (by linarith [(hX_bnd ω).2]) hh.le
      have hw2 : 0 ≤ w₂ := div_nonneg (by linarith [(hX_bnd ω).1]) hh.le
      have hne : b - a ≠ 0 := hh.ne'
      have hwsum : w₁ + w₂ = 1 := by dsimp [w₁, w₂, h]; field_simp [hne]; ring
      have hcomb : w₁ * (t * (a - m)) + w₂ * (t * (b - m)) = t * (X ω - m) := by
        dsimp [w₁, w₂, h]; field_simp [hne]; ring
      have hc := convexOn_exp.2 (Set.mem_univ (t * (a - m))) (Set.mem_univ (t * (b - m))) hw1 hw2 hwsum
      simpa only [smul_eq_mul, hcomb] using hc
    have h1_int : Integrable (fun ω => ((b - X ω) / h) * Real.exp (t * (a - m))) μ :=
      (((integrable_const b).sub hX_int).div_const h).mul_const _
    have h2_int : Integrable (fun ω => ((X ω - a) / h) * Real.exp (t * (b - m))) μ :=
      ((hX_int.sub (integrable_const a)).div_const h).mul_const _
    have h12_int : Integrable (fun ω => ((b - X ω) / h) * Real.exp (t * (a - m)) +
        ((X ω - a) / h) * Real.exp (t * (b - m))) μ := h1_int.add h2_int
    have hmono := integral_mono hshift_int h12_int hconv_pw
    rw [integral_add h1_int h2_int, integral_mul_const, integral_mul_const,
      integral_div, integral_div, integral_sub (integrable_const b) hX_int,
      integral_sub hX_int (integrable_const a), integral_const, integral_const] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    have hne : b - a ≠ 0 := hh.ne'
    have h1mp : (b - m) / h = 1 - p := by dsimp [p, h]; field_simp [hne]; ring
    have ha_m : t * (a - m) = -p * (t * h) := by dsimp [p, h]; field_simp [hne]; ring
    have hb_m : t * (b - m) = (1 - p) * (t * h) := by dsimp [p, h]; field_simp [hne]; ring
    have hrhs_eq : (b - m) / h * Real.exp (t * (a - m)) + (m - a) / h * Real.exp (t * (b - m)) =
        Real.exp (-p * (t * h)) * (1 - p + p * Real.exp (t * h)) := by
      rw [h1mp, ha_m, hb_m]
      change (1 - p) * Real.exp (-p * (t * h)) + p * Real.exp ((1 - p) * (t * h)) = _
      have hexp_split : Real.exp ((1 - p) * (t * h)) = Real.exp (-p * (t * h)) * Real.exp (t * h) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]; ring
    rw [hrhs_eq] at hmono
    have hpos_g : 0 < 1 - p + p * Real.exp (t * h) := by
      by_cases h0 : p = 0
      · rw [h0]; norm_num
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
        have : 0 < p * Real.exp (t * h) := mul_pos hp_pos (Real.exp_pos _)
        linarith
    have hlog_le : Real.log (∫ ω, Real.exp (t * (X ω - m)) ∂μ) ≤
        -p * (t * h) + Real.log (1 - p + p * Real.exp (t * h)) := by
      have h1 := Real.log_le_log (by linarith : 0 < ∫ ω, Real.exp (t * (X ω - m)) ∂μ) hmono
      rwa [Real.log_mul (Real.exp_pos _).ne' hpos_g.ne', Real.log_exp] at h1
    exact hlog_le.trans ((hoeffding_scalar_log_bound p (t * h) hp0 hp1).trans_eq (by ring))

/-- Rényi monotonicity bound from nuclear norm: for any finite positive spectral measure `p`
with `∑ p = 1`, `∑ √p ≤ L` (`1 ≤ L`), and any `n > 1`, the order-`n` moment `P_n = ∑ p^n`
satisfies `L^{-2(n-1)} ≤ P_n ≤ 1`, equivalently `0 ≤ -log P_n / (n - 1) ≤ 2 log L`. -/
private theorem renyi_moment_bounds_from_nuclear
    {I : Type*} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : I, p i = 1) (L : ℝ) (hL : 1 ≤ L)
    (hnuc : ∑ i : I, Real.sqrt (p i) ≤ L) (n : ℝ) (hn : 1 < n) :
    let Pn := ∑ i : I, if p i = 0 then 0 else p i ^ n
    0 < Pn ∧ Pn ≤ 1 ∧ 0 ≤ -Real.log Pn / (n - 1) ∧ -Real.log Pn / (n - 1) ≤ 2 * Real.log L := by
  dsimp only
  set Pn := ∑ i : I, if p i = 0 then 0 else p i ^ n
  have hLpos : 0 < L := by linarith
  have hp1 (i : I) : p i ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hPn_le1 : Pn ≤ 1 := by
    rw [← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h0
    · exact hp i
    · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h0)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos (hp1 i) hn.le
  -- Prove L^{-2(n-1)} ≤ Pn via Young / Hölder:
  -- For any x ≥ 0 and t > 0, x = x^{n / (2n-1)} * x^{(n-1) / (2n-1)}
  -- Wait: use convex function f(y) = y^{2n - 1} on [0, ∞) (convex since 2n - 1 > 1) with weights w_i = √p_i / S_half!
  -- Actually simpler! For any x ≥ 0, α = 2n - 1 > 1, β = α / (α - 1) = (2n - 1) / (2(n - 1)):
  -- By Young's inequality: u v ≤ u^α / α + v^β / β with u = x^{n / α} / c and v = c * x^{1 / (2 β)}!
  -- Check exponents: n / α + 1 / (2 β) = n / (2n - 1) + (n - 1) / (2n - 1) = 1!!
  -- Even simpler: pick c = L^{2(n-1) / (2n-1)} > 0, apply α * v^{1/α} ≤ ...
  -- Use `Real.geom_mean_le_arith_mean2_weighted`:
  -- Let a = 1 / (2n - 1) > 0, b = (2n - 2) / (2n - 1) > 0, a + b = 1.
  -- For x > 0: x = (x^n * L^{2(n-1)})^a * (x^{1/2} / L)^b ≤ a * (x^n * L^{2(n-1)}) + b * (x^{1/2} / L)!!
  -- CHECK EXPONENTS: n * a + (1/2) * b = n/(2n-1) + (n-1)/(2n-1) = 1!
  -- CHECK L POWER: 2(n-1) * a - 1 * b = 2(n-1)/(2n-1) - (2n-2)/(2n-1) = 0!!
  -- SUMMING OVER i: 1 = ∑ x_i ≤ a * (Pn * L^{2(n-1)}) + b * ((∑ √x_i) / L) ≤ a * Pn * L^{2(n-1)} + b * 1!
  -- SUBTRACTING b = 1 - a: a ≤ a * Pn * L^{2(n-1)} ⇒ 1 ≤ Pn * L^{2(n-1)} ⇒ L^{-2(n-1)} ≤ Pn!!
  -- ONE-LINE YOUNG'S INEQUALITY PROOF!!
  have h2n1_pos : 0 < 2 * n - 1 := by linarith
  set wa := 1 / (2 * n - 1)
  set wb := (2 * n - 2) / (2 * n - 1)
  have hwa : 0 < wa := by dsimp [wa]; positivity
  have hwb : 0 ≤ wb := by dsimp [wb]; exact div_nonneg (by linarith) h2n1_pos.le
  have hwab : wa + wb = 1 := by dsimp [wa, wb]; field_simp [h2n1_pos.ne']; ring
  have hpt : ∀ i : I, p i ≤ wa * ((if p i = 0 then 0 else p i ^ n) * L ^ (2 * (n - 1))) +
      wb * (Real.sqrt (p i) / L) := by
    intro i
    by_cases h0 : p i = 0
    · simp only [h0, ↓reduceIte, zero_mul, mul_zero, Real.sqrt_zero, zero_div, add_zero, le_refl]
    · simp only [h0, ↓reduceIte]
      have hx : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm h0)
      have hgm := Real.geom_mean_le_arith_mean2_weighted hwa.le hwb
        (mul_nonneg (Real.rpow_nonneg hx.le n) (Real.rpow_nonneg hLpos.le (2 * (n - 1))))
        (div_nonneg (Real.sqrt_nonneg (p i)) hLpos.le) hwab
      have hlhs : (p i ^ n * L ^ (2 * (n - 1))) ^ wa * (Real.sqrt (p i) / L) ^ wb = p i := by
        rw [Real.mul_rpow (Real.rpow_nonneg hx.le n) (Real.rpow_nonneg hLpos.le _),
          Real.div_rpow (Real.sqrt_nonneg _) hLpos.le,
          Real.sqrt_eq_rpow,
          ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hLpos.le]
        have h2ne : 2 * n - 1 ≠ 0 := h2n1_pos.ne'
        have hpx : p i ^ (n * wa) * p i ^ ((1 / 2 : ℝ) * wb) = p i := by
          rw [← Real.rpow_add hx]
          have hexp : n * wa + (1 / 2 : ℝ) * wb = 1 := by
            dsimp [wa, wb]
            have h1 : n * (1 / (2 * n - 1)) + (1 / 2 : ℝ) * ((2 * n - 2) / (2 * n - 1)) =
                (2 * n - 1) / (2 * n - 1) := by ring
            rw [h1, div_self h2ne]
          rw [hexp, Real.rpow_one]
        have hLp : L ^ (2 * (n - 1) * wa) / L ^ wb = 1 := by
          have hexp : 2 * (n - 1) * wa = wb := by
            dsimp [wa, wb]; field_simp [h2ne]
          rw [hexp, div_self (Real.rpow_pos_of_pos hLpos wb).ne']
        calc p i ^ (n * wa) * L ^ (2 * (n - 1) * wa) * (p i ^ ((1 / 2 : ℝ) * wb) / L ^ wb)
            = (p i ^ (n * wa) * p i ^ ((1 / 2 : ℝ) * wb)) * (L ^ (2 * (n - 1) * wa) / L ^ wb) := by ring
          _ = p i * 1 := by rw [hpx, hLp]
          _ = p i := mul_one _
      linarith
  have hsum_le : 1 ≤ wa * (Pn * L ^ (2 * (n - 1))) + wb := by
    calc (1 : ℝ) = ∑ i : I, p i := hsum.symm
      _ ≤ ∑ i : I, (wa * ((if p i = 0 then 0 else p i ^ n) * L ^ (2 * (n - 1))) +
            wb * (Real.sqrt (p i) / L)) := Finset.sum_le_sum fun i _ => hpt i
      _ = wa * (Pn * L ^ (2 * (n - 1))) + wb * ((∑ i : I, Real.sqrt (p i)) / L) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            ← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ wa * (Pn * L ^ (2 * (n - 1))) + wb * 1 := by
          have hdiv : (∑ i : I, Real.sqrt (p i)) / L ≤ 1 := (div_le_one hLpos).mpr hnuc
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv hwb)
      _ = wa * (Pn * L ^ (2 * (n - 1))) + wb := by rw [mul_one]
  have hPnL : 1 ≤ Pn * L ^ (2 * (n - 1)) := by
    have : wa ≤ wa * (Pn * L ^ (2 * (n - 1))) := by linarith
    exact (le_mul_iff_one_le_right hwa).mp this
  have hLpow_pos : 0 < L ^ (2 * (n - 1)) := Real.rpow_pos_of_pos hLpos _
  have hPn_pos : 0 < Pn := pos_of_mul_pos_left (by linarith : 0 < Pn * L ^ (2 * (n - 1))) hLpow_pos.le
  have hnm1 : 0 < n - 1 := by linarith
  have hRn_nn : 0 ≤ -Real.log Pn / (n - 1) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hPn_pos.le hPn_le1)) hnm1.le
  have hRn_ub : -Real.log Pn / (n - 1) ≤ 2 * Real.log L := by
    have hlog := Real.log_le_log zero_lt_one hPnL
    rw [Real.log_one, Real.log_mul hPn_pos.ne' hLpow_pos.ne', Real.log_rpow hLpos] at hlog
    rw [div_le_iff₀ hnm1]
    linarith
  exact ⟨hPn_pos, hPn_le1, hRn_nn, hRn_ub⟩

/-- Supplied-law annealed vs quenched Hoeffding gap (`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:72`):
for any probability measure `μ` over finite positive spectral measures `p ω : I → ℝ` sharing a
common nuclear bound `∑ √(p ω i) ≤ L` (`1 ≤ L`) and any replica order `n > 1`,
`0 ≤ log E[P_ω(n)] - E[log P_ω(n)] ≤ (n - 1)^2 * (2 * log L)^2 / 8`. -/
theorem jt_tfd_supplied_law_annealed_quenched_gap
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → I → ℝ) (L n : ℝ) (hL : 1 ≤ L) (hn : 1 < n)
    (hp : ∀ ω i, 0 ≤ p ω i)
    (hsum : ∀ ω, ∑ i : I, p ω i = 1)
    (hnuc : ∀ ω, ∑ i : I, Real.sqrt (p ω i) ≤ L)
    (hP_int : Integrable (fun ω => ∑ i : I, if p ω i = 0 then 0 else p ω i ^ n) μ)
    (hlog_int : Integrable (fun ω => Real.log (∑ i : I, if p ω i = 0 then 0 else p ω i ^ n)) μ) :
    let P : Ω → ℝ := fun ω => ∑ i : I, if p ω i = 0 then 0 else p ω i ^ n
    0 ≤ Real.log (∫ ω, P ω ∂μ) - (∫ ω, Real.log (P ω) ∂μ) ∧
    Real.log (∫ ω, P ω ∂μ) - (∫ ω, Real.log (P ω) ∂μ) ≤
      (n - 1) ^ 2 * (2 * Real.log L) ^ 2 / 8 := by
  dsimp only
  set P : Ω → ℝ := fun ω => ∑ i : I, if p ω i = 0 then 0 else p ω i ^ n
  have hnm1 : 0 < n - 1 := by linarith
  let R : Ω → ℝ := fun ω => -Real.log (P ω) / (n - 1)
  have hR_bnd : ∀ ω, 0 ≤ R ω ∧ R ω ≤ 2 * Real.log L := fun ω =>
    let h := renyi_moment_bounds_from_nuclear (p ω) (hp ω) (hsum ω) L hL (hnuc ω) n hn
    ⟨h.2.2.1, h.2.2.2⟩
  have hR_int : Integrable R μ := (hlog_int.neg).div_const (n - 1)
  have hexp_eq : (fun ω => Real.exp (-(n - 1) * R ω)) = P := by
    ext ω
    have hpos := (renyi_moment_bounds_from_nuclear (p ω) (hp ω) (hsum ω) L hL (hnuc ω) n hn).1
    have hmul : -(n - 1) * R ω = Real.log (P ω) := by
      dsimp [R]; field_simp [hnm1.ne']
    rw [hmul, Real.exp_log hpos]
  have hlog_eq : -(n - 1) * ∫ ω, R ω ∂μ = ∫ ω, Real.log (P ω) ∂μ := by
    rw [← integral_const_mul]
    congr 1; ext ω; dsimp [R]; field_simp [hnm1.ne']
  have hhoef := jt_tfd_hoeffding_lemma μ R 0 (2 * Real.log L) (-(n - 1))
    (mul_nonneg zero_le_two (Real.log_nonneg hL)) hR_bnd hR_int (by rwa [hexp_eq])
  rw [hexp_eq, hlog_eq, sub_zero, neg_sq] at hhoef
  exact hhoef

/-- Real-order replica moment `P_ω(s) = ∑_i (if p_ω i = 0 then 0 else p_ω i ^ s)` for `s : ℝ`. -/
private def realReplicaMoment {I : Type*} [Fintype I] (p : I → ℝ) (s : ℝ) : ℝ :=
  ∑ i : I, if p i = 0 then 0 else p i ^ s

/-- Supplied-law annealed and quenched `n = 1` derivative equality
(`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:72`):
for any probability measure `μ` over finite positive spectral measures `p ω : I → ℝ` with common
nuclear bound `∑ √(p ω i) ≤ L` (`1 ≤ L`), BOTH the annealed normalized replica function
`s ↦ log E[P_ω(s)]` and the quenched normalized replica function `s ↦ E[log P_ω(s)]` are
differentiable at `s = 1` with common derivative `-E[S(p_ω)]`. -/
theorem jt_tfd_supplied_law_deriv_at_one
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → I → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hp : ∀ ω i, 0 ≤ p ω i)
    (hsum : ∀ ω, ∑ i : I, p ω i = 1)
    (hnuc : ∀ ω, ∑ i : I, Real.sqrt (p ω i) ≤ L)
    (hp_meas : ∀ i, Measurable (fun ω => p ω i)) :
    let P : ℝ → Ω → ℝ := fun s ω => ∑ i : I, if p ω i = 0 then 0 else p ω i ^ s
    HasDerivAt (fun s => Real.log (∫ ω, P s ω ∂μ)) (-(∫ ω, spectralOrdinaryEntropy (p ω) ∂μ)) 1 ∧
    HasDerivAt (fun s => ∫ ω, Real.log (P s ω) ∂μ) (-(∫ ω, spectralOrdinaryEntropy (p ω) ∂μ)) 1 := by
  dsimp only
  let P : ℝ → Ω → ℝ := fun s ω => ∑ i : I, if p ω i = 0 then 0 else p ω i ^ s
  let P' : ℝ → Ω → ℝ := fun s ω => ∑ i : I, if p ω i = 0 then 0 else p ω i ^ s * Real.log (p ω i)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hp1 (ω : Ω) (i : I) : p ω i ≤ 1 := by
    rw [← hsum ω]; exact Finset.single_le_sum (fun j _ => hp ω j) (Finset.mem_univ i)
  have hP1 (ω : Ω) : P 1 ω = 1 := by
    dsimp [P]
    have h1 : ∀ i, (if p ω i = 0 then (0 : ℝ) else p ω i ^ (1 : ℝ)) = p ω i := by
      intro i; split_ifs with h0
      · exact h0.symm
      · exact Real.rpow_one _
    simp_rw [h1]; exact hsum ω
  have hP'1 (ω : Ω) : P' 1 ω = -spectralOrdinaryEntropy (p ω) := by
    dsimp [P']; unfold spectralOrdinaryEntropy
    rw [Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h0
    · simp [h0]
    · rw [Real.rpow_one]
  -- Pointwise derivative of P(·, ω) on ℝ
  have hP_deriv (ω : Ω) (s : ℝ) : HasDerivAt (fun t => P t ω) (P' s ω) s := by
    have hterm : ∀ i ∈ (Finset.univ : Finset I),
        HasDerivAt (fun t => if p ω i = 0 then (0 : ℝ) else p ω i ^ t)
          (if p ω i = 0 then (0 : ℝ) else p ω i ^ s * Real.log (p ω i)) s := by
      intro i _
      by_cases h0 : p ω i = 0
      · simp only [h0, ↓reduceIte]; exact hasDerivAt_const s (0 : ℝ)
      · simp only [h0, ↓reduceIte]
        have hx : 0 < p ω i := lt_of_le_of_ne (hp ω i) (Ne.symm h0)
        have hfn : (fun t : ℝ => p ω i ^ t) = fun t => Real.exp (Real.log (p ω i) * t) := by
          funext t; exact Real.rpow_def_of_pos hx t
        rw [hfn]
        have hd := (Real.hasDerivAt_exp (Real.log (p ω i) * s)).comp s
          ((hasDerivAt_id s).const_mul (Real.log (p ω i)))
        have hval : Real.exp (Real.log (p ω i) * s) * (Real.log (p ω i) * 1) =
            p ω i ^ s * Real.log (p ω i) := by
          rw [← Real.rpow_def_of_pos hx s, mul_one]
        rw [hval] at hd
        exact hd
    simpa [P, P'] using HasDerivAt.fun_sum hterm
  -- Uniform bound on |P'(s, ω)| ≤ 4 * L for s ∈ (3/4, 5/4)
  have hP'_bound (ω : Ω) (s : ℝ) (hs : s ∈ Metric.ball (1 : ℝ) (1 / 4)) :
      ‖P' s ω‖ ≤ 4 * L := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_ge : (3 / 4 : ℝ) ≤ s := by linarith [(abs_lt.mp hs).1]
    rw [Real.norm_eq_abs]
    have hterm (i : I) :
        |if p ω i = 0 then (0 : ℝ) else p ω i ^ s * Real.log (p ω i)| ≤ 4 * Real.sqrt (p ω i) := by
      split_ifs with h0
      · rw [abs_zero]; positivity
      · have hx : 0 < p ω i := lt_of_le_of_ne (hp ω i) (Ne.symm h0)
        have hlog_np : Real.log (p ω i) ≤ 0 := Real.log_nonpos hx.le (hp1 ω i)
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx s), abs_of_nonpos hlog_np]
        have hpow_le : p ω i ^ s ≤ p ω i ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx (hp1 ω i) hs_ge
        have hlog_bound : p ω i ^ (1 / 4 : ℝ) * (-Real.log (p ω i)) ≤ 4 := by
          have hy_pos : 0 < p ω i ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
          have h1 : -Real.log (p ω i ^ (1 / 4 : ℝ)) ≤ (p ω i ^ (1 / 4 : ℝ))⁻¹ := by
            have := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
            rw [Real.log_inv] at this; linarith
          have h2 : Real.log (p ω i ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log (p ω i) :=
            Real.log_rpow hx (1 / 4 : ℝ)
          have h3 : -Real.log (p ω i) ≤ 4 * (p ω i ^ (1 / 4 : ℝ))⁻¹ := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 hy_pos.le
          have h5 : p ω i ^ (1 / 4 : ℝ) * (4 * (p ω i ^ (1 / 4 : ℝ))⁻¹) = 4 := by
            field_simp [hy_pos.ne']
          linarith
        have hsplit : p ω i ^ (3 / 4 : ℝ) = Real.sqrt (p ω i) * p ω i ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
        calc p ω i ^ s * -Real.log (p ω i)
            ≤ p ω i ^ (3 / 4 : ℝ) * -Real.log (p ω i) :=
              mul_le_mul_of_nonneg_right hpow_le (by linarith)
          _ = Real.sqrt (p ω i) * (p ω i ^ (1 / 4 : ℝ) * -Real.log (p ω i)) := by rw [hsplit]; ring
          _ ≤ Real.sqrt (p ω i) * 4 := mul_le_mul_of_nonneg_left hlog_bound (Real.sqrt_nonneg _)
          _ = 4 * Real.sqrt (p ω i) := by ring
    calc |P' s ω| ≤ ∑ i : I, |if p ω i = 0 then (0 : ℝ) else p ω i ^ s * Real.log (p ω i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : I, 4 * Real.sqrt (p ω i) := Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * ∑ i : I, Real.sqrt (p ω i) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * L := mul_le_mul_of_nonneg_left (hnuc ω) (by norm_num)
  -- Uniform lower bound P(s, ω) ≥ L^(-1/2) > 0 for s ∈ (3/4, 5/4)
  have hP_lb (ω : Ω) (s : ℝ) (hs : s ∈ Metric.ball (1 : ℝ) (1 / 4)) :
      L ^ (-(1 / 2 : ℝ)) ≤ P s ω := by
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_le : s ≤ 5 / 4 := by linarith [(abs_lt.mp hs).2]
    have hLpow_le1 : L ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      simpa using this
    by_cases hs1 : s ≤ 1
    · have hge1 : 1 ≤ P s ω := by
        rw [← hsum ω]; dsimp [P]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h0
        · rw [h0]
        · have hx : 0 < p ω i := lt_of_le_of_ne (hp ω i) (Ne.symm h0)
          have := Real.rpow_le_rpow_of_exponent_ge hx (hp1 ω i) hs1
          simpa using this
      exact hLpow_le1.trans hge1
    · push_neg at hs1
      have hren := (renyi_moment_bounds_from_nuclear (p ω) (hp ω) (hsum ω) L hL (hnuc ω) s hs1)
      have hPpos : 0 < P s ω := hren.1
      have hR_le : -Real.log (P s ω) / (s - 1) ≤ 2 * Real.log L := hren.2.2.2
      have hsm1 : 0 < s - 1 := by linarith
      have hlog_ge : -(1 / 2 : ℝ) * Real.log L ≤ Real.log (P s ω) := by
        have h1 : -Real.log (P s ω) ≤ (s - 1) * (2 * Real.log L) := by
          linarith [(div_le_iff₀ hsm1).mp hR_le]
        have h2 : s - 1 ≤ 1 / 4 := by linarith
        have h3 : (s - 1) * (2 * Real.log L) ≤ (1 / 4) * (2 * Real.log L) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg zero_le_two (Real.log_nonneg hL))
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_ge
      rw [Real.exp_log hPpos] at hexp
      have hLexp : Real.exp (-(1 / 2 : ℝ) * Real.log L) = L ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hLpos, mul_comm]
      rwa [hLexp] at hexp
  have hP_meas (s : ℝ) : AEStronglyMeasurable (P s) μ := by
    have hm : Measurable (P s) := by
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact Measurable.ite (measurableSet_eq_fun (hp_meas i) measurable_const) measurable_const
        ((hp_meas i).pow_const s)
    exact hm.aestronglyMeasurable
  have hP'_meas (s : ℝ) : AEStronglyMeasurable (P' s) μ := by
    have hm : Measurable (P' s) := by
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact Measurable.ite (measurableSet_eq_fun (hp_meas i) measurable_const) measurable_const
        (((hp_meas i).pow_const s).mul (Real.measurable_log.comp (hp_meas i)))
    exact hm.aestronglyMeasurable
  have hball_nhds : Metric.ball (1 : ℝ) (1 / 4) ∈ 𝓝 (1 : ℝ) :=
    Metric.ball_mem_nhds 1 (by norm_num)
  -- Annealed derivative at s = 1
  have hP_int1 : Integrable (P 1) μ := by
    have h1 : P 1 = fun _ => (1 : ℝ) := funext hP1
    rw [h1]; exact integrable_const 1
  have h_ann_raw : HasDerivAt (fun s => ∫ ω, P s ω ∂μ) (∫ ω, P' 1 ω ∂μ) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
      (Filter.Eventually.of_forall hP_meas) hP_int1 (hP'_meas 1)
      (Filter.Eventually.of_forall fun ω s hs => hP'_bound ω s hs)
      (integrable_const (4 * L))
      (Filter.Eventually.of_forall fun ω s _ => hP_deriv ω s)).2
  have h_ann : HasDerivAt (fun s => Real.log (∫ ω, P s ω ∂μ))
      (-(∫ ω, spectralOrdinaryEntropy (p ω) ∂μ)) 1 := by
    have hval1 : (∫ ω, P 1 ω ∂μ) = 1 := by simp [hP1]
    have hlog_comp := h_ann_raw.log (by rw [hval1]; exact one_ne_zero)
    rw [hval1, div_one] at hlog_comp
    have hneg : (∫ ω, P' 1 ω ∂μ) = -(∫ ω, spectralOrdinaryEntropy (p ω) ∂μ) := by
      simp_rw [hP'1]; exact integral_neg _
    rwa [hneg] at hlog_comp
  -- Quenched derivative at s = 1
  have hlogP_meas (s : ℝ) : AEStronglyMeasurable (fun ω => Real.log (P s ω)) μ := by
    have hm : Measurable (fun ω => Real.log (P s ω)) := by
      refine Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ => ?_)
      exact Measurable.ite (measurableSet_eq_fun (hp_meas i) measurable_const) measurable_const
        ((hp_meas i).pow_const s)
    exact hm.aestronglyMeasurable
  have hlogP_int1 : Integrable (fun ω => Real.log (P 1 ω)) μ := by
    have h0 : (fun ω => Real.log (P 1 ω)) = fun _ => (0 : ℝ) := by ext ω; simp [hP1 ω]
    rw [h0]; exact integrable_zero Ω ℝ μ
  have hlogP'_meas : AEStronglyMeasurable (fun ω => P' 1 ω / P 1 ω) μ := by
    have h1 : (fun ω => P' 1 ω / P 1 ω) = P' 1 := by ext ω; simp [hP1 ω]
    rw [h1]; exact hP'_meas 1
  have hlogP'_bound (ω : Ω) (s : ℝ) (hs : s ∈ Metric.ball (1 : ℝ) (1 / 4)) :
      ‖P' s ω / P s ω‖ ≤ 4 * L * L ^ (1 / 2 : ℝ) := by
    have hlb := hP_lb ω s hs
    have hLinv_pos : 0 < L ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hLpos _
    have hPpos : 0 < P s ω := lt_of_lt_of_le hLinv_pos hlb
    have hnormP : ‖P s ω‖ = P s ω := by rw [Real.norm_eq_abs, abs_of_pos hPpos]
    rw [norm_div, hnormP]
    calc ‖P' s ω‖ / P s ω
        ≤ (4 * L) / L ^ (-(1 / 2 : ℝ)) :=
          div_le_div₀ (by positivity) (hP'_bound ω s hs) hLinv_pos hlb
      _ = 4 * L * L ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg hLpos.le, div_inv_eq_mul]
  have hlogP_deriv (ω : Ω) (s : ℝ) (hs : s ∈ Metric.ball (1 : ℝ) (1 / 4)) :
      HasDerivAt (fun t => Real.log (P t ω)) (P' s ω / P s ω) s := by
    have hPpos : 0 < P s ω := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) (hP_lb ω s hs)
    exact (hP_deriv ω s).log hPpos.ne'
  have h_que_raw : HasDerivAt (fun s => ∫ ω, Real.log (P s ω) ∂μ) (∫ ω, P' 1 ω / P 1 ω ∂μ) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
      (Filter.Eventually.of_forall hlogP_meas) hlogP_int1 hlogP'_meas
      (Filter.Eventually.of_forall hlogP'_bound)
      (integrable_const (4 * L * L ^ (1 / 2 : ℝ)))
      (Filter.Eventually.of_forall hlogP_deriv)).2
  have h_que : HasDerivAt (fun s => ∫ ω, Real.log (P s ω) ∂μ)
      (-(∫ ω, spectralOrdinaryEntropy (p ω) ∂μ)) 1 := by
    have hneg : (∫ ω, P' 1 ω / P 1 ω ∂μ) = -(∫ ω, spectralOrdinaryEntropy (p ω) ∂μ) := by
      have h1 : ∀ ω, P' 1 ω / P 1 ω = -spectralOrdinaryEntropy (p ω) := fun ω => by
        rw [hP1 ω, div_one, hP'1 ω]
      simp_rw [h1]; exact integral_neg _
    rwa [hneg] at h_que_raw
  exact ⟨h_ann, h_que⟩

/-! ### 5. Noncommuting own-partition sandwich, Gram realignment, trace blindness, and composed finite-matrix physical TFD return -/

/-- Matrix power derivative along `s ↦ A + s • B`, with trace cyclicity collapsing the derivative
of `trace ((A + s • B)^n)` to `n * trace ((A + s • B)^(n-1) * B)` even when `A, B` do not commute. -/
private theorem hasDerivAt_matrix_add_smul_pow
    {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ((A + (u : ℂ) • B) ^ n).trace)
      (if n = 0 then 0 else ((n : ℂ) * ((A + (s : ℂ) • B) ^ (n - 1) * B).trace)) s := by
  have hpow : ∀ k : ℕ, HasDerivAt (fun u : ℝ => (A + (u : ℂ) • B) ^ k)
      (∑ j ∈ Finset.range k, (A + (s : ℂ) • B) ^ j * B * (A + (s : ℂ) • B) ^ (k - 1 - j)) s := by
    intro k
    induction k with
    | zero => simpa using hasDerivAt_const s (1 : Matrix I I ℂ)
    | succ k ih =>
      have hlin : HasDerivAt (fun u : ℝ => A + (u : ℂ) • B) B s := by
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) • B) ((1 : ℂ) • B) s := h1.smul_const B
        have h3 : HasDerivAt (fun u : ℝ => A + (u : ℂ) • B) (0 + (1 : ℂ) • B) s :=
          (hasDerivAt_const s A).add h2
        simpa only [zero_add, one_smul] using h3
      have hmul : HasDerivAt (fun u : ℝ => (A + (u : ℂ) • B) ^ k * (A + (u : ℂ) • B))
          ((∑ j ∈ Finset.range k, (A + (s : ℂ) • B) ^ j * B * (A + (s : ℂ) • B) ^ (k - 1 - j)) *
            (A + (s : ℂ) • B) + (A + (s : ℂ) • B) ^ k * B) s := ih.mul hlin
      have hfn : (fun u : ℝ => (A + (u : ℂ) • B) ^ (k + 1)) =
          (fun u : ℝ => (A + (u : ℂ) • B) ^ k * (A + (u : ℂ) • B)) := by
        funext u; exact pow_succ _ k
      rw [hfn, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hsum_eq :
          (∑ x ∈ Finset.range k, (A + (s : ℂ) • B) ^ x * B * (A + (s : ℂ) • B) ^ (k - 1 - x)) *
            (A + (s : ℂ) • B) =
          ∑ x ∈ Finset.range k, (A + (s : ℂ) • B) ^ x * B * (A + (s : ℂ) • B) ^ (k - x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < k := Finset.mem_range.mp hj
        rw [Matrix.mul_assoc, ← pow_succ]
        congr 2; omega
      rwa [hsum_eq] at hmul
  -- Apply continuous linear trace map
  let trCLM : Matrix I I ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.trace_smul, Complex.real_smul] }
      cont := by
        change Continuous (fun M : Matrix I I ℂ => ∑ i : I, M i i)
        fun_prop }
  have htr : HasDerivAt (fun u : ℝ => trCLM ((A + (u : ℂ) • B) ^ n))
      (trCLM (∑ j ∈ Finset.range n, (A + (s : ℂ) • B) ^ j * B * (A + (s : ℂ) • B) ^ (n - 1 - j))) s :=
    trCLM.hasFDerivAt.comp_hasDerivAt s (hpow n)
  cases n with
  | zero => simpa [trCLM] using htr
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hcyc : trCLM (∑ j ∈ Finset.range (k + 1),
          (A + (s : ℂ) • B) ^ j * B * (A + (s : ℂ) • B) ^ (k - j)) =
        ((k + 1 : ℕ) : ℂ) * ((A + (s : ℂ) • B) ^ k * B).trace := by
      change (∑ j ∈ Finset.range (k + 1),
          (A + (s : ℂ) • B) ^ j * B * (A + (s : ℂ) • B) ^ (k - j)).trace = _
      rw [Matrix.trace_sum]
      have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
          ((A + (s : ℂ) • B) ^ j * B * (A + (s : ℂ) • B) ^ (k - j)).trace =
          ((A + (s : ℂ) • B) ^ k * B).trace := by
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add]
        have hadd : k - j + j = k := Nat.sub_add_cancel hj'
        rw [hadd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel] at htr
    rw [hcyc] at htr
    exact htr

/-- Exact Duhamel trace derivative for noncommuting matrices:
`d/ds trace(exp(A + s • B)) = trace(exp(A + s • B) * B)`. -/
private theorem hasDerivAt_trace_exp_add_smul
    {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (A + (u : ℂ) • B)).trace)
      ((NormedSpace.exp (A + (s : ℂ) • B) * B).trace) s := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let trCLM : Matrix I I ℂ →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := Matrix.trace
          map_add' := Matrix.trace_add
          map_smul' := fun r M => by
            simp only [RingHom.id_apply, Matrix.trace_smul, Complex.real_smul] }
      cont := by
        change Continuous (fun M : Matrix I I ℂ => ∑ i : I, M i i)
        fun_prop }
  let g : ℕ → ℝ → ℂ := fun n u => ((n.factorial : ℂ)⁻¹) * ((A + (u : ℂ) • B) ^ n).trace
  let g' : ℕ → ℝ → ℂ := fun n u =>
    if n = 0 then 0 else (((n - 1).factorial : ℂ)⁻¹) * ((A + (u : ℂ) • B) ^ (n - 1) * B).trace
  have hg_deriv (n : ℕ) (u : ℝ) : HasDerivAt (g n) (g' n u) u := by
    have h1 := (hasDerivAt_matrix_add_smul_pow A B n u).const_mul ((n.factorial : ℂ)⁻¹)
    cases n with
    | zero => simpa [g, g'] using h1
    | succ k =>
      have hfac : ((k + 1).factorial : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ) = (k.factorial : ℂ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      have hsimp : ((k + 1).factorial : ℂ)⁻¹ *
          (((k + 1 : ℕ) : ℂ) * ((A + (u : ℂ) • B) ^ k * B).trace) = g' (k + 1) u := by
        dsimp [g']; rw [← mul_assoc, hfac]
      change HasDerivAt (fun y : ℝ => ((k + 1).factorial : ℂ)⁻¹ * ((A + (y : ℂ) • B) ^ (k + 1)).trace)
        (g' (k + 1) u) u
      rw [← hsimp]
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using h1
  set C1 : ℝ := max 1 ‖(1 : Matrix I I ℂ)‖
  have hpow_bound : ∀ (X : Matrix I I ℂ) (k : ℕ), ‖X ^ k‖ ≤ C1 * ‖X‖ ^ k := by
    intro X k
    cases k with
    | zero => simp [C1]
    | succ m =>
      have h1 : ‖X ^ (m + 1)‖ ≤ ‖X‖ ^ (m + 1) := norm_pow_le' X (Nat.succ_pos m)
      have hC1 : 1 ≤ C1 := le_max_left _ _
      nlinarith [pow_nonneg (norm_nonneg X) (m + 1)]
  set R : ℝ := ‖A‖ + (|s| + 1) * ‖B‖
  let u_maj : ℕ → ℝ := fun n =>
    if n = 0 then 0 else ((n - 1).factorial : ℝ)⁻¹ * (‖trCLM‖ * (C1 * R ^ (n - 1) * ‖B‖))
  have hu_sum : Summable u_maj := by
    have hbase : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (‖trCLM‖ * (C1 * R ^ k * ‖B‖))) := by
      have h1 := (Real.summable_pow_div_factorial R).mul_left (‖trCLM‖ * C1 * ‖B‖)
      refine h1.congr fun k => ?_
      ring
    rw [← summable_nat_add_iff 1]
    exact hbase.congr fun k => by dsimp [u_maj]
  have hg'_bound (n : ℕ) (u : ℝ) (hu : u ∈ Metric.ball s 1) : ‖g' n u‖ ≤ u_maj n := by
    cases n with
    | zero => simp [g', u_maj]
    | succ k =>
      dsimp [g', u_maj]
      have hu_abs : |u| ≤ |s| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hu
        linarith [abs_sub_abs_le_abs_sub u s]
      have hM_le : ‖A + (u : ℂ) • B‖ ≤ R := by
        calc ‖A + (u : ℂ) • B‖ ≤ ‖A‖ + ‖(u : ℂ) • B‖ := norm_add_le _ _
          _ = ‖A‖ + |u| * ‖B‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ R := by dsimp [R]; nlinarith [norm_nonneg B]
      have hC1_nn : 0 ≤ C1 := le_trans zero_le_one (le_max_left _ _)
      have htr_le : ‖((A + (u : ℂ) • B) ^ k * B).trace‖ ≤ ‖trCLM‖ * (C1 * R ^ k * ‖B‖) := by
        calc ‖trCLM ((A + (u : ℂ) • B) ^ k * B)‖
            ≤ ‖trCLM‖ * ‖(A + (u : ℂ) • B) ^ k * B‖ := trCLM.le_opNorm _
          _ ≤ ‖trCLM‖ * (‖(A + (u : ℂ) • B) ^ k‖ * ‖B‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg trCLM)
          _ ≤ ‖trCLM‖ * (C1 * R ^ k * ‖B‖) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg B))
                (norm_nonneg trCLM)
              calc ‖(A + (u : ℂ) • B) ^ k‖ ≤ C1 * ‖A + (u : ℂ) • B‖ ^ k := hpow_bound _ k
                _ ≤ C1 * R ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM_le k) hC1_nn
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hexp_summable : ∀ u : ℝ, Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (A + (u : ℂ) • B) ^ n)) := by
    intro u
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖A + (u : ℂ) • B‖).mul_left C1) fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    calc ‖(A + (u : ℂ) • B) ^ n‖ / (n.factorial : ℝ)
        ≤ (C1 * ‖A + (u : ℂ) • B‖ ^ n) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right (hpow_bound _ n) (Nat.cast_nonneg _)
      _ = C1 * (‖A + (u : ℂ) • B‖ ^ n / (n.factorial : ℝ)) := by ring
  have hg_sum_s : Summable (fun n => g n s) := by
    have htr_sum := (hexp_summable s).map trCLM trCLM.continuous
    refine htr_sum.congr fun n => ?_
    change Matrix.trace ((n.factorial : ℂ)⁻¹ • (A + (s : ℂ) • B) ^ n) = _
    rw [Matrix.trace_smul, smul_eq_mul]
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball s 1).isPreconnected (fun n u _ => hg_deriv n u) hg'_bound
    (Metric.mem_ball_self zero_lt_one) hg_sum_s (Metric.mem_ball_self zero_lt_one)
  have hfn_eq : (fun u : ℝ => ∑' n : ℕ, g n u) =
      (fun u : ℝ => (NormedSpace.exp (A + (u : ℂ) • B)).trace) := by
    ext u
    have h1 : (NormedSpace.exp (A + (u : ℂ) • B)).trace =
        trCLM (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • (A + (u : ℂ) • B) ^ n)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; rfl
    rw [h1, trCLM.map_tsum (hexp_summable u)]
    congr 1; ext n
    change _ = Matrix.trace ((n.factorial : ℂ)⁻¹ • (A + (u : ℂ) • B) ^ n)
    rw [Matrix.trace_smul, smul_eq_mul]
  have hderiv_eq : (∑' n : ℕ, g' n s) = (NormedSpace.exp (A + (s : ℂ) • B) * B).trace := by
    have hshift : ∑' n : ℕ, g' n s = ∑' k : ℕ, g' (k + 1) s := by
      rw [Summable.tsum_eq_zero_add (Summable.of_norm_bounded hu_sum
        (fun n => hg'_bound n s (Metric.mem_ball_self zero_lt_one)))]
      simp [g']
    rw [hshift]
    let mulB : Matrix I I ℂ →L[ℝ] ℂ :=
      { toLinearMap :=
          { toFun := fun X => (X * B).trace
            map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun r X => by
              simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul] }
        cont := by
          change Continuous (fun X : Matrix I I ℂ => ∑ i : I, (X * B) i i)
          fun_prop }
    have h2 : (NormedSpace.exp (A + (s : ℂ) • B) * B).trace =
        mulB (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (A + (s : ℂ) • B) ^ k)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]; rfl
    rw [h2, mulB.map_tsum (hexp_summable s)]
    congr 1; ext k
    change ((k.factorial : ℂ)⁻¹) * ((A + (s : ℂ) • B) ^ k * B).trace =
      (((k.factorial : ℂ)⁻¹ • (A + (s : ℂ) • B) ^ k) * B).trace
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rwa [hfn_eq, hderiv_eq] at htsum_deriv

/-- For any Hermitian matrix `M` and PSD matrix `Q`, `0 ≤ (exp M * Q).trace.re`. -/
private theorem trace_exp_hermitian_mul_posSemidef_re_nonneg
    {I : Type*} [Fintype I] [DecidableEq I]
    (M Q : Matrix I I ℂ) (hM : M.IsHermitian) (hQ : Q.PosSemidef) :
    0 ≤ (NormedSpace.exp M * Q).trace.re := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set R : Matrix I I ℂ := NormedSpace.exp ((1 / 2 : ℂ) • M)
  have hR_herm : R.IsHermitian := by
    change star R = R
    dsimp [R]
    rw [NormedSpace.star_exp, star_smul, (show star M = M from hM)]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
  have hexp_sq : NormedSpace.exp M = R * Rᴴ := by
    have hcomm : Commute ((1 / 2 : ℂ) • M) ((1 / 2 : ℂ) • M) := rfl
    have hadd : (1 / 2 : ℂ) • M + (1 / 2 : ℂ) • M = M := by rw [← add_smul]; norm_num
    rw [hR_herm.eq, ← NormedSpace.exp_add_of_commute hcomm, hadd]
  have hpsd : (Rᴴ * Q * R).PosSemidef := hQ.conjTranspose_mul_mul_same R
  have htr : (NormedSpace.exp M * Q).trace = (Rᴴ * Q * R).trace := by
    rw [hexp_sq, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag := hpsd.diag_nonneg (i := i)
  exact (RCLike.nonneg_iff.mp hdiag).1

/-- Universe-polymorphic Gibbs trace eigenvalue representation and strict positivity. -/
private theorem gibbs_trace_eigenvalues_pos
    {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (X : Matrix J J ℂ) (hX : X.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (Complex.ofReal (-β) • X)).trace =
      ∑ i : J, Complex.ofReal (Real.exp (-β * hX.eigenvalues i)) ∧
    0 < (NormedSpace.exp (Complex.ofReal (-β) • X)).trace.re := by
  letI : NormedAlgebra ℚ (Matrix J J ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let e := Unitary.conjStarAlgAut ℂ (Matrix J J ℂ) hX.eigenvectorUnitary
  have hc : Continuous e := by
    change Continuous (fun Y => e Y); unfold e; simp only [Unitary.conjStarAlgAut_apply]; fun_prop
  have htr : (NormedSpace.exp (Complex.ofReal (-β) • X)).trace =
      ∑ i : J, Complex.ofReal (Real.exp (-β * hX.eigenvalues i)) := by
    conv_lhs => rw [hX.spectral_theorem]
    rw [← map_smul e, ← NormedSpace.map_exp e hc, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    unfold e
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.coe_exp]
    change NormedSpace.exp (Complex.ofReal (-β) * Complex.ofReal (hX.eigenvalues i)) = _
    rw [← Complex.ofReal_mul, ← NormedSpace.ofReal_exp_ℝ_ℝ, ← Real.exp_eq_exp_ℝ]
  have hre : (NormedSpace.exp (Complex.ofReal (-β) • X)).trace.re =
      ∑ i : J, Real.exp (-β * hX.eigenvalues i) := by
    rw [htr, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hpos : 0 < (NormedSpace.exp (Complex.ofReal (-β) • X)).trace.re := by
    rw [hre]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  exact ⟨htr, hpos⟩

/-- Noncommuting coupled two-JT own-partition sandwich
(`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:70`):
for ANY Hermitian `H_1 : Matrix A A ℂ`, `H_2 : Matrix B B ℂ`, and Hermitian interaction
`V_12 : Matrix (A × B) (A × B) ℂ` with `-w I ≤ V_12 ≤ w I` (`((w : ℂ) • 1 - V_12).PosSemidef` and
`(V_12 + (w : ℂ) • 1).PosSemidef`), let `H_0 = H_1 ⊗ 1 + 1 ⊗ H_2` and `H = H_0 + V_12`. Then
`0 < Z_1`, `0 < Z_2`, `0 < Z_12`, and
`e^{-β w} * (Z_1 * Z_2) ≤ Z_12 ≤ e^{β w} * (Z_1 * Z_2)` for every `β ≥ 0, t : ℝ`. -/
theorem jt_tfd_coupled_own_partition_sandwich
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (V_12 : Matrix (A × B) (A × B) ℂ) (hV : V_12.IsHermitian)
    (β t w : ℝ) (hβ : 0 ≤ β) (_hw : 0 ≤ w)
    (hV_ub : ((w : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - V_12).PosSemidef)
    (hV_lb : (V_12 + (w : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)).PosSemidef) :
    let H_0 : Matrix (A × B) (A × B) ℂ :=
      Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2
    let H : Matrix (A × B) (A × B) ℂ := H_0 + V_12
    let Z_1 : ℝ := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
    let Z_2 : ℝ := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
    let Z_12 : ℝ := physicalTFDNormSq (physicalThermalAmplitude H β t)
    H.IsHermitian ∧ 0 < Z_1 ∧ 0 < Z_2 ∧ 0 < Z_12 ∧
    Real.exp (-β * w) * (Z_1 * Z_2) ≤ Z_12 ∧
    Z_12 ≤ Real.exp (β * w) * (Z_1 * Z_2) := by
  dsimp only
  letI : NormedAlgebra ℚ (Matrix A A ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix B B ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  set H1I : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ)
  set IH2 : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2
  set H_0 : Matrix (A × B) (A × B) ℂ := H1I + IH2
  set H : Matrix (A × B) (A × B) ℂ := H_0 + V_12
  -- Hermiticity of H1I, IH2, H_0, H
  have hH1I_herm : H1I.IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, H1I, Matrix.kroneckerMap_apply, star_mul']
    have h1 : H_1ᴴ a1 a2 = H_1 a1 a2 := congrFun (congrFun hH1.eq a1) a2
    have h1' : star (H_1 a2 a1) = H_1 a1 a2 := by simpa [Matrix.conjTranspose_apply] using h1
    have h2 : star ((1 : Matrix B B ℂ) b2 b1) = (1 : Matrix B B ℂ) b1 b2 := by
      by_cases hb : b1 = b2 <;> simp [hb, Matrix.one_apply, eq_comm]
    rw [h1', h2, mul_comm]
  have hIH2_herm : IH2.IsHermitian := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.conjTranspose_apply, IH2, Matrix.kroneckerMap_apply, star_mul']
    have h1 : star ((1 : Matrix A A ℂ) a2 a1) = (1 : Matrix A A ℂ) a1 a2 := by
      by_cases ha : a1 = a2 <;> simp [ha, Matrix.one_apply, eq_comm]
    have h2 : H_2ᴴ b1 b2 = H_2 b1 b2 := congrFun (congrFun hH2.eq b1) b2
    have h2' : star (H_2 b2 b1) = H_2 b1 b2 := by simpa [Matrix.conjTranspose_apply] using h2
    rw [h1, h2', mul_comm]
  have hH0_herm : H_0.IsHermitian := hH1I_herm.add hIH2_herm
  have hH_herm : H.IsHermitian := hH0_herm.add hV
  obtain ⟨hZ1_tr, hZ1_pos⟩ := gibbs_trace_eigenvalues_pos H_1 hH1 β
  obtain ⟨hZ2_tr, hZ2_pos⟩ := gibbs_trace_eigenvalues_pos H_2 hH2 β
  obtain ⟨_, hZ12_tr_pos⟩ := gibbs_trace_eigenvalues_pos H hH_herm β
  have hZ12_eq : physicalTFDNormSq (physicalThermalAmplitude H β t) =
      (NormedSpace.exp (Complex.ofReal (-β) • H)).trace.re := by
    have h := congrArg Complex.re (physical_thermal_amplitude_gibbs H hH_herm β t)
    simpa using h
  have hZ12_pos : 0 < physicalTFDNormSq (physicalThermalAmplitude H β t) := by
    rwa [hZ12_eq]
  -- Uncoupled factorization: trace(exp(-β H_0)) = Z_1 * Z_2
  have hkron_mul : ∀ (P₁ P₂ : Matrix A A ℂ) (Q₁ Q₂ : Matrix B B ℂ),
      Matrix.kroneckerMap (· * ·) P₁ Q₁ * Matrix.kroneckerMap (· * ·) P₂ Q₂ =
      Matrix.kroneckerMap (· * ·) (P₁ * P₂) (Q₁ * Q₂) := by
    intro P₁ P₂ Q₁ Q₂
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hcomm_0 : Commute (Complex.ofReal (-β) • H1I) (Complex.ofReal (-β) • IH2) := by
    show (Complex.ofReal (-β) • H1I) * (Complex.ofReal (-β) • IH2) =
      (Complex.ofReal (-β) • IH2) * (Complex.ofReal (-β) • H1I)
    simp only [Matrix.smul_mul, Matrix.mul_smul, H1I, IH2, hkron_mul, Matrix.mul_one, Matrix.one_mul]
  let leftMap : Matrix A A ℂ →+* Matrix (A × B) (A × B) ℂ :=
    { toFun := fun M => Matrix.kroneckerMap (· * ·) M (1 : Matrix B B ℂ)
      map_one' := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]
      map_mul' := fun M N => by rw [hkron_mul, Matrix.mul_one]
      map_zero' := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      map_add' := fun M N => by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, add_mul] }
  let rightMap : Matrix B B ℂ →+* Matrix (A × B) (A × B) ℂ :=
    { toFun := fun M => Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) M
      map_one' := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2 <;>
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, ha, hb]
      map_mul' := fun M N => by rw [hkron_mul, Matrix.mul_one]
      map_zero' := by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply]
      map_add' := fun M N => by ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [Matrix.kroneckerMap_apply, mul_add] }
  have hleft_cont : Continuous leftMap := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    change Continuous (fun M : Matrix A A ℂ => M i.1 j.1 * (1 : Matrix B B ℂ) i.2 j.2)
    fun_prop
  have hright_cont : Continuous rightMap := by
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    change Continuous (fun M : Matrix B B ℂ => (1 : Matrix A A ℂ) i.1 j.1 * M i.2 j.2)
    fun_prop
  have hleft_alg : ∀ (c : ℂ) (M : Matrix A A ℂ), leftMap (c • M) = c • leftMap M := by
    intro c M; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [leftMap, Matrix.kroneckerMap_apply, mul_assoc]
  have hright_alg : ∀ (c : ℂ) (M : Matrix B B ℂ), rightMap (c • M) = c • rightMap M := by
    intro c M; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [rightMap, Matrix.kroneckerMap_apply]; ring
  let leftAlg : Matrix A A ℂ →ₐ[ℂ] Matrix (A × B) (A × B) ℂ :=
    { leftMap with
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (hleft_alg c 1).trans (by rw [leftMap.map_one]) }
  let rightAlg : Matrix B B ℂ →ₐ[ℂ] Matrix (A × B) (A × B) ℂ :=
    { rightMap with
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (hright_alg c 1).trans (by rw [rightMap.map_one]) }
  have hZ0_eq : (NormedSpace.exp (Complex.ofReal (-β) • H_0)).trace.re =
      (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re *
      (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re := by
    have hexp0 : NormedSpace.exp (Complex.ofReal (-β) • H_0) =
        Matrix.kroneckerMap (· * ·) (NormedSpace.exp (Complex.ofReal (-β) • H_1))
          (NormedSpace.exp (Complex.ofReal (-β) • H_2)) := by
      have hsmul : Complex.ofReal (-β) • H_0 =
          Complex.ofReal (-β) • H1I + Complex.ofReal (-β) • IH2 := smul_add _ _ _
      rw [hsmul, NormedSpace.exp_add_of_commute hcomm_0]
      have h1 : NormedSpace.exp (Complex.ofReal (-β) • H1I) =
          Matrix.kroneckerMap (· * ·) (NormedSpace.exp (Complex.ofReal (-β) • H_1)) 1 := by
        have heq : Complex.ofReal (-β) • H1I = leftAlg (Complex.ofReal (-β) • H_1) :=
          (hleft_alg (Complex.ofReal (-β)) H_1).symm
        rw [heq]
        exact (NormedSpace.map_exp (leftAlg.restrictScalars ℚ) hleft_cont (Complex.ofReal (-β) • H_1)).symm
      have h2 : NormedSpace.exp (Complex.ofReal (-β) • IH2) =
          Matrix.kroneckerMap (· * ·) 1 (NormedSpace.exp (Complex.ofReal (-β) • H_2)) := by
        have heq : Complex.ofReal (-β) • IH2 = rightAlg (Complex.ofReal (-β) • H_2) :=
          (hright_alg (Complex.ofReal (-β)) H_2).symm
        rw [heq]
        exact (NormedSpace.map_exp (rightAlg.restrictScalars ℚ) hright_cont (Complex.ofReal (-β) • H_2)).symm
      rw [h1, h2, hkron_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hexp0, Matrix.trace_kronecker, hZ1_tr, hZ2_tr]
    have hre1 : (∑ i : A, Complex.ofReal (Real.exp (-β * hH1.eigenvalues i))).im = 0 := by
      rw [Complex.im_sum]; simp only [Complex.ofReal_im, Finset.sum_const_zero]
    have hre2 : (∑ i : B, Complex.ofReal (Real.exp (-β * hH2.eigenvalues i))).im = 0 := by
      rw [Complex.im_sum]; simp only [Complex.ofReal_im, Finset.sum_const_zero]
    rw [Complex.mul_re, hre1, hre2, mul_zero, sub_zero]
  -- Path differential inequality on f(s) = trace(exp(-β(H_0 + s V_12))).re
  set A0 : Matrix (A × B) (A × B) ℂ := Complex.ofReal (-β) • H_0
  set B0 : Matrix (A × B) (A × B) ℂ := Complex.ofReal (-β) • V_12
  let f : ℝ → ℝ := fun s => (NormedSpace.exp (A0 + (s : ℂ) • B0)).trace.re
  have hf_deriv (s : ℝ) :
      HasDerivAt f ((NormedSpace.exp (A0 + (s : ℂ) • B0) * B0).trace.re) s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_trace_exp_add_smul A0 B0 s)
  have hf_ineq (s : ℝ) :
      -(β * w) * f s ≤ (NormedSpace.exp (A0 + (s : ℂ) • B0) * B0).trace.re ∧
      (NormedSpace.exp (A0 + (s : ℂ) • B0) * B0).trace.re ≤ (β * w) * f s := by
    set M := A0 + (s : ℂ) • B0
    have hM_herm : M.IsHermitian := by
      have hA_herm : A0.IsHermitian := by
        show star (Complex.ofReal (-β) • H_0) = Complex.ofReal (-β) • H_0
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, (show star H_0 = H_0 from hH0_herm)]
      have hB_herm : ((s : ℂ) • B0).IsHermitian := by
        show star ((s : ℂ) • (Complex.ofReal (-β) • V_12)) = (s : ℂ) • (Complex.ofReal (-β) • V_12)
        rw [star_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
          (show star V_12 = V_12 from hV)]
      exact hA_herm.add hB_herm
    have h_ub := trace_exp_hermitian_mul_posSemidef_re_nonneg M ((w : ℂ) • 1 - V_12) hM_herm hV_ub
    have h_lb := trace_exp_hermitian_mul_posSemidef_re_nonneg M (V_12 + (w : ℂ) • 1) hM_herm hV_lb
    have htr_ub : (NormedSpace.exp M * ((w : ℂ) • 1 - V_12)).trace.re =
        w * f s - (NormedSpace.exp M * V_12).trace.re := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have htr_lb : (NormedSpace.exp M * (V_12 + (w : ℂ) • 1)).trace.re =
        (NormedSpace.exp M * V_12).trace.re + w * f s := by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hB0_re : (NormedSpace.exp M * B0).trace.re = (-β) * (NormedSpace.exp M * V_12).trace.re := by
      simp [B0, Matrix.trace_smul]
    rw [htr_ub] at h_ub; rw [htr_lb] at h_lb
    rw [hB0_re]
    constructor <;> nlinarith
  have hmono_lb : MonotoneOn (fun s => Real.exp (β * w * s) * f s) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (β * w))).mul
        (hf_deriv s) |>.continuousAt.continuousWithinAt)
      (fun s _ => (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (β * w))).mul
        (hf_deriv s)).differentiableAt.differentiableWithinAt)
      (fun s _ => ?_)
    have hd : HasDerivAt (fun u => Real.exp (β * w * u) * f u)
        (Real.exp (β * w * s) * (β * w * 1) * f s +
          Real.exp (β * w * s) * (NormedSpace.exp (A0 + (s : ℂ) • B0) * B0).trace.re) s :=
      ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (β * w))).mul (hf_deriv s)
    rw [hd.deriv]
    have h1 := (hf_ineq s).1
    have hexp_pos : 0 < Real.exp (β * w * s) := Real.exp_pos _
    nlinarith
  have hanti_ub : AntitoneOn (fun s => Real.exp (-(β * w) * s) * f s) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ => ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-(β * w)))).mul
        (hf_deriv s) |>.continuousAt.continuousWithinAt)
      (fun s _ => (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-(β * w)))).mul
        (hf_deriv s)).differentiableAt.differentiableWithinAt)
      (fun s _ => ?_)
    have hd : HasDerivAt (fun u => Real.exp (-(β * w) * u) * f u)
        (Real.exp (-(β * w) * s) * (-(β * w) * 1) * f s +
          Real.exp (-(β * w) * s) * (NormedSpace.exp (A0 + (s : ℂ) • B0) * B0).trace.re) s :=
      ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (-(β * w)))).mul (hf_deriv s)
    rw [hd.deriv]
    have h2 := (hf_ineq s).2
    have hexp_pos : 0 < Real.exp (-(β * w) * s) := Real.exp_pos _
    nlinarith
  have hf0 : f 0 = (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re *
      (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re := by
    dsimp only [f]
    rw [Complex.ofReal_zero, zero_smul, add_zero]
    exact hZ0_eq
  have hf1 : f 1 = physicalTFDNormSq (physicalThermalAmplitude H β t) := by
    dsimp only [f]
    rw [Complex.ofReal_one, one_smul]
    dsimp only [A0, B0]
    rw [← smul_add]
    exact hZ12_eq.symm
  have hlb_raw := hmono_lb (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hub_raw := hanti_ub (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one, hf0, hf1] at hlb_raw hub_raw
  have hsand_lb : Real.exp (-β * w) *
      ((NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re *
        (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re) ≤
      physicalTFDNormSq (physicalThermalAmplitude H β t) := by
    have hmul := mul_le_mul_of_nonneg_left hlb_raw (Real.exp_pos (-β * w)).le
    have hcan : Real.exp (-β * w) * (Real.exp (β * w) * physicalTFDNormSq (physicalThermalAmplitude H β t)) =
        physicalTFDNormSq (physicalThermalAmplitude H β t) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -β * w + β * w = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hsand_ub : physicalTFDNormSq (physicalThermalAmplitude H β t) ≤
      Real.exp (β * w) *
        ((NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re *
          (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re) := by
    have hmul := mul_le_mul_of_nonneg_left hub_raw (Real.exp_pos (β * w)).le
    have hcan : Real.exp (β * w) * (Real.exp (-(β * w)) * physicalTFDNormSq (physicalThermalAmplitude H β t)) =
        physicalTFDNormSq (physicalThermalAmplitude H β t) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : β * w + -(β * w) = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  exact ⟨hH_herm, hZ1_pos, hZ2_pos, hZ12_pos, hsand_lb, hsand_ub⟩

/-- Exact algebraic realignment identity linking the normalized reduced density `ρ_A` and own
partition `Z_12` to the realigned cut matrix `R_X = physicalVectorizedCut K`:
`Z_12 • ρ_A.matrix = R_X * R_Xᴴ`. Thus `∑ √(Z_12 p_i)` is the trace/nuclear norm `‖R_X‖_1`. -/
theorem jt_tfd_physical_gram_realignment
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (K : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K) :
    physicalTFDNormSq K • (physicalTFDReducedDensity K hK).matrix =
      physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ := by
  ext i j
  simp only [physicalTFDReducedDensity, Matrix.smul_apply, Complex.real_smul, physicalTFDGram,
    Matrix.mul_apply, Matrix.conjTranspose_apply, physicalVectorizedCut]
  have hne : (physicalTFDNormSq K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hK.ne', Complex.ofReal_one, one_mul]

/-- Normalized-interface trace-rescaling blindness split pair (`JT_COUPLED_CANONICAL_TFD_REPLICA_AND_QUENCHED_RETURN_v01.json:73`):
rescaling the unnormalized TFD Gram matrix `G_A` and own partition `Z_12` by ANY positive trace
factor `lam > 0` leaves the reduced density `ρ_A`, every integer replica moment `Tr(ρ_A^n)`, and
the ordinary von Neumann entropy `vonNeumannEntropy ρ_A` identically invariant, while changing any
nonzero raw connected-cylinder coefficient `C_cyl` by `c = e^{-2 S_{01}} ≠ 1` whenever `S_{01} ≠ 0`. -/
theorem jt_tfd_trace_rescaling_blindness
    {I : Type*} [Fintype I] [DecidableEq I]
    (G_A : Matrix I I ℂ) (Z_12 lam : ℝ) (hZ : 0 < Z_12) (hlam : 0 < lam)
    (S_01 C_cyl : ℝ) (hS01 : S_01 ≠ 0) (hCyl : C_cyl ≠ 0) :
    let c := Real.exp (-2 * S_01)
    let ρ := (Z_12)⁻¹ • G_A
    let ρ_scaled := (lam * Z_12)⁻¹ • ((lam : ℂ) • G_A)
    ρ_scaled = ρ ∧
    (∀ n : ℕ, (ρ_scaled ^ n).trace = (ρ ^ n).trace) ∧
    vonNeumannEntropy ρ_scaled = vonNeumannEntropy ρ ∧
    c * C_cyl ≠ C_cyl := by
  dsimp only
  set c := Real.exp (-2 * S_01)
  have hρ_eq : (lam * Z_12)⁻¹ • ((lam : ℂ) • G_A) = Z_12⁻¹ • G_A := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, mul_inv]
    push_cast
    have hl0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hZ0 : (Z_12 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
    field_simp [hl0, hZ0]
  have hc_ne_one : c ≠ 1 := by
    intro h1
    have h0 : -2 * S_01 = 0 := Real.exp_injective (by simpa [c, Real.exp_zero] using h1)
    exact hS01 (by linarith)
  refine ⟨hρ_eq, fun n => by rw [hρ_eq], by rw [hρ_eq], ?_⟩
  intro heq
  exact hc_ne_one (mul_right_cancel₀ hCyl (by linarith))

/-- End-to-end composed finite-matrix fixed-regulator interacting two-JT thermofield double return
(`prop:replica` (vi), `app_o.tex:667-669`, `app_d.tex:441-445`):
on ONE coupled noncommuting Hermitian Hamiltonian `H = H_1 ⊗ 1 + 1 ⊗ H_2 + V_12` on `A × B` with
`-w I ≤ V_12 ≤ w I`, ONE complex evolution parameter `z = β / 2 + i t`, ONE vectorized amplitude
`K = physicalThermalAmplitude H β t`, ONE own partition `Z_12 = physicalTFDNormSq K`, and ONE
reduced density `ρ_A = physicalTFDReducedDensity K`:
1. **Derived own-partition sandwich & Gram realignment (no unpaid `hpart`):** `Z_12` equals the
   interacting Gibbs trace `(exp (-β • H)).trace`, satisfies BOTH `e^{-β w} Z_1 Z_2 ≤ Z_12` and
   `Z_12 ≤ e^{β w} Z_1 Z_2`, and satisfies `Z_12 • ρ_A.matrix = R_X * R_Xᴴ` (`R_X = physicalVectorizedCut K`);
2. **Exact folded cycle contraction:** every integer replica moment `P(n + 1) = spectralPowerSum p (n + 1)`
   equals the exact folded cycle contraction of `K` with own `Z_12^{-n-1}` (continuum JT disk-amplitude
   sewing and graded von Neumann Schwarzian algebras remain outside this finite-matrix theorem);
3. **Conditional on the realigned nuclear norm `hnuc` (`∑ √(Z_12 p_i) ≤ √(Z_1 Z_2) e^{w |z|}`):**
   `Tr(√ρ_A) ≤ L = e^{(|z| + β/2) w}`, the replica continuation `P(s) = ∑ p_i^s` is holomorphic
   on `{s : ℂ | 1/2 < s.re}` with `P(1) = 1` and `-P'(1) = vonNeumannEntropy ρ_A.matrix ≤ 2 log L`;
4. **Integer-moment entropy polynomial:** for every `K_deg ≥ 1`, `H_{K_deg}` built solely from
   `P(1), ..., P(K_deg + 1)` satisfies `0 ≤ vonNeumannEntropy ρ_A.matrix - H_{K_deg} ≤ L √(π / K_deg)`. -/
theorem jt_tfd_physical_disk_cycle_entropy_return
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B]
    (H_1 : Matrix A A ℂ) (hH1 : H_1.IsHermitian)
    (H_2 : Matrix B B ℂ) (hH2 : H_2.IsHermitian)
    (V_12 : Matrix (A × B) (A × B) ℂ) (hV : V_12.IsHermitian)
    (β t w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w)
    (hV_ub : ((w : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - V_12).PosSemidef)
    (hV_lb : (V_12 + (w : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)).PosSemidef)
    (hnuc :
      let H := Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2 + V_12
      let K := physicalThermalAmplitude H β t
      let hK := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hV_ub hV_lb).2.2.2.1
      let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
      let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
      (∑ i : A × A, Real.sqrt (physicalTFDNormSq K *
        spectralDensityEigenvalues (physicalTFDReducedDensity K hK) i)) ≤
        Real.sqrt (Z_1 * Z_2) * Real.exp (w * ‖(Complex.ofReal (β / 2) + Complex.I * (t : ℂ))‖)) :
    let H := Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ) +
      Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2 + V_12
    let K := physicalThermalAmplitude H β t
    let hK := (jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hV_ub hV_lb).2.2.2.1
    let Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
    let Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
    let Z_12 := physicalTFDNormSq K
    let ρ_A := physicalTFDReducedDensity K hK
    let p := spectralDensityEigenvalues ρ_A
    let L := Real.exp ((‖(Complex.ofReal (β / 2) + Complex.I * (t : ℂ))‖ + β / 2) * w)
    (Z_12 : ℂ) = (NormedSpace.exp ((Complex.ofReal (-β)) • H)).trace ∧
    Real.exp (-β * w) * (Z_1 * Z_2) ≤ Z_12 ∧
    Z_12 ≤ Real.exp (β * w) * (Z_1 * Z_2) ∧
    Z_12 • ρ_A.matrix = physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ ∧
    (∀ n : ℕ, (spectralPowerSum p (n + 1) : ℂ) =
      (((Z_12 : ℂ)⁻¹) ^ (n + 1)) *
        (physicalReplicaTensor (n + 1) K *
          (physicalReplicaTensor (n + 1) K)ᴴ.submatrix
            (physicalPartialCycle A B (n + 1)) (physicalPartialCycle A B (n + 1))).trace) ∧
    (∑ i : A × A, Real.sqrt (p i)) ≤ L ∧
    (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
      HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s)
        (∑ i : A × A, replicaDerivTerm (p i) s₀) s₀) ∧
    HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s) (-(vonNeumannEntropy ρ_A.matrix : ℂ)) 1 ∧
    0 ≤ vonNeumannEntropy ρ_A.matrix ∧
    vonNeumannEntropy ρ_A.matrix ≤ 2 * Real.log L ∧
    (∀ K_deg : ℕ, 1 ≤ K_deg →
      0 ≤ vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ∧
      vonNeumannEntropy ρ_A.matrix - integerEntropyPoly K_deg (spectralPowerSum p) ≤
        L * Real.sqrt (Real.pi / (K_deg : ℝ))) := by
  dsimp only at hnuc ⊢
  obtain ⟨hH, hZ1, hZ2, hK_pos, hpart_lb, hpart_ub⟩ :=
    jt_tfd_coupled_own_partition_sandwich H_1 hH1 H_2 hH2 V_12 hV β t w hβ hw hV_ub hV_lb
  set H := Matrix.kroneckerMap (· * ·) H_1 (1 : Matrix B B ℂ) +
    Matrix.kroneckerMap (· * ·) (1 : Matrix A A ℂ) H_2 + V_12
  set K := physicalThermalAmplitude H β t
  set Z_1 := (NormedSpace.exp (Complex.ofReal (-β) • H_1)).trace.re
  set Z_2 := (NormedSpace.exp (Complex.ofReal (-β) • H_2)).trace.re
  set Z_12 := physicalTFDNormSq K
  set ρ_A := physicalTFDReducedDensity K hK_pos
  set p := spectralDensityEigenvalues ρ_A
  set abs_z := ‖(Complex.ofReal (β / 2) + Complex.I * (t : ℂ))‖
  set L := Real.exp ((abs_z + β / 2) * w)
  have hgibbs : (Z_12 : ℂ) = (NormedSpace.exp ((Complex.ofReal (-β)) • H)).trace :=
    physical_thermal_amplitude_gibbs H hH β t
  have hgram : Z_12 • ρ_A.matrix = physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ :=
    jt_tfd_physical_gram_realignment K hK_pos
  have hp_nn : ∀ i : A × A, 0 ≤ p i := fun i =>
    ρ_A.positive.eigenvalues_nonneg i
  have hp_sum : ∑ i : A × A, p i = 1 := by
    have htr := spectral_density_power_trace ρ_A 1
    simp only [spectralPowerSum, pow_one, ρ_A.trace_one, Complex.one_re] at htr
    exact htr
  have hcycle : ∀ n : ℕ, (spectralPowerSum p (n + 1) : ℂ) =
      (((Z_12 : ℂ)⁻¹) ^ (n + 1)) *
        (physicalReplicaTensor (n + 1) K *
          (physicalReplicaTensor (n + 1) K)ᴴ.submatrix
            (physicalPartialCycle A B (n + 1)) (physicalPartialCycle A B (n + 1))).trace := by
    intro n
    have hfold := physical_tfd_replica_fold K (Z_12 : ℂ) n
    have hρ_mat : ρ_A.matrix = (Z_12 : ℂ)⁻¹ • physicalTFDGram K := by
      ext i j; simp [ρ_A, physicalTFDReducedDensity, Z_12, Complex.real_smul]
    rw [← hρ_mat] at hfold
    rw [← hfold]
    have hreal : (spectralPowerSum p (n + 1) : ℂ) = (ρ_A.matrix ^ (n + 1)).trace := by
      let e := Unitary.conjStarAlgAut ℂ (Matrix (A × A) (A × A) ℂ) ρ_A.positive.isHermitian.eigenvectorUnitary
      let d : A × A → ℂ := Complex.ofReal ∘ p
      have hspec : ρ_A.matrix = e (diagonal d) := ρ_A.positive.isHermitian.spectral_theorem
      rw [hspec, ← map_pow]
      change _ = Matrix.trace (e ((diagonal d) ^ (n + 1)))
      unfold e
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
        one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp [d, spectralPowerSum, Complex.ofReal_sum, ← Complex.ofReal_pow]
    exact hreal
  obtain ⟨hL1, hsqrt_le⟩ := jt_tfd_nuclear_sqrt_bound p hp_nn Z_1 Z_2 Z_12 β w abs_z
    hZ1 hZ2 hK_pos hβ hw (norm_nonneg _) hpart_lb hnuc
  have hholo : ∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
      HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s)
        (∑ i : A × A, replicaDerivTerm (p i) s₀) s₀ := by
    intro s₀ _
    have hterm : ∀ i ∈ (Finset.univ : Finset (A × A)),
        HasDerivAt (replicaTerm (p i)) (replicaDerivTerm (p i) s₀) s₀ := by
      intro i _
      unfold replicaTerm replicaDerivTerm
      by_cases h0 : p i = 0
      · simp only [h0, ↓reduceIte]; exact hasDerivAt_const s₀ (0 : ℂ)
      · simp only [h0, ↓reduceIte]
        have hx_pos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm h0)
        have hne : (p i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
        have hcpow := (hasDerivAt_id s₀).const_cpow (Or.inl hne)
        rw [← Complex.ofReal_log hx_pos.le] at hcpow
        simpa only [mul_one, id_eq] using hcpow
    simpa using HasDerivAt.fun_sum hterm
  have hS_eq : spectralOrdinaryEntropy p = vonNeumannEntropy ρ_A.matrix :=
    spectral_density_entropy ρ_A
  have hderiv1 : HasDerivAt (fun s => ∑ i : A × A, replicaTerm (p i) s)
      (-(vonNeumannEntropy ρ_A.matrix : ℂ)) 1 := by
    have h1 := hholo 1 (by norm_num)
    have hsum_eq : (∑ i : A × A, replicaDerivTerm (p i) 1) = -(vonNeumannEntropy ρ_A.matrix : ℂ) := by
      rw [← hS_eq]; unfold spectralOrdinaryEntropy
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold replicaDerivTerm
      split_ifs with h0
      · simp [h0]
      · simp only [Complex.cpow_one, Complex.ofReal_neg, Complex.ofReal_mul]; ring
    rwa [hsum_eq] at h1
  obtain ⟨hS_nn, hS_ub⟩ := jt_tfd_entropy_le_two_log_nuclear p hp_nn hp_sum L hL1 hsqrt_le
  rw [hS_eq] at hS_nn hS_ub
  refine ⟨hgibbs, hpart_lb, hpart_ub, hgram, hcycle, hsqrt_le, hholo, hderiv1, hS_nn, hS_ub,
    fun K_deg hK_deg => ?_⟩
  rw [← hS_eq]
  exact jt_tfd_entropy_poly_from_moments_and_tail p hp_nn hp_sum L hsqrt_le K_deg hK_deg

#print axioms jt_tfd_nuclear_sqrt_bound
#print axioms jt_tfd_dyson_cap_tail_bound
#print axioms jt_tfd_dyson_cap_and_f22_error
#print axioms jt_tfd_noncomm_prod_error
#print axioms jt_tfd_entropy_le_two_log_nuclear
#print axioms jt_tfd_countable_replica_moment_hasDerivAt
#print axioms jt_tfd_countable_replica_deriv_at_one
#print axioms jt_tfd_scalar_entropy_poly_wallis_bound
#print axioms jt_tfd_entropy_poly_from_moments_and_tail
#print axioms jt_tfd_countable_entropy_poly_from_moments_and_tail
#print axioms jt_tfd_entropy_poly_precision_amplification
#print axioms jt_tfd_hoeffding_lemma
#print axioms jt_tfd_supplied_law_annealed_quenched_gap
#print axioms jt_tfd_supplied_law_deriv_at_one
#print axioms jt_tfd_coupled_own_partition_sandwich
#print axioms jt_tfd_physical_gram_realignment
#print axioms jt_tfd_trace_rescaling_blindness
#print axioms jt_tfd_physical_disk_cycle_entropy_return

end SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
