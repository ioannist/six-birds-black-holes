import SixBirdsBH.Access.ThermalCoolingHeralded
import SixBirdsBH.Access.ThermalHeatAlignedBranch
import SixBirdsBH.Replica.Gravitational.LogicalEmission
import SixBirdsBH.Replica.Gravitational.BohrKernelAndMomentReturn
import SixBirdsBH.Replica.Gravitational.BohrHardClipReturn
import SixBirdsBH.Replica.Gravitational.BohrDarkPlusReturn
import SixBirdsBH.Replica.Gravitational.BohrRawEdgeConditioning
import SixBirdsBH.Replica.Gravitational.BohrAiryRayleigh
import SixBirdsBH.Replica.Gravitational.BohrAiryTube
import SixBirdsBH.Replica.CanonicalQWeightCalibration
import SixBirdsBH.Replica.CanonicalQHalfAngleHeat
import SixBirdsBH.Closure.Approximate.ReceiverNumericCap
import SixBirdsBH.Singularity.C2.KerrCurvatureAndCarterODE
import SixBirdsBH.Singularity.C2.GlobalCausalBridges
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuum-Conditional Returns for Thermal Response, Logical Emission, Bohr Cooling, CQ Header Compilation, and Stationary Kerr Inextendibility

This module pushes the remaining paper-specific deductions for:
1. **`prop:thermal` (i)–(iii)** (`ThermalCoolingHeralded`, `ThermalHeatAlignedBranch`):
   - Explicit decomposition of the Hartle–Hawking seed bath-energy floor (`|η_μ| = η_c μ^{-44}`,
     `T_μ = η_c^{-1/2} μ^{22}`, where `η_μ² = |η_μ|^{1/2} (η_μ² T_μ)` identically):
     (a) standalone elementary Fejér spectral-window nonnegativity and `O(1 / (T δ))` tail bounds
     (`fejer_kernel_nonneg_and_tail_bound`) paired with the supplied continuum Fejér spectral error
     premise `hfejer` on `E_FGR`, and (b) Hilbert-space positive-semidefinite Cauchy–Schwarz Duhamel
     interference (`pos_semidef_energy_form_interference_bound`) paired with `E_FGR ≤ C₁ (η_μ² T_μ)`
     and the exact full-Fock `O(q²)` remainder bound `E_rem ≤ C₂ η_μ²` (matching `E_rem ≤ 192 q²`
     at `C₂ = 192`), deriving
     `|E_{B,HH} / (η_μ² T_μ) - E_FGR / (η_μ² T_μ)| ≤ 2 √C₁ √C₂ |η_μ|^{1/4} + C₂ |η_μ|^{1/2}`,
     `E_{B,HH} ≥ (r_*/8) η_c^{3/2} μ^{-70}`, and conserved-block cooling `Δ⟨H_R⟩ ≤ -E_{B,i}/2 < 0`
     with release-work domination for BOTH specified logical inputs (`p = 1/4` and `p = 1/3`);
   - Heat-aligned power-law decay-rate composition on `[0, exp(π² μ / 4)]` wired directly into
     asymptotic one-bit radiation entropy, uniform arbitrary-reference entanglement-breaking
     comparison, and decoded Bell-overlap ceiling `≤ 1/2 + ε / 2`;
   - One-flavour Ohmic outgoing polynomial-span and finite number-cutoff truncation wired directly
     into CPTP heralded completion, arbitrary-reference diamond error, and post-selected half-trace
     accuracy.
2. **`prop:emission` (i)–(iv)** (`LogicalEmission`):
   - Full-Fock Schrödinger-to-Markov cascade population transfer (`ε_wk ≤ (1/3) ε_acc²`) wired
     directly into orthogonal-stage purity bounds, multi-mark bin-margin invariance, and quadratic
     flagged terminal half-diamond bounds;
   - Finite-band cavity-to-lead two-step channel norm composition wired directly into
     reference-dimension-independent finite-code channel transfer.
3. **`prop:cooling` (i)/(iv)/(vi)** (`BohrRawEdgeConditioning`, `BohrAiryRayleigh`, `BohrAiryTube`,
   `BohrHardClipReturn`, `BohrKernelAndMomentReturn`, `BohrDarkPlusReturn`):
   - Genuine `ContDiff ℝ 4` global confining extension `bohrC4GlobalPotential` agreeing identically
     with `bohrRawPotential` on the full wall `[-b_q, b_q] ⊃ [-a_q, a_q]`, even, and growing to `+∞`
     at `±∞`;
   - `PublishedRMTEdgePackage` pinned LITERALLY to `bohrC4GlobalPotential (canonicalHeatQ lam) c_ext`
     with `hEdgeWeak` stated in the exact Wigner/BEY/RRV `(1 / π) √ell` normalization
     (`k = π^(2/3)`, scale `(π C_q)^(2/3) = π^(2/3) bohrRawQEdgeScale lam`), deriving BOTH the
     explicit `π^(-(2/3))` reflected-density / continuous-mapping conversion to `bohrRawSecondEdge lam 1`
     (with `Iio 0` invariance and `Iio (-π^(-(2/3)))` tail mass) AND the `exp(-430) / 9` drift-tube
     discharge (`BohrAiryTube.bohr_airy_wiener_tube`) into the `1 - exp(-430) / 12` fidelity limsup;
   - Law-backed common-draw ordered-limit package `PublishedRMTCoolingDrawPackage` on ONE ensemble
     draw `(z, O)`, ONE high-probability good-draw event `E_good D` (`μ D (E_good D) → 1`), and the
     canonical `q`-Hermite probability measure `bohrRawQProbabilityMeasure lam` (proved normalized to `1`
     via `canonical_q_circle_normalized`), wiring all three stages PLUS exact Stage-2-to-Stage-3
     generator and semigroup intertwining `(exp (t • L_q) F) (z(u)) = (exp (t • L_lam lam) f) u`
     (`bohr_stage2_to_stage3_generator_and_semigroup_intertwining`), inhabited by a non-Dirac
     canonical-measure CDF-quantile + `bohrMehlerBaseMatrix` unitary-DFT witness (`O ≠ 0`, exact zero
     row-`ℓ¹` error, vanishing ticks `δ_tick m = 1 / (m + 2) → 0⁺`), plus interval-conditioned
     DARK/PLUS returns.
4. **`prop:instance` (iii)** (`ReceiverNumericCap`):
   - Exact strict `{H, S, T, CX}` controlled native gate words (`CH`, `CS`, `CT` with 1 clean
     ancilla, `CCX`), exact `k_hdr`-bit classical-header multiplexer deriving explicit concrete
     `(G_prog, a_prog)` caps matching `fixedProgramGateCap` and `fixedProgramAncillaCap`, and the
     actual compiled-multiplexer CPTP channel `compiledMuxReceiverOutput` proved identically equal
     to `receiver256Output` for every reference `R` and state `X`, concluding the `≥ 767/1024` and
     `≥ 383/512 > 7/10` Bell-YES bounds directly on the compiled multiplexer output.
5. **`prop:stationary` (ii)** (`KerrCurvatureAndCarterODE`, `GlobalCausalBridges`):
   - Confined single-chart Cauchy endpoint theorem (both position and Kerr-geodesic ODE velocity
     limits in any compact `K ⊆ (allChart P a p).target`, plus non-vacuity and non-compactness
     controls), exact event-horizon radial Grönwall barrier with sharp escape control, and a
     concrete Kerr ingoing-EF (`fullMetric 1 M a`) causal-cone-to-radial-inequality theorem wired
     directly into the Grönwall barrier to prove future horizon non-escape `r(λ) ≤ r_+`.

All external continuum theorems (published RMT edge rigidity/universality and one-cut equilibrium
regularity, Ramírez–Rider–Virág orthogonal Rayleigh, infinite-dimensional QFT/spectral/Duhamel
estimates, curved-spacetime actuator bounds, and Lorentzian first-exit extraction) appear strictly as
explicit Lean theorem or structure hypotheses (zero custom axioms, zero `sorry`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).
-/

set_option autoImplicit false
noncomputable section

open Complex Filter MeasureTheory Matrix Finset Real Set Topology AddCircle
open SixBirdsBH.Replica SixBirdsBH.Replica.Scrambling SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.LogicalEmission
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsBH.Access.ThermalHeatAlignedBranch
open SixBirdsBH.Closure.Approximate.ReceiverNumericCap
open SixBirdsBH.Singularity.C2.GlobalCausalBridges SixBirdsBH.Singularity.C2.KerrCurvatureAndCarterODE
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsQGGR
open scoped BigOperators Matrix Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open scoped ComplexInnerProductSpace ENNReal NNReal

namespace SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn

/-! ============================================================================
    SECTION 1: `prop:thermal` (i)–(iii) PERTURBATIVE COOLING, HEAT-ALIGNED
    DECAY-RATE COMPOSITION, AND ONE-FLAVOUR OHMIC SPAN TRUNCATION
    ============================================================================ -/

section ThermalContinuumReturn

/-- Finite-time Fejér spectral window `F_T(ω) = 2 sin²(T ω / 2) / (π T ω²)` (with continuous
value `T / (2 π)` at `ω = 0`). -/
def fejerKernel (T ω : ℝ) : ℝ :=
  if ω = 0 then T / (2 * Real.pi)
  else 2 * (Real.sin (T * ω / 2)) ^ 2 / (Real.pi * T * ω ^ 2)

/-- Elementary nonnegativity, pointwise `O(1 / (T ω²))` envelope, and exact finite-interval
upper tail integral `∫_δ^R (2 / (π T ω²)) dω ≤ 2 / (π T δ)` for the finite-time Fejér kernel
(providing the `O(1 / (T_μ δ))` tail contribution balanced at `δ = T_μ^{-1/2} = |η_μ|^{1/4}`). -/
theorem fejer_kernel_nonneg_and_tail_bound {T : ℝ} (hT : 0 < T) :
    (∀ ω : ℝ, 0 ≤ fejerKernel T ω) ∧
    (∀ {δ ω : ℝ}, 0 < δ → δ ≤ |ω| →
      fejerKernel T ω ≤ 2 / (Real.pi * T * ω ^ 2) ∧
      2 / (Real.pi * T * ω ^ 2) ≤ 2 / (Real.pi * T * δ ^ 2)) ∧
    (∀ {δ R : ℝ}, 0 < δ → δ ≤ R →
      (∫ ω in δ..R, (2 / (Real.pi * T * ω ^ 2))) = (2 / (Real.pi * T)) * (δ⁻¹ - R⁻¹) ∧
      (∫ ω in δ..R, (2 / (Real.pi * T * ω ^ 2))) ≤ 2 / (Real.pi * T * δ)) := by
  refine ⟨fun ω => ?_, fun {δ ω} hδ hω => ?_, fun {δ R} hδ hδR => ?_⟩
  · unfold fejerKernel
    split_ifs <;> positivity
  · have hω_ne : ω ≠ 0 := by
      intro h0; subst h0; simp only [abs_zero] at hω; linarith
    have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω_ne
    have hsin : (Real.sin (T * ω / 2)) ^ 2 ≤ 1 := by
      have h1 := Real.abs_sin_le_one (T * ω / 2)
      nlinarith [sq_abs (Real.sin (T * ω / 2)), abs_nonneg (Real.sin (T * ω / 2))]
    have h1 : fejerKernel T ω ≤ 2 / (Real.pi * T * ω ^ 2) := by
      unfold fejerKernel
      rw [if_neg hω_ne]
      have hden : 0 < Real.pi * T * ω ^ 2 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hden.le
    have h2 : 2 / (Real.pi * T * ω ^ 2) ≤ 2 / (Real.pi * T * δ ^ 2) := by
      have hsq : δ ^ 2 ≤ ω ^ 2 := by
        rw [← sq_abs ω]; exact sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_abs]; exact hω)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hsq (by positivity))
    exact ⟨h1, h2⟩
  · have hEq : ∀ ω ∈ Set.uIcc δ R,
        HasDerivAt (fun x : ℝ => -(2 / (Real.pi * T)) * x⁻¹) (2 / (Real.pi * T * ω ^ 2)) ω := by
      intro ω hω
      rw [Set.uIcc_of_le hδR] at hω
      have hω_pos : 0 < ω := lt_of_lt_of_le hδ hω.1
      have hd : HasDerivAt (fun x : ℝ => x⁻¹) (-(ω ^ 2)⁻¹) ω := hasDerivAt_inv hω_pos.ne'
      have hmul := hd.const_mul (-(2 / (Real.pi * T)))
      convert hmul using 1
      field_simp [Real.pi_ne_zero, hT.ne', hω_pos.ne']
    have hcont : ContinuousOn (fun ω : ℝ => 2 / (Real.pi * T * ω ^ 2)) (Set.uIcc δ R) := by
      rw [Set.uIcc_of_le hδR]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun ω hω => ?_
      have hω_pos : 0 < ω := lt_of_lt_of_le hδ hω.1
      positivity
    have hint : (∫ ω in δ..R, (2 / (Real.pi * T * ω ^ 2))) = (2 / (Real.pi * T)) * (δ⁻¹ - R⁻¹) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hEq hcont.intervalIntegrable]
      ring
    refine ⟨hint, ?_⟩
    rw [hint]
    have hR_pos : 0 < R := lt_of_lt_of_le hδ hδR
    have hR_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
    calc (2 / (Real.pi * T)) * (δ⁻¹ - R⁻¹)
        ≤ (2 / (Real.pi * T)) * δ⁻¹ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 / (Real.pi * T * δ) := by field_simp [Real.pi_ne_zero, hT.ne', hδ.ne']

/-- **Positive-Semidefinite Energy-Form Duhamel Interference Bound (Hilbert-Space Cauchy–Schwarz):**
For ANY complex Hilbert space `ℋ`, ANY bounded self-adjoint positive-semidefinite bath Hamiltonian
`H_B : ℋ →L[ℂ] ℋ` (`H_B† = H_B`, `⟪x, H_B x⟫.re ≥ 0`), and ANY two vectors `ψ₁, ψ_full : ℋ`
with Duhamel remainder `ψ_rem := ψ_full - ψ₁`:
1. Real Cauchy–Schwarz on `H_B`: `|⟪ψ₁, H_B ψ_rem⟫.re| ≤ √(⟪ψ₁, H_B ψ₁⟫.re) * √(⟪ψ_rem, H_B ψ_rem⟫.re)`;
2. Exact quadratic expansion & interference bound:
   `|⟪ψ_full, H_B ψ_full⟫.re - ⟪ψ₁, H_B ψ₁⟫.re| ≤ 2 * √(⟪ψ₁, H_B ψ₁⟫.re) * √(⟪ψ_rem, H_B ψ_rem⟫.re) + ⟪ψ_rem, H_B ψ_rem⟫.re`. -/
theorem pos_semidef_energy_form_interference_bound
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (H_B : ℋ →L[ℂ] ℋ)
    (hHB_sa : ContinuousLinearMap.adjoint H_B = H_B)
    (hHB_pos : ∀ x : ℋ, 0 ≤ ⟪x, H_B x⟫.re)
    (ψ₁ ψ_full : ℋ) :
    let ψ_rem := ψ_full - ψ₁
    let E₁ := ⟪ψ₁, H_B ψ₁⟫.re
    let E_rem := ⟪ψ_rem, H_B ψ_rem⟫.re
    |⟪ψ₁, H_B ψ_rem⟫.re| ≤ Real.sqrt E₁ * Real.sqrt E_rem ∧
    |⟪ψ_full, H_B ψ_full⟫.re - E₁| ≤ 2 * Real.sqrt E₁ * Real.sqrt E_rem + E_rem := by
  dsimp only
  set ψ_rem := ψ_full - ψ₁
  set E₁ := ⟪ψ₁, H_B ψ₁⟫.re
  set E_rem := ⟪ψ_rem, H_B ψ_rem⟫.re
  set b := ⟪ψ₁, H_B ψ_rem⟫.re
  have hE₁_nn : 0 ≤ E₁ := hHB_pos ψ₁
  have hErem_nn : 0 ≤ E_rem := hHB_pos ψ_rem
  have hsym : ⟪ψ_rem, H_B ψ₁⟫.re = b := by
    have h1 : ⟪H_B ψ_rem, ψ₁⟫ = ⟪ψ_rem, H_B ψ₁⟫ := by
      have := ContinuousLinearMap.adjoint_inner_left H_B ψ₁ ψ_rem
      rw [hHB_sa] at this
      exact this
    have h2 : ⟪ψ₁, H_B ψ_rem⟫.re = ⟪H_B ψ_rem, ψ₁⟫.re := by
      rw [← inner_conj_symm (H_B ψ_rem) ψ₁]; exact (Complex.conj_re _).symm
    rw [← h1, ← h2]
  have hquad (t s : ℝ) : 0 ≤ t ^ 2 * E₁ + 2 * t * s * b + s ^ 2 * E_rem := by
    have hpos := hHB_pos ((t : ℂ) • ψ₁ + (s : ℂ) • ψ_rem)
    have hexp : ⟪(t : ℂ) • ψ₁ + (s : ℂ) • ψ_rem, H_B ((t : ℂ) • ψ₁ + (s : ℂ) • ψ_rem)⟫.re =
        t ^ 2 * E₁ + 2 * t * s * b + s ^ 2 * E_rem := by
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_ofReal, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, zero_mul]
      dsimp only [E₁, E_rem, b]
      rw [hsym]
      ring
    linarith
  have hcs : |b| ≤ Real.sqrt E₁ * Real.sqrt E_rem := by
    have hdisc : b ^ 2 ≤ E₁ * E_rem := by
      by_cases hE1 : E₁ = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * b + E_rem := fun t => by
          have := hquad t 1; rw [hE1] at this; linarith
        have hb0 : b = 0 := by
          by_contra hne
          have := hlin (-(E_rem + 1) / (2 * b))
          have hcancel : 2 * (-(E_rem + 1) / (2 * b)) * b = -(E_rem + 1) := by
            field_simp [hne]
          linarith
        rw [hb0, hE1]; norm_num
      · have hE1_pos : 0 < E₁ := lt_of_le_of_ne hE₁_nn (Ne.symm hE1)
        have hq := hquad (-b) E₁
        have hmul : 0 ≤ E₁ * (E₁ * E_rem - b ^ 2) := by linarith
        have := nonneg_of_mul_nonneg_right hmul hE1_pos
        linarith
    rw [← Real.sqrt_mul hE₁_nn, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  have hdecomp : ⟪ψ_full, H_B ψ_full⟫.re - E₁ = 2 * b + E_rem := by
    have hadd : ψ_full = ψ₁ + ψ_rem := by simp [ψ_rem]
    conv_lhs => rw [hadd]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    dsimp only [E₁, E_rem, b]
    rw [hsym]
    ring
  refine ⟨hcs, ?_⟩
  rw [hdecomp]
  calc |2 * b + E_rem| ≤ |2 * b| + |E_rem| := abs_add_le _ _
    _ = 2 * |b| + E_rem := by rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hErem_nn]
    _ ≤ 2 * (Real.sqrt E₁ * Real.sqrt E_rem) + E_rem := by linarith
    _ = 2 * Real.sqrt E₁ * Real.sqrt E_rem + E_rem := by ring

/-- **Decomposed Fejér + Duhamel Energy-Form Seed Floor (`prop:thermal` (i)):**
Separates the Hartle–Hawking normalized bath-energy lower bound into its TWO distinct physical
steps combined via the triangle inequality (keeping continuum JT–bath spectral/Duhamel estimates
explicit as typed premises; `fejer_kernel_nonneg_and_tail_bound` is a standalone elementary kernel
lemma and `hfejer` is a supplied continuum premise):
1. **Fejér finite-time spectral step (continuum premise):** `|E_FGR / (η_μ² T_μ) - R_{E,μ}| ≤ E_* μ^6 |η_μ|^{1/4}`;
2. **Duhamel full-Fock energy-form interference step at exact `O(q²)` remainder scaling:**
   at `|η_μ| = η_c μ^{-44}`, `T_μ = η_c^{-1/2} μ^{22}`, we have the exact identity
   `η_μ² = |η_μ|^{1/2} (η_μ² T_μ)` (so the written full-Fock bound `E_rem ≤ 192 q²` is literally
   `C₂ = 192` in `E_rem ≤ C₂ η_μ²`). From `|E_{B,HH} - E_FGR| ≤ 2 √E_FGR √E_rem + E_rem`
   (discharged on a Hilbert space by `pos_semidef_energy_form_interference_bound`),
   `E_FGR ≤ C₁ (η_μ² T_μ)`, and `E_rem ≤ C₂ η_μ²`, DERIVES
   `|E_{B,HH} / (η_μ² T_μ) - E_FGR / (η_μ² T_μ)| ≤ 2 √C₁ √C₂ |η_μ|^{1/4} + C₂ |η_μ|^{1/2}`;
3. Since `|η_μ|^{1/4} = η_c^{1/4} μ^{-11}` and `|η_μ|^{1/2} = η_c^{1/2} μ^{-22}` both decay
   strictly faster than `μ^{-4}`, explicit `μ` thresholds yield `E_{B,HH} ≥ (r_*/8) η_c^{3/2} μ^{-70}`
   for arbitrary `C₁, C₂ ≥ 0` (including `C₂ = 192`). -/
theorem thermal_perturbative_seed_floor
    (r_star E_star C₁ C₂ μ η_c η_μ T_μ R_E_μ E_FGR E_rem E_B_HH : ℝ)
    (hr : 0 < r_star) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ : 1 ≤ μ) (hηc : 0 < η_c)
    (hημ : |η_μ| = η_c * μ ^ (-44 : ℤ))
    (hTμ : T_μ = η_c ^ (-(1 : ℝ) / 2) * μ ^ (22 : ℤ))
    (hRE_floor : (r_star / 4) * μ ^ (-4 : ℤ) ≤ R_E_μ)
    (hfejer : |E_FGR / (η_μ ^ 2 * T_μ) - R_E_μ| ≤ E_star * μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4))
    (hEFGR_ub : E_FGR ≤ C₁ * (η_μ ^ 2 * T_μ))
    (hErem_ub : E_rem ≤ C₂ * η_μ ^ 2)
    (hduhamel : |E_B_HH - E_FGR| ≤ 2 * Real.sqrt E_FGR * Real.sqrt E_rem + E_rem)
    (hμ_fejer : 24 * E_star * η_c ^ ((1 : ℝ) / 4) / r_star ≤ μ)
    (hμ_cross : 48 * Real.sqrt C₁ * Real.sqrt C₂ * η_c ^ ((1 : ℝ) / 4) / r_star ≤ μ)
    (hμ_rem : 24 * C₂ * η_c ^ ((1 : ℝ) / 2) / r_star ≤ μ) :
    η_μ ^ 2 * T_μ = η_c ^ ((3 : ℝ) / 2) * μ ^ (-66 : ℤ) ∧
    η_μ ^ 2 = |η_μ| ^ ((1 : ℝ) / 2) * (η_μ ^ 2 * T_μ) ∧
    μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4) = η_c ^ ((1 : ℝ) / 4) * μ ^ (-5 : ℤ) ∧
    |η_μ| ^ ((1 : ℝ) / 4) = η_c ^ ((1 : ℝ) / 4) * μ ^ (-11 : ℤ) ∧
    |η_μ| ^ ((1 : ℝ) / 2) = η_c ^ ((1 : ℝ) / 2) * μ ^ (-22 : ℤ) ∧
    |E_B_HH / (η_μ ^ 2 * T_μ) - E_FGR / (η_μ ^ 2 * T_μ)| ≤
      2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) + C₂ * |η_μ| ^ ((1 : ℝ) / 2) ∧
    |E_B_HH / (η_μ ^ 2 * T_μ) - R_E_μ| ≤
      (E_star * μ ^ (6 : ℤ) + 2 * Real.sqrt C₁ * Real.sqrt C₂) * |η_μ| ^ ((1 : ℝ) / 4) +
        C₂ * |η_μ| ^ ((1 : ℝ) / 2) ∧
    (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_B_HH := by
  have hμ_pos : 0 < μ := by linarith
  have hημ_sq : η_μ ^ 2 = η_c ^ 2 * μ ^ (-88 : ℤ) := by
    rw [← sq_abs η_μ, hημ, mul_pow, ← zpow_natCast (μ ^ (-44 : ℤ)) 2, ← _root_.zpow_mul]
    norm_num
  have hηc_pow : η_c ^ 2 * η_c ^ (-(1 : ℝ) / 2) = η_c ^ ((3 : ℝ) / 2) := by
    rw [show η_c ^ 2 = η_c ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hηc]
    norm_num
  have hlead_prod : η_μ ^ 2 * T_μ = η_c ^ ((3 : ℝ) / 2) * μ ^ (-66 : ℤ) := by
    rw [hημ_sq, hTμ]
    calc (η_c ^ 2 * μ ^ (-88 : ℤ)) * (η_c ^ (-(1 : ℝ) / 2) * μ ^ (22 : ℤ))
        = (η_c ^ 2 * η_c ^ (-(1 : ℝ) / 2)) * (μ ^ (-88 : ℤ) * μ ^ (22 : ℤ)) := by ring
      _ = η_c ^ ((3 : ℝ) / 2) * μ ^ (-66 : ℤ) := by
          rw [hηc_pow, ← zpow_add₀ hμ_pos.ne']; norm_num
  have hlead_pos : 0 < η_μ ^ 2 * T_μ := by rw [hlead_prod]; positivity
  have hq14_raw : |η_μ| ^ ((1 : ℝ) / 4) = η_c ^ ((1 : ℝ) / 4) * μ ^ (-11 : ℤ) := by
    rw [hημ, Real.mul_rpow hηc.le (zpow_nonneg hμ_pos.le _),
      ← Real.rpow_intCast μ (-44 : ℤ), ← Real.rpow_mul hμ_pos.le]
    have hmul : ((-44 : ℤ) : ℝ) * ((1 : ℝ) / 4) = (-11 : ℤ) := by norm_num
    rw [hmul, Real.rpow_intCast]
  have hq14 : μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4) = η_c ^ ((1 : ℝ) / 4) * μ ^ (-5 : ℤ) := by
    rw [hq14_raw]
    calc μ ^ (6 : ℤ) * (η_c ^ ((1 : ℝ) / 4) * μ ^ (-11 : ℤ))
        = η_c ^ ((1 : ℝ) / 4) * (μ ^ (6 : ℤ) * μ ^ (-11 : ℤ)) := by ring
      _ = η_c ^ ((1 : ℝ) / 4) * μ ^ (-5 : ℤ) := by
          rw [← zpow_add₀ hμ_pos.ne']; norm_num
  have hq12 : |η_μ| ^ ((1 : ℝ) / 2) = η_c ^ ((1 : ℝ) / 2) * μ ^ (-22 : ℤ) := by
    rw [hημ, Real.mul_rpow hηc.le (zpow_nonneg hμ_pos.le _),
      ← Real.rpow_intCast μ (-44 : ℤ), ← Real.rpow_mul hμ_pos.le]
    have hmul : ((-44 : ℤ) : ℝ) * ((1 : ℝ) / 2) = (-22 : ℤ) := by norm_num
    rw [hmul, Real.rpow_intCast]
  have hq12_T : |η_μ| ^ ((1 : ℝ) / 2) * T_μ = 1 := by
    rw [hq12, hTμ]
    calc (η_c ^ ((1 : ℝ) / 2) * μ ^ (-22 : ℤ)) * (η_c ^ (-(1 : ℝ) / 2) * μ ^ (22 : ℤ))
        = (η_c ^ ((1 : ℝ) / 2) * η_c ^ (-(1 : ℝ) / 2)) * (μ ^ (-22 : ℤ) * μ ^ (22 : ℤ)) := by ring
      _ = 1 := by
          rw [← Real.rpow_add hηc, ← zpow_add₀ hμ_pos.ne']
          norm_num
  have hrem_scale : η_μ ^ 2 = |η_μ| ^ ((1 : ℝ) / 2) * (η_μ ^ 2 * T_μ) := by
    calc η_μ ^ 2 = η_μ ^ 2 * (|η_μ| ^ ((1 : ℝ) / 2) * T_μ) := by rw [hq12_T, mul_one]
      _ = |η_μ| ^ ((1 : ℝ) / 2) * (η_μ ^ 2 * T_μ) := by ring
  have hErem_scaled : E_rem ≤ C₂ * |η_μ| ^ ((1 : ℝ) / 2) * (η_μ ^ 2 * T_μ) := by
    calc E_rem ≤ C₂ * η_μ ^ 2 := hErem_ub
      _ = C₂ * |η_μ| ^ ((1 : ℝ) / 2) * (η_μ ^ 2 * T_μ) := by
          conv_lhs => rw [hrem_scale]
          ring
  have hsqrt_q12 : Real.sqrt (|η_μ| ^ ((1 : ℝ) / 2)) = |η_μ| ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have hduhamel_norm : |E_B_HH / (η_μ ^ 2 * T_μ) - E_FGR / (η_μ ^ 2 * T_μ)| ≤
      2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) + C₂ * |η_μ| ^ ((1 : ℝ) / 2) := by
    rw [← sub_div, abs_div, abs_of_pos hlead_pos, div_le_iff₀ hlead_pos]
    have h1 : Real.sqrt E_FGR ≤ Real.sqrt C₁ * Real.sqrt (η_μ ^ 2 * T_μ) := by
      rw [← Real.sqrt_mul hC₁]; exact Real.sqrt_le_sqrt hEFGR_ub
    have h2 : Real.sqrt E_rem ≤ Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) * Real.sqrt (η_μ ^ 2 * T_μ) := by
      rw [← hsqrt_q12, ← Real.sqrt_mul hC₂,
        ← Real.sqrt_mul (mul_nonneg hC₂ (Real.rpow_nonneg (abs_nonneg _) _))]
      exact Real.sqrt_le_sqrt hErem_scaled
    have hcross : 2 * Real.sqrt E_FGR * Real.sqrt E_rem ≤
        2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) * (η_μ ^ 2 * T_μ) := by
      have hmul := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      calc 2 * Real.sqrt E_FGR * Real.sqrt E_rem
          = 2 * (Real.sqrt E_FGR * Real.sqrt E_rem) := by ring
        _ ≤ 2 * ((Real.sqrt C₁ * Real.sqrt (η_μ ^ 2 * T_μ)) *
              (Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) * Real.sqrt (η_μ ^ 2 * T_μ))) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = 2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) *
              (Real.sqrt (η_μ ^ 2 * T_μ) * Real.sqrt (η_μ ^ 2 * T_μ)) := by ring
        _ = 2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) * (η_μ ^ 2 * T_μ) := by
            rw [Real.mul_self_sqrt hlead_pos.le]
    calc |E_B_HH - E_FGR| ≤ 2 * Real.sqrt E_FGR * Real.sqrt E_rem + E_rem := hduhamel
      _ ≤ 2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) * (η_μ ^ 2 * T_μ) +
            C₂ * |η_μ| ^ ((1 : ℝ) / 2) * (η_μ ^ 2 * T_μ) := add_le_add hcross hErem_scaled
      _ = (2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) +
            C₂ * |η_μ| ^ ((1 : ℝ) / 2)) * (η_μ ^ 2 * T_μ) := by ring
  have htri : |E_B_HH / (η_μ ^ 2 * T_μ) - R_E_μ| ≤
      (E_star * μ ^ (6 : ℤ) + 2 * Real.sqrt C₁ * Real.sqrt C₂) * |η_μ| ^ ((1 : ℝ) / 4) +
        C₂ * |η_μ| ^ ((1 : ℝ) / 2) := by
    have hsplit : E_B_HH / (η_μ ^ 2 * T_μ) - R_E_μ =
        (E_B_HH / (η_μ ^ 2 * T_μ) - E_FGR / (η_μ ^ 2 * T_μ)) + (E_FGR / (η_μ ^ 2 * T_μ) - R_E_μ) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hterm1 : E_star * (η_c ^ ((1 : ℝ) / 4) * μ ^ (-5 : ℤ)) ≤ (r_star / 24) * μ ^ (-4 : ℤ) := by
    have hsplit : μ ^ (-5 : ℤ) = μ ^ (-1 : ℤ) * μ ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hμ_pos.ne']; norm_num
    have hcoeff : E_star * η_c ^ ((1 : ℝ) / 4) * μ ^ (-1 : ℤ) ≤ r_star / 24 := by
      rw [_root_.zpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hμ_pos]
      have h2 := (div_le_iff₀ hr).mp hμ_fejer
      linarith
    rw [hsplit]
    calc E_star * (η_c ^ ((1 : ℝ) / 4) * (μ ^ (-1 : ℤ) * μ ^ (-4 : ℤ)))
        = (E_star * η_c ^ ((1 : ℝ) / 4) * μ ^ (-1 : ℤ)) * μ ^ (-4 : ℤ) := by ring
      _ ≤ (r_star / 24) * μ ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg hμ_pos.le _)
  have hterm2 : 2 * Real.sqrt C₁ * Real.sqrt C₂ * (η_c ^ ((1 : ℝ) / 4) * μ ^ (-11 : ℤ)) ≤
      (r_star / 24) * μ ^ (-4 : ℤ) := by
    have hsplit : μ ^ (-11 : ℤ) = μ ^ (-7 : ℤ) * μ ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hμ_pos.ne']; norm_num
    have hμ7_le : μ ^ (-7 : ℤ) ≤ μ ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hμ (by decide : (-7 : ℤ) ≤ -1)
    have hcoeff : 2 * Real.sqrt C₁ * Real.sqrt C₂ * η_c ^ ((1 : ℝ) / 4) * μ ^ (-7 : ℤ) ≤ r_star / 24 := by
      have h1 : 2 * Real.sqrt C₁ * Real.sqrt C₂ * η_c ^ ((1 : ℝ) / 4) * μ ^ (-1 : ℤ) ≤ r_star / 24 := by
        rw [_root_.zpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hμ_pos]
        have h2 := (div_le_iff₀ hr).mp hμ_cross
        linarith
      exact (mul_le_mul_of_nonneg_left hμ7_le (by positivity)).trans h1
    rw [hsplit]
    calc 2 * Real.sqrt C₁ * Real.sqrt C₂ * (η_c ^ ((1 : ℝ) / 4) * (μ ^ (-7 : ℤ) * μ ^ (-4 : ℤ)))
        = (2 * Real.sqrt C₁ * Real.sqrt C₂ * η_c ^ ((1 : ℝ) / 4) * μ ^ (-7 : ℤ)) * μ ^ (-4 : ℤ) := by ring
      _ ≤ (r_star / 24) * μ ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg hμ_pos.le _)
  have hterm3 : C₂ * (η_c ^ ((1 : ℝ) / 2) * μ ^ (-22 : ℤ)) ≤ (r_star / 24) * μ ^ (-4 : ℤ) := by
    have hsplit : μ ^ (-22 : ℤ) = μ ^ (-18 : ℤ) * μ ^ (-4 : ℤ) := by
      rw [← zpow_add₀ hμ_pos.ne']; norm_num
    have hμ18_le : μ ^ (-18 : ℤ) ≤ μ ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hμ (by decide : (-18 : ℤ) ≤ -1)
    have hcoeff : C₂ * η_c ^ ((1 : ℝ) / 2) * μ ^ (-18 : ℤ) ≤ r_star / 24 := by
      have h1 : C₂ * η_c ^ ((1 : ℝ) / 2) * μ ^ (-1 : ℤ) ≤ r_star / 24 := by
        rw [_root_.zpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hμ_pos]
        have h2 := (div_le_iff₀ hr).mp hμ_rem
        linarith
      exact (mul_le_mul_of_nonneg_left hμ18_le (by positivity)).trans h1
    rw [hsplit]
    calc C₂ * (η_c ^ ((1 : ℝ) / 2) * (μ ^ (-18 : ℤ) * μ ^ (-4 : ℤ)))
        = (C₂ * η_c ^ ((1 : ℝ) / 2) * μ ^ (-18 : ℤ)) * μ ^ (-4 : ℤ) := by ring
      _ ≤ (r_star / 24) * μ ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right hcoeff (zpow_nonneg hμ_pos.le _)
  have herr_le :
      (E_star * μ ^ (6 : ℤ) + 2 * Real.sqrt C₁ * Real.sqrt C₂) * |η_μ| ^ ((1 : ℝ) / 4) +
        C₂ * |η_μ| ^ ((1 : ℝ) / 2) ≤ (r_star / 8) * μ ^ (-4 : ℤ) := by
    have hexp : (E_star * μ ^ (6 : ℤ) + 2 * Real.sqrt C₁ * Real.sqrt C₂) * |η_μ| ^ ((1 : ℝ) / 4) +
          C₂ * |η_μ| ^ ((1 : ℝ) / 2) =
        E_star * (μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4)) +
        2 * Real.sqrt C₁ * Real.sqrt C₂ * |η_μ| ^ ((1 : ℝ) / 4) +
        C₂ * |η_μ| ^ ((1 : ℝ) / 2) := by ring
    rw [hexp, hq14, hq14_raw, hq12]
    linarith
  have hnorm_lo : (r_star / 8) * μ ^ (-4 : ℤ) ≤ E_B_HH / (η_μ ^ 2 * T_μ) := by
    have habs := (abs_le.mp htri).1
    linarith
  have hEB_lo : (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_B_HH := by
    have hmul := (le_div_iff₀ hlead_pos).mp hnorm_lo
    rw [hlead_prod] at hmul
    have hcomb : (r_star / 8) * μ ^ (-4 : ℤ) * (η_c ^ ((3 : ℝ) / 2) * μ ^ (-66 : ℤ)) =
        (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) := by
      calc (r_star / 8) * μ ^ (-4 : ℤ) * (η_c ^ ((3 : ℝ) / 2) * μ ^ (-66 : ℤ))
          = (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * (μ ^ (-4 : ℤ) * μ ^ (-66 : ℤ)) := by ring
        _ = (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) := by
            rw [← zpow_add₀ hμ_pos.ne']; norm_num
    linarith
  exact ⟨hlead_prod, hrem_scale, hq14, hq14_raw, hq12, hduhamel_norm, htri, hEB_lo⟩

/-- Decomposed Fejér + Hilbert-space Duhamel Hartle–Hawking seed floor wired directly into
conserved-block bath-energy dominance and strict right-energy cooling (`prop:thermal` (i)):
discharges the Duhamel energy-form interference bound directly via
`pos_semidef_energy_form_interference_bound` on `(H_B, ψ₁, U ψ_HH)`, combines it with the supplied
continuum Fejér spectral error premise `hfejer` and exact `O(q²)` remainder bound `E_rem ≤ C₂ η_μ²`
via `thermal_perturbative_seed_floor`, and plugs into
`ThermalCoolingHeralded.thermal_conserved_block_bath_floor` and
`ThermalCoolingHeralded.thermal_cooling_and_release_work` to deduce `Δ⟨H_R⟩ ≤ -E_{B,i}/2 < 0` for
any conserved-block weight `p ∈ [1/4, 1]` (covering both `p = 1/4` and `p = 1/3`). -/
theorem thermal_perturbative_seed_floor_and_conserved_cooling
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (P H_B U : ℋ →L[ℂ] ℋ)
    (hP_sa : ContinuousLinearMap.adjoint P = P)
    (hHB_sa : ContinuousLinearMap.adjoint H_B = H_B)
    (hHB_comm : P ∘L H_B = H_B ∘L P)
    (hHB_pos : ∀ x : ℋ, 0 ≤ ⟪x, H_B x⟫.re)
    (hU_comm : P ∘L U = U ∘L P)
    (ψ_HH ψ_perp ψ₁ : ℋ) (hHH_blk : P ψ_HH = ψ_HH) (hperp_blk : P ψ_perp = 0)
    (r_star E_star C₁ C₂ c_g μ η_c η_μ T_μ R_E_μ : ℝ)
    (hr : 0 < r_star) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcg : 0 < c_g) (hμ : 1 ≤ μ) (hηc_pos : 0 < η_c)
    (hηc_ub : η_c ≤ (r_star / (512 * c_g ^ 2)) ^ 2)
    (hημ : |η_μ| = η_c * μ ^ (-44 : ℤ))
    (hTμ : T_μ = η_c ^ (-(1 : ℝ) / 2) * μ ^ (22 : ℤ))
    (hRE_floor : (r_star / 4) * μ ^ (-4 : ℤ) ≤ R_E_μ)
    (hfejer : |⟪ψ₁, H_B ψ₁⟫.re / (η_μ ^ 2 * T_μ) - R_E_μ| ≤ E_star * μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4))
    (hEFGR_ub : ⟪ψ₁, H_B ψ₁⟫.re ≤ C₁ * (η_μ ^ 2 * T_μ))
    (hErem_ub : ⟪U ψ_HH - ψ₁, H_B (U ψ_HH - ψ₁)⟫.re ≤ C₂ * η_μ ^ 2)
    (hμ_fejer : 24 * E_star * η_c ^ ((1 : ℝ) / 4) / r_star ≤ μ)
    (hμ_cross : 48 * Real.sqrt C₁ * Real.sqrt C₂ * η_c ^ ((1 : ℝ) / 4) / r_star ≤ μ)
    (hμ_rem : 24 * C₂ * η_c ^ ((1 : ℝ) / 2) / r_star ≤ μ)
    (p V_exp H_R_init H_R_final : ℝ)
    (hp_lo : (1 / 4 : ℝ) ≤ p) (hp_hi : p ≤ 1)
    (hdom :
      let ψ : ℋ := ((Real.sqrt p : ℝ) : ℂ) • ψ_HH + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ψ_perp
      |η_μ * V_exp| ≤ 2 * |η_μ| * c_g * Real.sqrt ⟪U ψ, H_B (U ψ)⟫.re)
    (hcons :
      let ψ : ℋ := ((Real.sqrt p : ℝ) : ℂ) • ψ_HH + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ψ_perp
      H_R_final + ⟪U ψ, H_B (U ψ)⟫.re + η_μ * V_exp = H_R_init) :
    let ψ : ℋ := ((Real.sqrt p : ℝ) : ℂ) • ψ_HH + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ψ_perp
    let E_Bi : ℝ := ⟪U ψ, H_B (U ψ)⟫.re
    (r_star / 8) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ ⟪U ψ_HH, H_B (U ψ_HH)⟫.re ∧
    (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_Bi ∧
    0 < E_Bi ∧
    16 * c_g ^ 2 ≤ E_Bi / η_μ ^ 2 ∧
    |-η_μ * V_exp| ≤ E_Bi / 2 ∧
    H_R_final - H_R_init ≤ -E_Bi / 2 ∧
    H_R_final - H_R_init < 0 := by
  dsimp only
  have hduhamel := (pos_semidef_energy_form_interference_bound H_B hHB_sa hHB_pos ψ₁ (U ψ_HH)).2
  have hseed := (thermal_perturbative_seed_floor r_star E_star C₁ C₂ μ η_c η_μ T_μ R_E_μ
    ⟪ψ₁, H_B ψ₁⟫.re ⟪U ψ_HH - ψ₁, H_B (U ψ_HH - ψ₁)⟫.re ⟪U ψ_HH, H_B (U ψ_HH)⟫.re
    hr hC₁ hC₂ hμ hηc_pos hημ hTμ hRE_floor hfejer
    hEFGR_ub hErem_ub hduhamel hμ_fejer hμ_cross hμ_rem).2.2.2.2.2.2.2
  have hblk := (thermal_conserved_block_bath_floor P H_B U hP_sa hHB_comm hHB_pos hU_comm
    ψ_HH ψ_perp hHH_blk hperp_blk p (by linarith) hp_hi).2
  have hcool := thermal_cooling_and_release_work r_star c_g μ η_c η_μ p
    ⟪U ψ_HH, H_B (U ψ_HH)⟫.re
    ⟪U (((Real.sqrt p : ℝ) : ℂ) • ψ_HH + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ψ_perp),
      H_B (U (((Real.sqrt p : ℝ) : ℂ) • ψ_HH + ((Real.sqrt (1 - p) : ℝ) : ℂ) • ψ_perp))⟫.re
    V_exp H_R_init H_R_final hr hcg hμ hηc_pos hηc_ub hημ hp_lo hseed hblk hdom hcons
  exact ⟨hseed, hcool.1, hcool.2.1, hcool.2.2.1, hcool.2.2.2.2.1,
    hcool.2.2.2.2.2.1, hcool.2.2.2.2.2.2⟩

/-- Non-vacuity witness (for BOTH specified logical inputs `p = 1/4` and `p = 1/3` at the exact
written remainder constant `C₂ = 192`, `E_rem = 192 η_μ² > 0`) and sharp threshold control for the
decomposed Fejér + Duhamel seed floor `thermal_perturbative_seed_floor`. -/
theorem thermal_perturbative_cooling_nonvacuous_and_control :
    (∃ (r_star E_star C₁ C₂ c_g μ η_c η_μ T_μ R_E_μ E_FGR E_rem E_B_HH : ℝ),
      0 < r_star ∧ 0 < E_star ∧ 0 ≤ C₁ ∧ C₂ = 192 ∧
      0 < c_g ∧ 1 ≤ μ ∧ 0 < η_c ∧
      η_c ≤ (r_star / (512 * c_g ^ 2)) ^ 2 ∧
      |η_μ| = η_c * μ ^ (-44 : ℤ) ∧
      T_μ = η_c ^ (-(1 : ℝ) / 2) * μ ^ (22 : ℤ) ∧
      (r_star / 4) * μ ^ (-4 : ℤ) ≤ R_E_μ ∧
      |E_FGR / (η_μ ^ 2 * T_μ) - R_E_μ| ≤ E_star * μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4) ∧
      0 ≤ E_FGR ∧ 0 < E_rem ∧
      E_FGR ≤ C₁ * (η_μ ^ 2 * T_μ) ∧
      E_rem = C₂ * η_μ ^ 2 ∧
      |E_B_HH - E_FGR| ≤ 2 * Real.sqrt E_FGR * Real.sqrt E_rem + E_rem ∧
      24 * E_star * η_c ^ ((1 : ℝ) / 4) / r_star ≤ μ ∧
      48 * Real.sqrt C₁ * Real.sqrt C₂ * η_c ^ ((1 : ℝ) / 4) / r_star ≤ μ ∧
      24 * C₂ * η_c ^ ((1 : ℝ) / 2) / r_star ≤ μ ∧
      (∀ p ∈ ({(1 / 4 : ℝ), (1 / 3 : ℝ)} : Set ℝ),
        let E_Bi := p * E_B_HH
        (r_star / 32) * η_c ^ ((3 : ℝ) / 2) * μ ^ (-70 : ℤ) ≤ E_Bi ∧
        0 < E_Bi ∧ (-E_Bi) - 0 ≤ -E_Bi / 2 ∧ (-E_Bi) - 0 < 0)) ∧
    (∀ (r_star η_c : ℝ), 0 < r_star → 0 < η_c →
      let η_μ := η_c * (1 : ℝ) ^ (-44 : ℤ)
      let E_star := r_star / (2 * η_c ^ ((1 : ℝ) / 4))
      (r_star / 4) * (1 : ℝ) ^ (-4 : ℤ) -
        ((E_star * (1 : ℝ) ^ (6 : ℤ) + 2 * Real.sqrt 1 * Real.sqrt 192) * |η_μ| ^ ((1 : ℝ) / 4) +
          192 * |η_μ| ^ ((1 : ℝ) / 2)) < 0) := by
  constructor
  · let η_c : ℝ := (1 / 512 : ℝ) ^ 2
    let μ : ℝ := 5000
    let η_μ : ℝ := η_c * μ ^ (-44 : ℤ)
    let T_μ : ℝ := η_c ^ (-(1 : ℝ) / 2) * μ ^ (22 : ℤ)
    let R_E_μ : ℝ := (1 / 4 : ℝ) * μ ^ (-4 : ℤ)
    let E_FGR : ℝ := R_E_μ * (η_μ ^ 2 * T_μ)
    let E_rem : ℝ := 192 * η_μ ^ 2
    let E_B_HH : ℝ := E_FGR
    have hηc_pos : 0 < η_c := by dsimp [η_c]; positivity
    have hμ_ge1 : 1 ≤ μ := by dsimp [μ]; norm_num
    have hημ_pos : 0 < η_μ := by dsimp [η_μ, μ]; positivity
    have hημ : |η_μ| = η_c * μ ^ (-44 : ℤ) := abs_of_pos hημ_pos
    have hηc12 : η_c ^ ((1 : ℝ) / 2) = 1 / 512 := by
      dsimp [η_c]
      rw [← Real.rpow_natCast (1 / 512 : ℝ) 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 512)]
      norm_num
    have hηc14_le : η_c ^ ((1 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one hηc_pos.le (by dsimp [η_c]; norm_num) (by norm_num)
    have hsqrt192 : Real.sqrt (192 : ℝ) ≤ 14 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hμ_fejer : 24 * (1 : ℝ) * η_c ^ ((1 : ℝ) / 4) / 1 ≤ μ := by dsimp [μ]; linarith
    have hμ_cross : 48 * Real.sqrt (1 : ℝ) * Real.sqrt (192 : ℝ) * η_c ^ ((1 : ℝ) / 4) / 1 ≤ μ := by
      rw [Real.sqrt_one]; dsimp [μ]
      have h1 : 48 * 1 * Real.sqrt (192 : ℝ) * η_c ^ ((1 : ℝ) / 4) ≤ 48 * 1 * 14 * 1 := by
        gcongr
      linarith
    have hμ_rem : 24 * (192 : ℝ) * η_c ^ ((1 : ℝ) / 2) / 1 ≤ μ := by
      rw [hηc12]; dsimp [μ]; norm_num
    have hlead_pos : 0 < η_μ ^ 2 * T_μ := by dsimp [T_μ, μ]; positivity
    have hfejer : |E_FGR / (η_μ ^ 2 * T_μ) - R_E_μ| ≤ 1 * μ ^ (6 : ℤ) * |η_μ| ^ ((1 : ℝ) / 4) := by
      dsimp [E_FGR]; rw [mul_div_cancel_right₀ _ hlead_pos.ne', sub_self, abs_zero]; positivity
    have hRE_le1 : R_E_μ ≤ 1 := by
      have hμ4 : μ ^ (-4 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hμ_ge1 (by decide)
      dsimp [R_E_μ]; linarith
    have hEFGR_ub : E_FGR ≤ 1 * (η_μ ^ 2 * T_μ) :=
      mul_le_mul_of_nonneg_right hRE_le1 hlead_pos.le
    have hduhamel : |E_B_HH - E_FGR| ≤ 2 * Real.sqrt E_FGR * Real.sqrt E_rem + E_rem := by
      dsimp [E_B_HH]; rw [sub_self, abs_zero]; positivity
    have hseed := (thermal_perturbative_seed_floor 1 1 1 192 μ η_c η_μ T_μ R_E_μ E_FGR E_rem E_B_HH
      zero_lt_one zero_le_one (by norm_num) hμ_ge1 hηc_pos
      hημ rfl le_rfl hfejer hEFGR_ub le_rfl hduhamel hμ_fejer hμ_cross hμ_rem).2.2.2.2.2.2.2
    refine ⟨1, 1, 1, 192, 1, μ, η_c, η_μ, T_μ, R_E_μ, E_FGR, E_rem, E_B_HH,
      zero_lt_one, zero_lt_one, zero_le_one, rfl,
      zero_lt_one, hμ_ge1, hηc_pos, by dsimp [η_c]; norm_num,
      hημ, rfl, le_rfl, hfejer, by dsimp [E_FGR, R_E_μ, μ]; positivity, by dsimp [E_rem]; positivity,
      hEFGR_ub, rfl, hduhamel, hμ_fejer, hμ_cross, hμ_rem, ?_⟩
    intro p hp
    have hp_lo : (1 / 4 : ℝ) ≤ p := by rcases hp with rfl | rfl <;> norm_num
    have hcool := thermal_cooling_and_release_work 1 1 μ η_c η_μ p E_B_HH (p * E_B_HH) 0 0 (-(p * E_B_HH))
      zero_lt_one zero_lt_one hμ_ge1 hηc_pos (by dsimp [η_c]; norm_num) hημ hp_lo hseed le_rfl
      (by simp; positivity) (by ring)
    exact ⟨hcool.1, hcool.2.1, hcool.2.2.2.2.2.1, hcool.2.2.2.2.2.2⟩
  · intro r_star η_c hr hηc
    dsimp only
    rw [_root_.one_zpow, _root_.one_zpow, _root_.one_zpow, mul_one, mul_one, mul_one, abs_of_pos hηc]
    have hη14_pos : 0 < η_c ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hηc _
    have hη12_pos : 0 < η_c ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hηc _
    have hcancel : r_star / (2 * η_c ^ ((1 : ℝ) / 4)) * η_c ^ ((1 : ℝ) / 4) = r_star / 2 := by
      field_simp [hη14_pos.ne']
    have hcross_nn : 0 ≤ 2 * Real.sqrt 1 * Real.sqrt 192 * η_c ^ ((1 : ℝ) / 4) := by positivity
    nlinarith [hcancel, hη12_pos, hcross_nn]

/-- Heat-aligned continuum power-law decay-rate composition (`prop:thermal` (ii)):
from explicit power-law continuum decay bounds (`α > 0`, `C₁, C₂, C₃ ≥ 0`):
- `|p0(μ) - 1/2| ≤ C₁ μ^{-α}` and `cohSq(μ) ≤ C₂ μ^{-α}` at the candidate clock, and
- `‖Φ_00(μ,t) - σ_0(μ,t)‖₁ ≤ C₃ μ^{-α}`, `‖Φ_11(μ,t) - σ_1(μ,t)‖₁ ≤ C₃ μ^{-α}`,
  `‖Φ_01(μ,t)‖₁ ≤ C₃ μ^{-α}` uniformly on `[0, exp(π² μ / 4)]`,
wires directly into `ThermalHeatAlignedBranch.thermal_vac_coherence_asymptotic_one_bit`,
`ThermalHeatAlignedBranch.thermal_heat_aligned_uniform_exp_window_return`, and
`ThermalHeatAlignedBranch.thermal_decoded_heat_aligned_bell_overlap_bound` to prove:
1. Asymptotic one-bit radiation entropy floor `vonNeumannEntropy (ρ μ) ≥ log 2 - ε`;
2. Every polynomial clock `C_clk μ^p` eventually lies inside `[0, exp(π² μ / 4)]`;
3. Uniform arbitrary-reference EB channel distance `≤ ε` (with and without any CPTP decoder) AND
   uniform decoded Bell-overlap ceiling `≤ 1/2 + ε / 2` over all `t ∈ [0, exp(π² μ / 4)]` and every
   qubit CPTP radiation-only decoder. -/
theorem thermal_heat_aligned_decay_rate_one_bit_and_bell_return
    (B : ℝ → Type) [∀ μ, Fintype (B μ)] [∀ μ, DecidableEq (B μ)]
    (ρ_cand : ∀ μ : ℝ, Density (B μ)) (i0 : ∀ μ : ℝ, B μ)
    (Φ_blk : ∀ μ : ℝ, ℝ → Fin 2 → Fin 2 → Matrix (B μ) (B μ) ℂ)
    (σ : ∀ μ : ℝ, ℝ → Fin 2 → Density (B μ))
    (hconj : ∀ μ t, Φ_blk μ t 1 0 = (Φ_blk μ t 0 1)ᴴ)
    (htr0 : ∀ μ t, (Φ_blk μ t 0 0).trace = 1)
    (htr1 : ∀ μ t, (Φ_blk μ t 1 1).trace = 1)
    {α C₁ C₂ C₃ C_clk : ℝ} (hα : 0 < α) (hC_clk : 0 ≤ C_clk) (p : ℕ)
    (hp0_rate : ∀ᶠ μ : ℝ in atTop,
      |((ρ_cand μ).matrix (i0 μ) (i0 μ)).re - 1 / 2| ≤ C₁ * μ ^ (-α))
    (hcoh_rate : ∀ᶠ μ : ℝ in atTop,
      (∑ j ∈ Finset.univ.erase (i0 μ), ‖(ρ_cand μ).matrix (i0 μ) j‖ ^ 2) ≤ C₂ * μ ^ (-α))
    (hδ0_rate : ∀ μ : ℝ, 1 ≤ μ → ∀ t, 0 ≤ t → t ≤ Real.exp (Real.pi ^ 2 * μ / 4) →
      traceNorm (Φ_blk μ t 0 0 - (σ μ t 0).matrix) ≤ C₃ * μ ^ (-α))
    (hδ1_rate : ∀ μ : ℝ, 1 ≤ μ → ∀ t, 0 ≤ t → t ≤ Real.exp (Real.pi ^ 2 * μ / 4) →
      traceNorm (Φ_blk μ t 1 1 - (σ μ t 1).matrix) ≤ C₃ * μ ^ (-α))
    (hδoff_rate : ∀ μ : ℝ, 1 ≤ μ → ∀ t, 0 ≤ t → t ≤ Real.exp (Real.pi ^ 2 * μ / 4) →
      traceNorm (Φ_blk μ t 0 1) ≤ C₃ * μ ^ (-α)) :
    (∀ ε > 0, ∀ᶠ μ : ℝ in atTop, Real.log 2 - ε ≤ vonNeumannEntropy (ρ_cand μ).matrix) ∧
    (∀ ε > 0, ∀ᶠ μ : ℝ in atTop,
      (0 ≤ C_clk * μ ^ p ∧ C_clk * μ ^ p ≤ Real.exp (Real.pi ^ 2 * μ / 4)) ∧
      (∀ t, 0 ≤ t → t ≤ Real.exp (Real.pi ^ 2 * μ / 4) →
        (∀ (R : Type) [Fintype R] [DecidableEq R]
          (X : Matrix (Fin 2 × R) (Fin 2 × R) ℂ), X.PosSemidef → X.trace = 1 →
          traceNorm (qubitChannelWithRef (Φ_blk μ t) X -
            ebChannelWithRef (fun a => (σ μ t a).matrix) X) ≤ ε ∧
          ∀ (O K : Type) [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
            (𝒟 : KrausFamily (B μ) O K),
            traceNorm (krausMap (fun k => 𝒟.op k ⊗ₖ (1 : Matrix R R ℂ))
                (qubitChannelWithRef (Φ_blk μ t) X) -
              ebChannelWithRef (fun a => krausMap 𝒟.op (σ μ t a).matrix) X) ≤ ε) ∧
        (∀ (K : Type) [Fintype K] [DecidableEq K] (𝒟 : KrausFamily (B μ) (Fin 2) K),
          let D_op : K → Matrix (Fin 2 × Fin 2) (B μ × Fin 2) ℂ :=
            fun k => 𝒟.op k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (Matrix.trace (thermalBellProjector *
            krausMap D_op (qubitChannelWithRef (Φ_blk μ t) thermalBellProjector))).re ≤
            1 / 2 + ε / 2))) := by
  have hpow_zero : Tendsto (fun μ : ℝ => μ ^ (-α)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hα
  have hp0_lim : Tendsto (fun μ : ℝ => ((ρ_cand μ).matrix (i0 μ) (i0 μ)).re) atTop (𝓝 (1 / 2)) := by
    have hsub : Tendsto (fun μ : ℝ => ((ρ_cand μ).matrix (i0 μ) (i0 μ)).re - 1 / 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hpow_zero.const_mul C₁)
      filter_upwards [hp0_rate] with μ hμ
      simpa [Real.norm_eq_abs] using hμ
    simpa using hsub.add_const (1 / 2 : ℝ)
  have hcoh_lim : Tendsto (fun μ : ℝ =>
      ∑ j ∈ Finset.univ.erase (i0 μ), ‖(ρ_cand μ).matrix (i0 μ) j‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hpow_zero.const_mul C₂)
    filter_upwards [hcoh_rate] with μ hμ
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hμ
  have h1bit := thermal_vac_coherence_asymptotic_one_bit B ρ_cand i0 hp0_lim hcoh_lim
  refine ⟨h1bit, ?_⟩
  intro ε hε
  let err (μ : ℝ) : ℝ :=
    if 1 ≤ μ then 2 * C₃ * μ ^ (-α) else
      max (traceNorm (Φ_blk μ 0 0 0 - (σ μ 0 0).matrix)) (traceNorm (Φ_blk μ 0 1 1 - (σ μ 0 1).matrix)) +
        traceNorm (Φ_blk μ 0 0 1)
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have h2C : Tendsto (fun μ : ℝ => 2 * C₃ * μ ^ (-α)) atTop (𝓝 0) := by
      simpa using hpow_zero.const_mul (2 * C₃)
    refine h2C.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with μ hμ
    simp [err, hμ]
  have h2C_ev : ∀ᶠ μ : ℝ in atTop, 2 * C₃ * μ ^ (-α) ≤ ε :=
    ((by simpa using hpow_zero.const_mul (2 * C₃) :
        Tendsto (fun μ : ℝ => 2 * C₃ * μ ^ (-α)) atTop (𝓝 0)).eventually
      (gt_mem_nhds hε)).mono fun _ h => h.le
  have hpoly := thermal_exp_window_eventually_contains_poly C_clk p
  filter_upwards [eventually_ge_atTop (1 : ℝ), h2C_ev, hpoly] with μ hμ1 hμ_err hμ_poly
  refine ⟨⟨mul_nonneg hC_clk (pow_nonneg (by linarith) p), hμ_poly⟩, ?_⟩
  intro t ht0 ht_le
  have hd0 := hδ0_rate μ hμ1 t ht0 ht_le
  have hd1 := hδ1_rate μ hμ1 t ht0 ht_le
  have hdoff := hδoff_rate μ hμ1 t ht0 ht_le
  have hsum_le : max (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α)) + C₃ * μ ^ (-α) ≤ ε := by
    rw [max_self]; linarith
  refine ⟨?_, ?_⟩
  · intro R _ _ X hX hXtr
    have hdist := thermal_heat_aligned_eb_channel_distance (Φ_blk μ t)
      (fun a => (σ μ t a).matrix) (hconj μ t) (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α))
      hd0 hd1 hdoff X hX hXtr
    refine ⟨hdist.trans hsum_le, ?_⟩
    intro O K _ _ _ _ 𝒟
    have hdec := (thermal_heat_aligned_eb_decoder_preserved 𝒟 (Φ_blk μ t)
      (fun a => (σ μ t a).matrix) (hconj μ t) (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α))
      hd0 hd1 hdoff X hX hXtr).2
    exact hdec.trans hsum_le
  · intro K _ _ 𝒟
    have hbell := thermal_decoded_heat_aligned_bell_overlap_bound 𝒟 (Φ_blk μ t) (σ μ t)
      (hconj μ t) (htr0 μ t) (htr1 μ t) (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α)) (C₃ * μ ^ (-α))
      hd0 hd1 hdoff
    linarith

/-- Non-vacuity witness for `thermal_heat_aligned_decay_rate_one_bit_and_bell_return` on `Fin 2`. -/
theorem thermal_heat_aligned_decay_nonvacuous :
    let ρ0 : Density (Fin 2) :=
      { matrix := Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ))
        positive := by
          rw [Matrix.posSemidef_diagonal_iff]
          intro _; exact RCLike.nonneg_iff.mpr ⟨by norm_num, rfl⟩
        trace_one := by
          simp [Matrix.trace, Matrix.diag] }
    let Φ_blk : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a b =>
      if a = b then ρ0.matrix else 0
    (∀ ε > 0, Real.log 2 - ε ≤ vonNeumannEntropy ρ0.matrix) ∧
    (∀ (K : Type) [Fintype K] [DecidableEq K] (𝒟 : KrausFamily (Fin 2) (Fin 2) K),
      let D_op : K → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
        fun k => 𝒟.op k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.trace (thermalBellProjector *
        krausMap D_op (qubitChannelWithRef Φ_blk thermalBellProjector))).re ≤ 1 / 2) := by
  let ρ0 : Density (Fin 2) :=
    { matrix := Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ))
      positive := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; exact RCLike.nonneg_iff.mpr ⟨by norm_num, rfl⟩
      trace_one := by
        simp [Matrix.trace, Matrix.diag] }
  let Φ_blk : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a b =>
    if a = b then ρ0.matrix else 0
  have hmain := thermal_heat_aligned_decay_rate_one_bit_and_bell_return
    (fun _ => Fin 2) (fun _ => ρ0) (fun _ => 0) (fun _ _ => Φ_blk) (fun _ _ _ => ρ0)
    (fun _ _ => by simp [Φ_blk])
    (fun _ _ => by simpa [Φ_blk] using ρ0.trace_one)
    (fun _ _ => by simpa [Φ_blk] using ρ0.trace_one)
    (α := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) (C_clk := 1) zero_lt_one zero_le_one 22
    (Filter.Eventually.of_forall fun _ => by simp [ρ0])
    (Filter.Eventually.of_forall fun _ => by
      have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [her]; simp [ρ0])
    (fun _ _ _ _ _ => by
      dsimp only
      have h0 : Φ_blk 0 0 - ρ0.matrix = 0 := by simp [Φ_blk]
      rw [h0]; simp [traceNorm, CFC.abs_zero])
    (fun _ _ _ _ _ => by
      dsimp only
      have h0 : Φ_blk 1 1 - ρ0.matrix = 0 := by simp [Φ_blk]
      rw [h0]; simp [traceNorm, CFC.abs_zero])
    (fun _ _ _ _ _ => by
      dsimp only
      have h0 : Φ_blk 0 1 = 0 := by simp [Φ_blk]
      rw [h0]; simp [traceNorm, CFC.abs_zero])
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨μ, hμ⟩ := (hmain.1 ε hε).exists
    exact hμ
  · intro K _ _ 𝒟
    have hbell := thermal_decoded_heat_aligned_bell_overlap_bound 𝒟 Φ_blk (fun _ => ρ0)
      (by simp [Φ_blk]) (by simpa [Φ_blk] using ρ0.trace_one)
      (by simpa [Φ_blk] using ρ0.trace_one) 0 0 0
      (by simp [Φ_blk, traceNorm, CFC.abs_zero])
      (by simp [Φ_blk, traceNorm, CFC.abs_zero])
      (by simp [Φ_blk, traceNorm, CFC.abs_zero])
    have hnorm : (1 / 2 : ℝ) + (max (0 : ℝ) 0 + 0) / 2 = 1 / 2 := by norm_num
    rw [hnorm] at hbell
    exact hbell

/-- Unscaled two-row outgoing operator stacking `(I_B ⊗ A_0, I_B ⊗ A_1)` mapping `B × R → Fin 2 × (B × R)`. -/
def thermalOutgoingRowStack {B R : Type*} [DecidableEq B]
    (A₀ A₁ : Matrix R R ℂ) : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
  Matrix.of fun ibr br' =>
    if ibr.2.1 = br'.1 then (if ibr.1 = 0 then A₀ ibr.2.2 br'.2 else A₁ ibr.2.2 br'.2) else 0

/-- Exact cancellation of the nominal herald scale `r` showing
`r⁻¹ • (K_full * E_iso) = thermalOutgoingRowStack A₀ A₁ * E_iso`. -/
theorem thermal_herald_unscaled_eq_row_stack
    {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (h₀ h₁ : ℝ) (A₀ A₁ : Matrix R R ℂ) (E_iso : Matrix (B × R) (Fin 2) ℂ) :
    let K_full : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
      Matrix.of fun ibr br' =>
        if ibr.2.1 = br'.1 then thermalHeraldSuccKraus h₀ h₁ A₀ A₁ (ibr.1, ibr.2.2) br'.2 else 0
    ((thermalHeraldScale h₀ h₁)⁻¹ : ℂ) • (K_full * E_iso) =
      thermalOutgoingRowStack A₀ A₁ * E_iso := by
  dsimp only
  have hr_pos : 0 < thermalHeraldScale h₀ h₁ := thermalHeraldScale_pos h₀ h₁
  have hrC : ((thermalHeraldScale h₀ h₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
  ext ibr j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, thermalHeraldSuccKraus,
    thermalOutgoingRowStack, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun br' _ => ?_
  split_ifs <;> simp [← mul_assoc, inv_mul_cancel₀ hrC]

/-- One-flavour Ohmic outgoing polynomial-span and finite number-cutoff truncation return
(`prop:thermal` (iii), `app_f.tex:507-528`):
given outgoing polynomial approximations `P₀, P₁` on the 2D code satisfying
`‖thermalOutgoingRowStack P₀ P₁ * E_iso - V_ideal‖ ≤ d₀`, finite number-cutoff bounded outgoing
operators `A₀, A₁` (`‖A₀‖ ≤ h₀`, `‖A₁‖ ≤ h₁`) with cutoff tail
`‖thermalOutgoingRowStack (A₀ - P₀) (A₁ - P₁) * E_iso‖ ≤ d₁`, and `d₀ + d₁ ≤ d ≤ τ / 16`
(`0 < τ ≤ 1/2`):
1. Exact triangle inequality `‖S_A - V_ideal‖ ≤ d` and `u = 2 d + d² < τ / 4 < 1`;
2. Exact CPTP instrument completion `K_succᴴ K_succ + K_failᴴ K_fail = 1`;
3. Arbitrary-reference diamond-norm error `≤ r² u ‖X‖₁`, strictly positive herald probability
   `p_succ ∈ r² (1 ± u)`, and normalized post-selected half-trace distance `≤ u / (1 - u)`! -/
theorem thermal_ohmic_span_truncation_heralded_return
    {B R Ref : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype Ref] [DecidableEq Ref]
    (h₀ h₁ : ℝ) (hh₀ : 0 ≤ h₀) (hh₁ : 0 ≤ h₁)
    (P₀ P₁ A₀ A₁ : Matrix R R ℂ) (hA₀ : ‖A₀‖ ≤ h₀) (hA₁ : ‖A₁‖ ≤ h₁)
    (E_iso : Matrix (B × R) (Fin 2) ℂ)
    (χ₀ : EuclideanSpace ℂ (B × R)) (hχ₀ : ‖χ₀‖ = 1)
    (τ d₀ d₁ d : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2)
    (hd0 : 0 ≤ d₀) (hd1 : 0 ≤ d₁) (hd_sum : d₀ + d₁ ≤ d) (hd_τ : d ≤ τ / 16)
    (hpoly :
      let V_ideal : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ :=
        Matrix.of fun ibr j => if ibr.1 = j then χ₀ ibr.2 else 0
      ‖(thermalOutgoingRowStack (B := B) P₀ P₁ * E_iso - V_ideal :
        Matrix (Fin 2 × (B × R)) (Fin 2) ℂ)‖ ≤ d₀)
    (hcut :
      ‖(thermalOutgoingRowStack (B := B) (A₀ - P₀) (A₁ - P₁) * E_iso :
        Matrix (Fin 2 × (B × R)) (Fin 2) ℂ)‖ ≤ d₁) :
    let r := thermalHeraldScale h₀ h₁
    let u := 2 * d + d ^ 2
    let K_succ := thermalHeraldSuccKraus h₀ h₁ A₀ A₁
    let K_fail : Matrix R R ℂ := CFC.sqrt (1 - K_succᴴ * K_succ)
    let K_full : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
      Matrix.of fun ibr br' =>
        if ibr.2.1 = br'.1 then K_succ (ibr.1, ibr.2.2) br'.2 else 0
    let Φ_succ : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ → Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ :=
      fun X =>
        let M := ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso)) * X *
          ((1 : Matrix Ref Ref ℂ) ⊗ₖ (K_full * E_iso))ᴴ
        Matrix.of fun p q => ∑ br : B × R, M (p.1, (p.2, br)) (q.1, (q.2, br))
    K_succᴴ * K_succ + K_failᴴ * K_fail = 1 ∧
    u < τ / 4 ∧ u < 1 ∧
    (∀ X : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ,
      traceNorm (Φ_succ X - ((r ^ 2 : ℝ) : ℂ) • X) ≤ r ^ 2 * u * traceNorm X) ∧
    (∀ ρ : Matrix (Ref × Fin 2) (Ref × Fin 2) ℂ, ρ.PosSemidef → ρ.trace = 1 →
      let p_succ := (Φ_succ ρ).trace.re
      0 < r ^ 2 * (1 - u) ∧
      r ^ 2 * (1 - u) ≤ p_succ ∧
      p_succ ≤ r ^ 2 * (1 + u) ∧
      traceNorm (((p_succ⁻¹ : ℝ) : ℂ) • Φ_succ ρ - ρ) / 2 ≤ u / (1 - u)) := by
  dsimp only
  have hcomp := (thermal_heralded_kraus_complete h₀ h₁ hh₀ hh₁ A₀ A₁ hA₀ hA₁).2.2
  have hd_nn : 0 ≤ d := by linarith
  have htol := thermal_heralded_tolerance_params hτ0 hτ1 hd_nn hd_τ
  let V_ideal : Matrix (Fin 2 × (B × R)) (Fin 2) ℂ :=
    Matrix.of fun ibr j => if ibr.1 = j then χ₀ ibr.2 else 0
  have hstack_sub :
      thermalOutgoingRowStack (B := B) A₀ A₁ - thermalOutgoingRowStack (B := B) P₀ P₁ =
        thermalOutgoingRowStack (B := B) (A₀ - P₀) (A₁ - P₁) := by
    ext ibr br'
    simp only [Matrix.sub_apply, thermalOutgoingRowStack, Matrix.of_apply]
    split_ifs <;> simp
  have happrox :
      let K_full : Matrix (Fin 2 × (B × R)) (B × R) ℂ :=
        Matrix.of fun ibr br' =>
          if ibr.2.1 = br'.1 then thermalHeraldSuccKraus h₀ h₁ A₀ A₁ (ibr.1, ibr.2.2) br'.2 else 0
      ‖((thermalHeraldScale h₀ h₁)⁻¹ : ℂ) • (K_full * E_iso) - V_ideal‖ ≤ d := by
    dsimp only
    rw [thermal_herald_unscaled_eq_row_stack h₀ h₁ A₀ A₁ E_iso]
    have hsplit : thermalOutgoingRowStack (B := B) A₀ A₁ * E_iso - V_ideal =
        thermalOutgoingRowStack (B := B) (A₀ - P₀) (A₁ - P₁) * E_iso +
        (thermalOutgoingRowStack (B := B) P₀ P₁ * E_iso - V_ideal) := by
      rw [← hstack_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    calc ‖thermalOutgoingRowStack (B := B) (A₀ - P₀) (A₁ - P₁) * E_iso +
            (thermalOutgoingRowStack (B := B) P₀ P₁ * E_iso - V_ideal)‖
        ≤ ‖thermalOutgoingRowStack (B := B) (A₀ - P₀) (A₁ - P₁) * E_iso‖ +
          ‖thermalOutgoingRowStack (B := B) P₀ P₁ * E_iso - V_ideal‖ := norm_add_le _ _
      _ ≤ d₁ + d₀ := add_le_add hcut hpoly
      _ ≤ d := by linarith
  have hret := thermal_heralded_diamond_and_postselected_return (Ref := Ref)
    h₀ h₁ A₀ A₁ E_iso χ₀ hχ₀ d hd_nn happrox
  refine ⟨hcomp, htol.1, htol.2, hret.1, ?_⟩
  intro ρ hρ_psd hρ_tr
  have h2 := hret.2 htol.2 ρ hρ_psd hρ_tr
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2⟩

/-- Non-vacuity witness for `thermal_ohmic_span_truncation_heralded_return` on `B = Unit, R = Fin 2`. -/
theorem thermal_ohmic_span_truncation_nonvacuous :
    ∃ (A₀ A₁ : Matrix (Fin 2) (Fin 2) ℂ) (E_iso : Matrix (Unit × Fin 2) (Fin 2) ℂ)
      (χ₀ : EuclideanSpace ℂ (Unit × Fin 2)),
      ‖A₀‖ ≤ 1 ∧ ‖A₁‖ ≤ 1 ∧ ‖χ₀‖ = 1 ∧
      ‖thermalOutgoingRowStack (B := Unit) A₀ A₁ * E_iso -
        Matrix.of (fun (ibr : Fin 2 × (Unit × Fin 2)) (j : Fin 2) =>
          if ibr.1 = j then χ₀ ibr.2 else 0)‖ = 0 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let E_iso : Matrix (Unit × Fin 2) (Fin 2) ℂ := Matrix.of fun ur j => if ur.2 = j then 1 else 0
  let χ₀ : EuclideanSpace ℂ (Unit × Fin 2) := WithLp.toLp 2 (fun ur => if ur.2 = 0 then 1 else 0)
  have hA0_le : ‖A₀‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]; change ‖Matrix.toLpLin 2 2 A₀ v‖ ≤ ‖v‖; rw [Matrix.toLpLin_apply]
    have hsq : ‖WithLp.toLp 2 (A₀ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [A₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 (A₀ *ᵥ v.ofLp)), norm_nonneg v]
  have hA1_le : ‖A₁‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]; change ‖Matrix.toLpLin 2 2 A₁ v‖ ≤ ‖v‖; rw [Matrix.toLpLin_apply]
    have hsq : ‖WithLp.toLp 2 (A₁ *ᵥ v.ofLp)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 (A₁ *ᵥ v.ofLp)), norm_nonneg v]
  have hχ : ‖χ₀‖ = 1 := by
    have hsq : ‖χ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [χ₀, Fintype.sum_prod_type, Fin.sum_univ_two]
    nlinarith [norm_nonneg χ₀]
  have heq : thermalOutgoingRowStack (B := Unit) A₀ A₁ * E_iso =
      Matrix.of (fun (ibr : Fin 2 × (Unit × Fin 2)) (j : Fin 2) =>
        if ibr.1 = j then χ₀ ibr.2 else 0) := by
    ext ⟨i, ⟨u, r⟩⟩ j
    fin_cases i <;> fin_cases r <;> fin_cases j <;>
      simp [thermalOutgoingRowStack, A₀, A₁, E_iso, χ₀, Matrix.mul_apply,
        Fintype.sum_prod_type]
  exact ⟨A₀, A₁, E_iso, χ₀, hA0_le, hA1_le, hχ, by rw [heq, sub_self, norm_zero]⟩

end ThermalContinuumReturn

/-! ============================================================================
    SECTION 2: `prop:emission` (i)–(iv) SCHRÖDINGER-TO-MARKOV POPULATION
    TRANSFER AND CAVITY-TO-LEAD CHANNEL COMPOSITION
    ============================================================================ -/

section EmissionContinuumReturn

/-- Full-Fock Schrödinger-to-Markov cascade population transfer (`prop:emission` (ii)–(iii)):
combines `LogicalEmission.autonomous_hierarchical_cascade_marks` (`1 - p_j^{Markov}(t_j) ≤ (2/3) ε_acc²`
and terminal `1 - p_N^{Markov}(t) ≤ (1/3) ε_acc²`) with any weak-coupling Schrödinger-vs-Markov
population discrepancy `|p_j^{Schr}(t) - p_j^{Markov}(t)| ≤ ε_wk` obeying `ε_wk ≤ (1/3) ε_acc²` to
establish:
1. `1 - p_j^{Schr}(t_j) ≤ ε_acc²` at every mark `j ≥ 1`, and `1 - p_N^{Schr}(t) ≤ (2/3) ε_acc² ≤ ε_acc²`
   for EVERY `t ≥ t_N`;
2. Direct propagation into `LogicalEmission.stage_amplitude_error_to_purity_bounds` at every mark `j ≥ 1`
   (purity shift in `[q_j - 2 ε_acc², q_j + ε_acc⁴]`);
3. Direct propagation into `LogicalEmission.flagged_terminal_channel_half_diamond_bound` for EVERY
   terminal time `t ≥ t_N`, EVERY CPTP failure channel `Λ_fail`, and EVERY finite external reference `R`
   (half-diamond error `≤ ε_acc² ‖X‖₁`). -/
theorem emission_schrodinger_to_markov_cascade_purity_and_diamond_return
    {N : ℕ} (hN : 1 ≤ N) {ε_acc ε_wk : ℝ}
    (hε_pos : 0 < ε_acc) (hε_le : ε_acc ≤ 1) (hε_wk : ε_wk ≤ (1 / 3 : ℝ) * ε_acc ^ 2) :
    ∃ (Γ : Fin N → ℝ) (t_mark : Fin (N + 1) → ℝ),
      (∀ k : Fin N, 0 < Γ k) ∧ t_mark 0 = 0 ∧ StrictMono t_mark ∧
      -- Non-vacuous Markov cascade solution exists
      (∃ (p_M : Fin (N + 1) → ℝ → ℝ),
        p_M 0 0 = 1 ∧ (∀ j, j ≠ 0 → p_M j 0 = 0) ∧
        (∀ t, 0 ≤ t → ∀ j, 0 ≤ p_M j t) ∧ (∀ t, 0 ≤ t → (∑ j, p_M j t) = 1) ∧
        (∀ t, HasDerivAt (p_M 0) (-(Γ ⟨0, by omega⟩) * p_M 0 t) t) ∧
        (∀ (k : Fin N) (t : ℝ),
          HasDerivAt (p_M k.succ)
            (Γ k * p_M k.castSucc t -
              (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p_M k.succ t else 0)) t)) ∧
      -- For EVERY Markov solution p_M and EVERY full-Fock Schrödinger population p_S within ε_wk of p_M:
      (∀ (p_M p_S : Fin (N + 1) → ℝ → ℝ),
        p_M 0 0 = 1 → (∀ j, j ≠ 0 → p_M j 0 = 0) →
        (∀ t, 0 ≤ t → ∀ j, 0 ≤ p_M j t) → (∀ t, 0 ≤ t → (∑ j, p_M j t) = 1) →
        (∀ t, HasDerivAt (p_M 0) (-(Γ ⟨0, by omega⟩) * p_M 0 t) t) →
        (∀ (k : Fin N) (t : ℝ),
          HasDerivAt (p_M k.succ)
            (Γ k * p_M k.castSucc t -
              (if hk : k.1 + 1 < N then Γ ⟨k.1 + 1, hk⟩ * p_M k.succ t else 0)) t) →
        (∀ t, 0 ≤ t → ∀ j, 0 ≤ p_S j t) →
        (∀ t, 0 ≤ t → (∑ j, p_S j t) = 1) →
        (∀ t, 0 ≤ t → ∀ j, |p_S j t - p_M j t| ≤ ε_wk) →
        -- (1) Full-Fock stage population floors at every mark and all terminal times
        (∀ j : Fin (N + 1), 1 ≤ j.1 → 1 - p_S j (t_mark j) ≤ ε_acc ^ 2) ∧
        (∀ t : ℝ, t_mark (Fin.last N) ≤ t → 1 - p_S (Fin.last N) t ≤ (2 / 3 : ℝ) * ε_acc ^ 2 ∧
          1 - p_S (Fin.last N) t ≤ ε_acc ^ 2) ∧
        -- (2) Orthogonal-stage purity bounds at every mark j ≥ 1
        (∀ (j : Fin (N + 1)), 1 ≤ j.1 → ∀ (q : Fin (N + 1) → ℝ),
          (∀ l, 0 ≤ q l ∧ q l ≤ 1) →
          q j - 2 * ε_acc ^ 2 ≤ (∑ l, (p_S l (t_mark j)) ^ 2 * q l) ∧
          (∑ l, (p_S l (t_mark j)) ^ 2 * q l) ≤ q j + ε_acc ^ 4) ∧
        -- (3) Flagged terminal channel half-diamond bound for ALL t ≥ t_N and arbitrary reference R
        (∀ (t : ℝ), t_mark (Fin.last N) ≤ t →
          ∀ {D_in R K_fail : Type} [Fintype D_in] [DecidableEq D_in]
            [Fintype R] [DecidableEq R] [Fintype K_fail] [DecidableEq K_fail]
            (Λ_fail : KrausFamily D_in D_in K_fail) (X : Matrix (R × D_in) (R × D_in) ℂ),
            let p_succ := p_S (Fin.last N) t
            let Φ_ideal : Matrix (Fin 2 × (R × D_in)) (Fin 2 × (R × D_in)) ℂ := flagProj 0 ⊗ₖ X
            let Φ_actual : Matrix (Fin 2 × (R × D_in)) (Fin 2 × (R × D_in)) ℂ :=
              (p_succ : ℂ) • (flagProj 0 ⊗ₖ X) +
                ((1 - p_succ : ℝ) : ℂ) • (flagProj 1 ⊗ₖ krausMap (Λ_fail.withReference R).op X)
            (1 / 2 : ℝ) * traceNorm (Φ_actual - Φ_ideal) ≤ ε_acc ^ 2 * traceNorm X)) := by
  obtain ⟨Γ, t_mark, hΓ, ht0, htm, hwit, hode⟩ :=
    autonomous_hierarchical_cascade_marks hN hε_pos hε_le
  refine ⟨Γ, t_mark, hΓ, ht0, htm, hwit, ?_⟩
  intro p_M p_S hp0 hpo hpn hps hd0 hds hpS_nn hpS_sum hdiff
  obtain ⟨hmark_M, hterm_M⟩ := hode p_M hp0 hpo hpn hps hd0 hds
  have ht_nn : ∀ j : Fin (N + 1), 0 ≤ t_mark j := fun j => by
    rw [← ht0]; exact htm.monotone (Fin.zero_le j)
  have hmark_S : ∀ j : Fin (N + 1), 1 ≤ j.1 → 1 - p_S j (t_mark j) ≤ ε_acc ^ 2 := by
    intro j hj
    have hM := (hmark_M j hj).1
    have hd := (abs_le.mp (hdiff (t_mark j) (ht_nn j) j)).1
    linarith
  have hterm_S : ∀ t : ℝ, t_mark (Fin.last N) ≤ t →
      1 - p_S (Fin.last N) t ≤ (2 / 3 : ℝ) * ε_acc ^ 2 ∧ 1 - p_S (Fin.last N) t ≤ ε_acc ^ 2 := by
    intro t ht
    have ht0' : 0 ≤ t := (ht_nn (Fin.last N)).trans ht
    have hM := (hterm_M t ht).1
    have hd := (abs_le.mp (hdiff t ht0' (Fin.last N))).1
    have hsq_nn : 0 ≤ ε_acc ^ 2 := sq_nonneg ε_acc
    exact ⟨by linarith, by linarith⟩
  refine ⟨hmark_S, hterm_S, ?_, ?_⟩
  · intro j hj q hq
    have hpur := (stage_amplitude_error_to_purity_bounds.{0}).2 (fun l => p_S l (t_mark j)) q j ε_acc
      (hpS_nn (t_mark j) (ht_nn j)) (hpS_sum (t_mark j) (ht_nn j)) hq (hmark_S j hj)
    exact ⟨by linarith [hpur.1, hpur.2.1], by linarith [hpur.2.2.1, hpur.2.2.2]⟩
  · intro t ht D_in R K_fail _ _ _ _ _ _ Λ_fail X
    have ht0' : 0 ≤ t := (ht_nn (Fin.last N)).trans ht
    have hp_le1 : p_S (Fin.last N) t ≤ 1 := by
      rw [← hpS_sum t ht0']
      exact Finset.single_le_sum (fun j _ => hpS_nn t ht0' j) (Finset.mem_univ _)
    exact (flagged_terminal_channel_half_diamond_bound (p_S (Fin.last N) t) ε_acc
      (hpS_nn t ht0' (Fin.last N)) hp_le1 (hterm_S t ht).2 Λ_fail X).2

/-- Sharpness control for the `(1/3) ε_acc²` weak-coupling budget in `prop:emission`:
if `1 - p_Markov = (2/3) ε_acc²` and `ε_wk > (1/3) ε_acc²`, then `p_Schr = p_Markov - ε_wk` violates
`1 - p_Schr ≤ ε_acc²`. -/
theorem emission_schrodinger_to_markov_budget_sharp
    {ε_acc ε_wk p_M : ℝ} (hM : 1 - p_M = (2 / 3 : ℝ) * ε_acc ^ 2)
    (hviol : (1 / 3 : ℝ) * ε_acc ^ 2 < ε_wk) :
    ε_acc ^ 2 < 1 - (p_M - ε_wk) := by
  linarith

/-- Finite-band Marolf–Maxfield cavity-to-lead two-step channel norm composition
(`prop:emission` (iv), `app_d.tex:518-525`):
for ANY finite code `C`, finite intermediate lead space `L`, and finite output `O`, if cavity-to-lead
channels `Φ_1 i : Matrix C C ℂ →ₗ[ℂ] Matrix L L ℂ` converge strongly to `Φ_1_id` and lead-to-output
channels `Φ_2 i : Matrix L L ℂ →ₗ[ℂ] Matrix O O ℂ` converge strongly to `Φ_2_id` along `l`, then:
1. The composed channel `(Φ_2 i).comp (Φ_1 i)` converges strongly to `Φ_2_id.comp Φ_1_id` along `l`;
2. Plugging directly into `LogicalEmission.pauli_fierz_finite_code_reference_channel_transfer` yields
   an explicit reference-dimension-independent diamond-norm error `err i → 0` bounding
   `traceNorm (extendWithReference ((Φ_2 i).comp (Φ_1 i)) X - extendWithReference (Φ_2_id.comp Φ_1_id) X) ≤ err i * traceNorm X`
   for EVERY finite external reference `R` and EVERY joint matrix `X`. -/
theorem emission_cavity_to_lead_two_step_channel_transfer
    {ι C L O : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
    [Fintype O] [DecidableEq O] {l : Filter ι}
    (Φ₁ : ι → Matrix C C ℂ →ₗ[ℂ] Matrix L L ℂ) (Φ₁_id : Matrix C C ℂ →ₗ[ℂ] Matrix L L ℂ)
    (Φ₂ : ι → Matrix L L ℂ →ₗ[ℂ] Matrix O O ℂ) (Φ₂_id : Matrix L L ℂ →ₗ[ℂ] Matrix O O ℂ)
    (hstrong₁ : ∀ A : Matrix C C ℂ, Tendsto (fun i => ‖Φ₁ i A - Φ₁_id A‖) l (𝓝 0))
    (hstrong₂ : ∀ B : Matrix L L ℂ, Tendsto (fun i => ‖Φ₂ i B - Φ₂_id B‖) l (𝓝 0)) :
    let Φ_comp (i : ι) : Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ := (Φ₂ i).comp (Φ₁ i)
    let Φ_comp_id : Matrix C C ℂ →ₗ[ℂ] Matrix O O ℂ := Φ₂_id.comp Φ₁_id
    let err (i : ι) : ℝ :=
      ∑ a : C, ∑ b : C,
        traceNorm (Φ_comp i (stdUnit a b) - Φ_comp_id (stdUnit a b))
    (∀ A : Matrix C C ℂ, Tendsto (fun i => ‖Φ_comp i A - Φ_comp_id A‖) l (𝓝 0)) ∧
    (∀ {R : Type*} [Fintype R] [DecidableEq R] (i : ι) (X : Matrix (R × C) (R × C) ℂ),
      traceNorm (extendWithReference (Φ_comp i) X - extendWithReference Φ_comp_id X) ≤
        err i * traceNorm X) ∧
    Tendsto err l (𝓝 0) := by
  intro Φ_comp Φ_comp_id err
  -- Helper: any matrix M : Matrix L L ℂ decomposes as ∑ a b, M a b • stdUnit a b
  have hmat_decomp (M : Matrix L L ℂ) :
      M = ∑ a : L, ∑ b : L, M a b • stdUnit a b := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, stdUnit, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
    · simp
  -- Operator bound on Φ₂ i via stdUnit basis
  have hΦ₂_bound (i : ι) (M : Matrix L L ℂ) :
      ‖Φ₂ i M‖ ≤ (∑ a : L, ∑ b : L, ‖Φ₂ i (stdUnit a b)‖) * ‖M‖ := by
    conv_lhs => rw [hmat_decomp M]
    rw [map_sum]
    calc ‖∑ a : L, Φ₂ i (∑ b : L, M a b • stdUnit a b)‖
        ≤ ∑ a : L, ‖Φ₂ i (∑ b : L, M a b • stdUnit a b)‖ := norm_sum_le _ _
      _ ≤ ∑ a : L, ∑ b : L, ‖M a b • Φ₂ i (stdUnit a b)‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [map_sum]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by rw [map_smul])
      _ ≤ ∑ a : L, ∑ b : L, ‖Φ₂ i (stdUnit a b)‖ * ‖M‖ := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_smul, mul_comm]
          have hentry : ‖M a b‖ ≤ ‖M‖ := by
            let eb : EuclideanSpace ℂ L := WithLp.toLp 2 (fun j => if j = b then (1 : ℂ) else 0)
            have heb : ‖eb‖ = 1 := by
              have hsq : ‖eb‖ ^ 2 = 1 := by
                rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single b]
                · simp [eb]
                · intro x _ hx; simp [eb, hx]
                · simp
              nlinarith [norm_nonneg eb]
            have h1 : ‖M a b‖ ≤ ‖WithLp.toLp 2 (M *ᵥ eb.ofLp)‖ := by
              have hcomp : (M *ᵥ eb.ofLp) a = M a b := by
                simp [Matrix.mulVec, dotProduct, eb]
              have hle := PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ eb.ofLp)) a
              simpa [hcomp] using hle
            have h2 : ‖WithLp.toLp 2 (M *ᵥ eb.ofLp)‖ ≤ ‖M‖ * ‖eb‖ :=
              Matrix.l2_opNorm_mulVec M eb
            rw [heb, mul_one] at h2
            exact h1.trans h2
          exact mul_le_mul_of_nonneg_left hentry (norm_nonneg _)
      _ = (∑ a : L, ∑ b : L, ‖Φ₂ i (stdUnit a b)‖) * ‖M‖ := by
          simp_rw [← Finset.sum_mul]
  -- Bound ∑ a b, ‖Φ₂ i (stdUnit a b)‖ → ∑ a b, ‖Φ₂_id (stdUnit a b)‖
  have hsum₂_lim : Tendsto (fun i => ∑ a : L, ∑ b : L, ‖Φ₂ i (stdUnit a b)‖) l
      (𝓝 (∑ a : L, ∑ b : L, ‖Φ₂_id (stdUnit a b)‖)) := by
    refine tendsto_finset_sum Finset.univ fun a _ => tendsto_finset_sum Finset.univ fun b _ => ?_
    have hsub : Tendsto (fun i => ‖Φ₂ i (stdUnit a b)‖ - ‖Φ₂_id (stdUnit a b)‖) l (𝓝 0) :=
      squeeze_zero_norm (fun i => by
        simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le (Φ₂ i (stdUnit a b)) (Φ₂_id (stdUnit a b)))
        (hstrong₂ (stdUnit a b))
    simpa using hsub.add_const ‖Φ₂_id (stdUnit a b)‖
  have hcomp_strong : ∀ A : Matrix C C ℂ, Tendsto (fun i => ‖Φ_comp i A - Φ_comp_id A‖) l (𝓝 0) := by
    intro A
    have hterm1 : Tendsto (fun i => (∑ a : L, ∑ b : L, ‖Φ₂ i (stdUnit a b)‖) * ‖Φ₁ i A - Φ₁_id A‖)
        l (𝓝 0) := by
      simpa using hsum₂_lim.mul (hstrong₁ A)
    have hterm2 : Tendsto (fun i => ‖Φ₂ i (Φ₁_id A) - Φ₂_id (Φ₁_id A)‖) l (𝓝 0) :=
      hstrong₂ (Φ₁_id A)
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) (by simpa using hterm1.add hterm2)
    have hsplit : Φ_comp i A - Φ_comp_id A =
        Φ₂ i (Φ₁ i A - Φ₁_id A) + (Φ₂ i (Φ₁_id A) - Φ₂_id (Φ₁_id A)) := by
      dsimp [Φ_comp, Φ_comp_id]
      rw [map_sub]; abel
    rw [hsplit]
    have h1 := norm_add_le (Φ₂ i (Φ₁ i A - Φ₁_id A)) (Φ₂ i (Φ₁_id A) - Φ₂_id (Φ₁_id A))
    have h2 := hΦ₂_bound i (Φ₁ i A - Φ₁_id A)
    linarith
  have htr := pauli_fierz_finite_code_reference_channel_transfer Φ_comp Φ_comp_id hcomp_strong
  exact ⟨hcomp_strong, htr.1, htr.2⟩

end EmissionContinuumReturn

/-! ============================================================================
    SECTION 3: `prop:cooling` (i)/(iv)/(vi) REGULAR GLOBAL EXTENSION AND
    PUBLISHED RMT HYPOTHESIS WIRING
    ============================================================================ -/

section BohrCoolingRMTReturn

local instance clmIsTopologicalRing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsTopologicalRing (E →L[ℝ] E) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

private theorem polynomial_eval_contDiff (p : Polynomial ℝ) :
    ContDiff ℝ ⊤ (fun z : ℝ => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun z : ℝ => (p + q).eval z) = fun z => p.eval z + q.eval z := by
      funext z; exact Polynomial.eval_add
    rw [heq]; exact hp.add hq
  | monomial n a =>
    have heq : (fun z : ℝ => (Polynomial.monomial n a).eval z) = fun z => a * z ^ n := by
      funext z; exact Polynomial.eval_monomial
    rw [heq]; exact contDiff_const.mul (contDiff_id.pow n)

/-- Iterated derivative bound for Chebyshev polynomials `T_m` on `[-L, L]` (`L ≥ 1`):
for EVERY `m, k : ℕ` and EVERY `y` with `|y| ≤ L`,
`|iteratedDeriv k (fun z => (T ℝ (m : ℤ)).eval z) y| ≤ (5 * L * ((k : ℝ) + 1)) ^ m`. -/
private theorem chebyshev_iteratedDeriv_bound :
    ∀ (m k : ℕ) (L : ℝ), 1 ≤ L → ∀ y : ℝ, |y| ≤ L →
      |iteratedDeriv k (fun z : ℝ => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval z) y| ≤
        (5 * L * ((k : ℝ) + 1)) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k L hL y hy
    have hbase : 1 ≤ 5 * L * ((k : ℝ) + 1) := by nlinarith
    match m with
    | 0 =>
      have hT0 : (fun z : ℝ => (Polynomial.Chebyshev.T ℝ ((0 : ℕ) : ℤ)).eval z) = fun _ => (1 : ℝ) := by
        funext z; simp [Polynomial.Chebyshev.T_zero]
      rw [hT0, pow_zero]
      cases k with
      | zero => simp
      | succ k =>
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := funext fun z => deriv_const z 1
        rw [h0, iteratedDeriv_const_zero]; simp
    | 1 =>
      have hT1 : (fun z : ℝ => (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval z) = fun z => z := by
        funext z; simp [Polynomial.Chebyshev.T_one]
      rw [hT1, pow_one]
      cases k with
      | zero => simp only [iteratedDeriv_zero]; nlinarith
      | succ k =>
        cases k with
        | zero =>
          rw [iteratedDeriv_one, deriv_id'']
          simp only [abs_one]; nlinarith
        | succ k =>
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have h1 : deriv (fun z : ℝ => z) = fun _ => (1 : ℝ) := deriv_id''
          rw [h1]
          have h2 : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := funext fun z => deriv_const z 1
          rw [h2, iteratedDeriv_const_zero]
          simp only [abs_zero]; positivity
    | n + 2 =>
      have hrec : (fun z : ℝ => (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)).eval z) =
          (fun z : ℝ => (2 : ℝ) * (z * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z)) -
            (fun z : ℝ => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval z) := by
        funext z
        have hT := Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
        have hcast : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
        have hcast1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
        rw [hcast, hT, hcast1]
        simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        ring
      have hsmooth (j : ℕ) : ContDiff ℝ ⊤ (fun z : ℝ => (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval z) :=
        polynomial_eval_contDiff (Polynomial.Chebyshev.T ℝ (j : ℤ))
      have hmul_x : ∀ (j : ℕ) (f : ℝ → ℝ), ContDiff ℝ ⊤ f →
          ∀ z : ℝ, iteratedDeriv j (fun u => u * f u) z =
            z * iteratedDeriv j f z + (j : ℝ) * iteratedDeriv (j - 1) f z := by
        intro j
        induction j with
        | zero => intro f _ z; simp
        | succ j ihj =>
          intro f hf z
          rw [iteratedDeriv_succ]
          have heq : iteratedDeriv j (fun u => u * f u) =
              fun u => u * iteratedDeriv j f u + (j : ℝ) * iteratedDeriv (j - 1) f u :=
            funext (ihj f hf)
          rw [heq]
          have hfj : DifferentiableAt ℝ (iteratedDeriv j f) z :=
            ((hf.of_le (by simp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ⊤)).differentiable_iteratedDeriv j (by norm_cast; omega)) z
          have hfj1 : DifferentiableAt ℝ (iteratedDeriv (j - 1) f) z :=
            ((hf.of_le (by simp : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ ⊤)).differentiable_iteratedDeriv (j - 1) (by norm_cast; omega)) z
          have hd : HasDerivAt (fun u => u * iteratedDeriv j f u + (j : ℝ) * iteratedDeriv (j - 1) f u)
              ((1 * iteratedDeriv j f z + z * deriv (iteratedDeriv j f) z) +
                (j : ℝ) * deriv (iteratedDeriv (j - 1) f) z) z :=
            ((hasDerivAt_id z).mul hfj.hasDerivAt).add (hfj1.hasDerivAt.const_mul (j : ℝ))
          rw [hd.deriv, ← iteratedDeriv_succ]
          cases j with
          | zero => simp; ring
          | succ j' =>
            rw [Nat.add_sub_cancel, ← iteratedDeriv_succ]
            push_cast; ring
      have h1_smooth : ContDiff ℝ ⊤ (fun z : ℝ => (2 : ℝ) * (z * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z)) :=
        contDiff_const.mul (contDiff_id.mul (hsmooth (n + 1)))
      have hdiff_sub : iteratedDeriv k (fun z : ℝ => (Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ)).eval z) y =
          (2 : ℝ) * iteratedDeriv k (fun z : ℝ => z * (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y -
            iteratedDeriv k (fun z : ℝ => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval z) y := by
        rw [hrec, iteratedDeriv_sub (h1_smooth.contDiffAt.of_le (by simp))
            ((hsmooth n).contDiffAt.of_le (by simp)),
          iteratedDeriv_const_mul_field]
      rw [hdiff_sub, hmul_x k _ (hsmooth (n + 1)) y]
      have hb1 := ih (n + 1) (by omega) k L hL y hy
      have hb2 : |iteratedDeriv (k - 1) (fun z : ℝ => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y| ≤
          (5 * L * ((k : ℝ) + 1)) ^ (n + 1) := by
        have h := ih (n + 1) (by omega) (k - 1) L hL y hy
        have hle : 5 * L * (((k - 1 : ℕ) : ℝ) + 1) ≤ 5 * L * ((k : ℝ) + 1) := by
          have hk' : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          nlinarith
        exact h.trans (pow_le_pow_left₀ (by positivity) hle (n + 1))
      have hb0 := ih n (by omega) k L hL y hy
      have hb0' : (5 * L * ((k : ℝ) + 1)) ^ n ≤ (5 * L * ((k : ℝ) + 1)) ^ (n + 1) :=
        pow_le_pow_right₀ hbase (Nat.le_succ n)
      have htri : |2 * (y * iteratedDeriv k (fun z => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y +
            (k : ℝ) * iteratedDeriv (k - 1) (fun z => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y) -
            iteratedDeriv k (fun z => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval z) y| ≤
          2 * (L * (5 * L * ((k : ℝ) + 1)) ^ (n + 1) + (k : ℝ) * (5 * L * ((k : ℝ) + 1)) ^ (n + 1)) +
            (5 * L * ((k : ℝ) + 1)) ^ (n + 1) := by
        have h1 : |2 * (y * iteratedDeriv k (fun z => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y +
            (k : ℝ) * iteratedDeriv (k - 1) (fun z => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y)| ≤
            2 * (L * (5 * L * ((k : ℝ) + 1)) ^ (n + 1) + (k : ℝ) * (5 * L * ((k : ℝ) + 1)) ^ (n + 1)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
          · rw [abs_mul]; exact mul_le_mul hy hb1 (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
            exact mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg k)
        calc _ ≤ |2 * (y * iteratedDeriv k (fun z => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y +
              (k : ℝ) * iteratedDeriv (k - 1) (fun z => (Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval z) y)| +
              |iteratedDeriv k (fun z => (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval z) y| := abs_sub _ _
          _ ≤ _ := add_le_add h1 (hb0.trans hb0')
      have hstep : 2 * (L * (5 * L * ((k : ℝ) + 1)) ^ (n + 1) + (k : ℝ) * (5 * L * ((k : ℝ) + 1)) ^ (n + 1)) +
            (5 * L * ((k : ℝ) + 1)) ^ (n + 1) ≤ (5 * L * ((k : ℝ) + 1)) ^ (n + 2) := by
        have hcoeff : 2 * L + 2 * (k : ℝ) + 1 ≤ 5 * L * ((k : ℝ) + 1) := by nlinarith
        have hpow_nn : 0 ≤ (5 * L * ((k : ℝ) + 1)) ^ (n + 1) := by positivity
        calc _ = (2 * L + 2 * (k : ℝ) + 1) * (5 * L * ((k : ℝ) + 1)) ^ (n + 1) := by ring
          _ ≤ (5 * L * ((k : ℝ) + 1)) * (5 * L * ((k : ℝ) + 1)) ^ (n + 1) :=
              mul_le_mul_of_nonneg_right hcoeff hpow_nn
          _ = (5 * L * ((k : ℝ) + 1)) ^ (n + 2) := by ring
      exact htri.trans hstep

/-- `bohrRawPotential q` is globally `C^4` (`ContDiff ℝ 4`) on ALL of `ℝ` for every `0 < q < 1`
(by super-exponential `q^{n(n+1)/2}` decay dominating the Chebyshev iterated-derivative bounds on
every bounded interval `(-R, R)`). -/
theorem bohr_raw_potential_contDiff_four {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContDiff ℝ 4 (bohrRawPotential q) := by
  have hs_pos : 0 < bohrRawWallScale q :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq1))
  have hlocal : ∀ R : ℝ, 0 < R → ContDiffOn ℝ 4 (bohrRawPotential q) (Ioo (-R) R) := by
    intro R hR
    let s := bohrRawWallScale q
    let L : ℝ := max 1 (R / s)
    have hL : 1 ≤ L := le_max_left _ _
    have hterm_cd (n : ℕ) : ContDiff ℝ ⊤ (fun x : ℝ => bohrRawPotentialTerm q x n) := by
      unfold bohrRawPotentialTerm
      exact contDiff_const.mul
        ((polynomial_eval_contDiff (Polynomial.Chebyshev.T ℝ (2 * ((n : ℤ) + 1)))).comp (contDiff_id.div_const s))
    let u (k n : ℕ) : ℝ :=
      q ^ Nat.choose (n + 1) 2 * ((1 + q ^ (n + 1)) / ((n : ℝ) + 1)) *
        (s⁻¹) ^ k * (5 * L * ((k : ℝ) + 1)) ^ (2 * (n + 1))
    have hu_sum (k : ℕ) : Summable (u k) := by
      let C : ℝ := (5 * L * ((k : ℝ) + 1)) ^ 2
      have hC : 0 < C := by positivity
      have hnn (n : ℕ) : 0 ≤ u k n := by dsimp [u]; positivity
      have hrat (n : ℕ) : u k (n + 1) ≤ q ^ (n + 1) * C * u k n := by
        have hCh : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
          rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
        have hqP : q ^ (n + 1 + 1) ≤ q ^ (n + 1) := by
          rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hq1.le
        have hDiv : (1 + q ^ (n + 1 + 1)) / ((n : ℝ) + 1 + 1) ≤ (1 + q ^ (n + 1)) / ((n : ℝ) + 1) :=
          div_le_div₀ (by positivity) (add_le_add_right hqP 1) (by positivity) (by linarith)
        have hPow : (5 * L * ((k : ℝ) + 1)) ^ (2 * (n + 1 + 1)) =
            C * (5 * L * ((k : ℝ) + 1)) ^ (2 * (n + 1)) := by
          dsimp [C]; rw [show 2 * (n + 1 + 1) = 2 + 2 * (n + 1) by omega, pow_add]
        dsimp [u]
        rw [hCh, pow_add, Nat.cast_add, Nat.cast_one, hPow]
        have h1 := mul_le_mul_of_nonneg_left hDiv (show 0 ≤ q ^ (n + 1).choose 2 * q ^ (n + 1) by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (s⁻¹) ^ k * (C * (5 * L * ((k : ℝ) + 1)) ^ (2 * (n + 1))) by positivity)
        convert h2 using 1 <;> ring
      have hlim : Tendsto (fun n : ℕ => q ^ (n + 1) * C) atTop (𝓝 0) := by
        simpa [pow_succ, mul_assoc] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (q * C)
      have hev : ∀ᶠ n : ℕ in atTop, q ^ (n + 1) * C < 1 / 2 := (tendsto_order.mp hlim).2 _ (by norm_num)
      refine summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num) ?_
      filter_upwards [hev] with n hn
      rw [Real.norm_of_nonneg (hnn _), Real.norm_of_nonneg (hnn _)]
      exact (hrat n).trans (mul_le_mul_of_nonneg_right hn.le (hnn n))
    have hterm_bd (k n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) :
        ‖iteratedDeriv k (fun z : ℝ => bohrRawPotentialTerm q z n) x‖ ≤ u k n := by
      have hxy : |x / s| ≤ L := by
        rw [abs_div, abs_of_pos hs_pos]
        have hxR : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
        exact (div_le_div_of_nonneg_right hxR hs_pos.le).trans (le_max_right _ _)
      have hchain : iteratedDeriv k (fun z : ℝ => bohrRawPotentialTerm q z n) x =
          ((-1 : ℝ) ^ (n + 1) * q ^ Nat.choose (n + 1) 2 * ((1 + q ^ (n + 1)) / ((n : ℝ) + 1))) *
            ((s⁻¹) ^ k * iteratedDeriv k (fun y : ℝ => (Polynomial.Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval y) (x / s)) := by
        have hdef : (fun z : ℝ => bohrRawPotentialTerm q z n) =
            fun z => ((-1 : ℝ) ^ (n + 1) * q ^ Nat.choose (n + 1) 2 * ((1 + q ^ (n + 1)) / ((n : ℝ) + 1))) *
              (fun y : ℝ => (Polynomial.Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval y) (s⁻¹ * z) := by
          funext z; unfold bohrRawPotentialTerm
          have hcast : ((2 * (n + 1) : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) := by push_cast; ring
          rw [hcast]
          congr 1; congr 1; dsimp [s]; ring
        have hmul_comp : ∀ (j : ℕ) (f : ℝ → ℝ) (c z : ℝ),
            iteratedDeriv j (fun u => f (c * u)) z = c ^ j * iteratedDeriv j f (c * z) := by
          intro j
          induction j with
          | zero => intro f c z; simp
          | succ j ihj =>
            intro f c z
            rw [iteratedDeriv_succ, iteratedDeriv_succ]
            have hfun : iteratedDeriv j (fun u => f (c * u)) = fun u => c ^ j * iteratedDeriv j f (c * u) :=
              funext (ihj f c)
            rw [hfun, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
            ring
        rw [hdef, iteratedDeriv_const_mul_field,
          hmul_comp k (fun y : ℝ => (Polynomial.Chebyshev.T ℝ ((2 * (n + 1) : ℕ) : ℤ)).eval y) s⁻¹ x]
        congr 1; congr 1; congr 1; ring
      have hs_pos' : 0 < s := hs_pos
      rw [hchain, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos (pow_pos hq0 _),
        abs_of_nonneg (by positivity : 0 ≤ (1 + q ^ (n + 1)) / ((n : ℝ) + 1)),
        abs_of_pos (pow_pos (inv_pos.mpr hs_pos') k)]
      dsimp [u]
      have hb := chebyshev_iteratedDeriv_bound (2 * (n + 1)) k L hL (x / s) hxy
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    let g (k : ℕ) (x : ℝ) : ℝ := ∑' n, iteratedDeriv k (fun z => bohrRawPotentialTerm q z n) x
    have hg_deriv (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-R) R) : HasDerivAt (g k) (g (k + 1) x) x := by
      have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
      have hsum0 : Summable fun n => iteratedDeriv k (fun z => bohrRawPotentialTerm q z n) 0 :=
        Summable.of_norm_bounded (hu_sum k) (fun n => hterm_bd k n 0 h0)
      exact hasDerivAt_tsum_of_isPreconnected (hu_sum (k + 1)) isOpen_Ioo isPreconnected_Ioo
        (fun n y _ => by
          rw [iteratedDeriv_succ]
          exact (((hterm_cd n).of_le (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ⊤)).differentiable_iteratedDeriv k (by norm_cast; omega) y).hasDerivAt)
        (fun n y hy => hterm_bd (k + 1) n y hy) h0 hsum0 hx
    have hg_cont (k : ℕ) : ContinuousOn (g k) (Ioo (-R) R) := by
      intro x hx
      exact (hg_deriv k x hx).continuousAt.continuousWithinAt
    have hgj_cd : ∀ (m j : ℕ), ContDiffOn ℝ m (g j) (Ioo (-R) R) := by
      intro m
      induction m with
      | zero => intro j; exact contDiffOn_zero.mpr (hg_cont j)
      | succ m ihm =>
        intro j
        rw [Nat.cast_add, Nat.cast_one]
        refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ?_
        exact ⟨fun x hx => (hg_deriv j x hx).differentiableAt.differentiableWithinAt,
          fun h => absurd h (by simp),
          (ihm (j + 1)).congr fun x hx => (hg_deriv j x hx).deriv⟩
    have hneg_eq : bohrRawPotential q = fun x => -(g 0 x) := by
      funext x; simp [bohrRawPotential, g]
    rw [hneg_eq]
    exact (hgj_cd 4 0).neg
  rw [contDiff_iff_contDiffAt]
  intro x
  have hR : 0 < |x| + 1 := by positivity
  exact (hlocal (|x| + 1) hR).contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩)

/-- Right-cutoff `C^n` gluing lemma: if `h : ℝ → ℝ` is `ContDiffAt ℝ n h b` and all its derivatives
of order `0, 1, ..., n` vanish at `b`, then `fun x => if b < x then h x else 0` is `ContDiffAt ℝ n` at `b`. -/
private theorem contDiffAt_right_cutoff_of_vanishing_jet :
    ∀ (n : ℕ) (h : ℝ → ℝ) (b : ℝ),
      ContDiffAt ℝ n h b →
      (∀ k ≤ n, iteratedDeriv k h b = 0) →
      ContDiffAt ℝ n (fun x => if b < x then h x else 0) b := by
  intro n
  induction n with
  | zero =>
    intro h b hh hvan
    simp only [Nat.cast_zero, contDiffAt_zero] at hh ⊢
    obtain ⟨U, hU, hUc⟩ := hh
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hb0 : h b = 0 := by simpa using hvan 0 le_rfl
    refine ⟨Metric.ball b r, Metric.ball_mem_nhds b hr, fun x hx => ?_⟩
    rcases lt_trichotomy b x with hbx | rfl | hxb
    · have hc : ContinuousAt h x := (hUc.mono hball).continuousAt (Metric.isOpen_ball.mem_nhds hx)
      exact (hc.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hbx) fun z hz => (if_pos hz).symm)).continuousWithinAt
    · have hc : ContinuousAt h b := (hUc.mono hball).continuousAt (Metric.isOpen_ball.mem_nhds hx)
      have hcont : ContinuousAt (fun z => if b < z then h z else 0) b := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.mp hc ε hε
        refine ⟨δ, hδ, fun z hz => ?_⟩
        by_cases hbz : b < z
        · rw [if_pos hbz, if_neg (lt_irrefl b), Real.dist_eq, sub_zero]
          simpa [hb0, Real.dist_eq] using hδb hz
        · rw [if_neg hbz, if_neg (lt_irrefl b), dist_self]; exact hε
      exact hcont.continuousWithinAt
    · exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hxb) fun z hz =>
          (if_neg (not_lt.mpr (Set.mem_Iio.mp hz).le)).symm)).continuousWithinAt
  | succ n ih =>
    intro h b hh hvan
    obtain ⟨U, hU, hC⟩ := hh.contDiffOn (m := (n + 1 : ℕ)) le_rfl (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hC_ball : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) h (Metric.ball b r) := by
      have := hC.mono hball
      rwa [Nat.cast_add, Nat.cast_one] at this
    have hcd_deriv_ball : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv h) (Metric.ball b r) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mp hC_ball).2.2
    have hdiff_ball : ∀ x ∈ Metric.ball b r, DifferentiableAt ℝ h x := fun x hx =>
      (hC_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hcd_deriv_at : ContDiffAt ℝ (n : WithTop ℕ∞) (fun x => if b < x then deriv h x else 0) b := by
      apply ih (deriv h) b (hcd_deriv_ball.contDiffAt (Metric.ball_mem_nhds b hr))
      intro k hk
      rw [← iteratedDeriv_succ']
      exact hvan (k + 1) (Nat.succ_le_succ hk)
    obtain ⟨U', hU', hC'⟩ := hcd_deriv_at.contDiffOn (m := (n : ℕ)) le_rfl (by simp)
    obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp hU'
    let ρ : ℝ := min r r'
    have hρ : 0 < ρ := lt_min hr hr'
    have hρ_sub1 : Metric.ball b ρ ⊆ Metric.ball b r := Metric.ball_subset_ball (min_le_left _ _)
    have hρ_sub2 : Metric.ball b ρ ⊆ U' := (Metric.ball_subset_ball (min_le_right _ _)).trans hball'
    have hderiv_on : ∀ x ∈ Metric.ball b ρ,
        HasDerivAt (fun z => if b < z then h z else 0) (if b < x then deriv h x else 0) x := by
      intro x hx
      have hdx : DifferentiableAt ℝ h x := hdiff_ball x (hρ_sub1 hx)
      rcases lt_trichotomy b x with hbx | rfl | hxb
      · rw [if_pos hbx]
        exact hdx.hasDerivAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hbx) fun z hz => if_pos hz)
      · rw [if_neg (lt_irrefl b)]
        have hb0 : h b = 0 := by simpa using hvan 0 (Nat.zero_le _)
        have hdb0 : deriv h b = 0 := by simpa using hvan 1 (by omega)
        have hhd : HasDerivAt h 0 b := hdb0 ▸ hdx.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope_zero] at hhd ⊢
        rw [Metric.tendsto_nhds] at hhd ⊢
        intro ε hε
        filter_upwards [hhd ε hε] with t ht
        by_cases ht0 : 0 < t
        · have hbt : b < b + t := by linarith
          rw [if_pos hbt, if_neg (lt_irrefl b), sub_zero]
          simpa [hb0] using ht
        · have hbt : ¬ b < b + t := by linarith
          rw [if_neg hbt, if_neg (lt_irrefl b), sub_zero, smul_zero, dist_self]
          exact hε
      · rw [if_neg (not_lt.mpr hxb.le)]
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hxb) fun z hz => if_neg (not_lt.mpr (Set.mem_Iio.mp hz).le))
    have hcd_on : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (fun z => if b < z then h z else 0) (Metric.ball b ρ) :=
      (contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mpr
        ⟨fun x hx => (hderiv_on x hx).differentiableAt.differentiableWithinAt,
         fun h => absurd h (by simp),
         (hC'.mono hρ_sub2).congr fun x hx => (hderiv_on x hx).deriv⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact hcd_on.contDiffAt (Metric.ball_mem_nhds b hρ)

/-- Genuine `C^4` regular confining global extension of `bohrRawPotential q` beyond the wall
`[-b_q, b_q]` (`b_q = bohrRawWallScale q * bohrRawWallFactor q > bohrRawRadius lam`):
agrees identically with `bohrRawPotential q` on `[-b_q, b_q]`, matches its 4-jet at `±b_q` via the
degree-4 Taylor polynomial, and adds a confining `c * (|x| - b_q)^6` exterior growth term.
Note: one-cut equilibrium regularity of the extended global potential on `ℝ` remains a stated
continuum RMT premise in `PublishedRMTEdgePackage`. -/
def bohrC4GlobalPotential (q c x : ℝ) : ℝ :=
  let b := bohrRawWallScale q * bohrRawWallFactor q
  if b < x then
    (∑ k ∈ Finset.range 5,
      (iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)) * (x - b) ^ k) +
      c * (x - b) ^ 6
  else if x < -b then
    (∑ k ∈ Finset.range 5,
      (iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)) * (-x - b) ^ k) +
      c * (-x - b) ^ 6
  else
    bohrRawPotential q x

private theorem bohrRawPotential_even (q x : ℝ) :
    bohrRawPotential q (-x) = bohrRawPotential q x := by
  unfold bohrRawPotential
  congr 1
  refine tsum_congr fun n => ?_
  unfold bohrRawPotentialTerm
  rw [neg_div, Polynomial.Chebyshev.T_eval_neg, Int.negOnePow_even _ ⟨(n : ℤ) + 1, by ring⟩]
  simp

private theorem iteratedDeriv_sub_pow_at (b : ℝ) (j k : ℕ) :
    iteratedDeriv k (fun x : ℝ => (x - b) ^ j) b = if k = j then (j.factorial : ℝ) else 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ k ihk =>
    rw [iteratedDeriv_succ']
    cases j with
    | zero =>
      have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := funext fun z => deriv_const z 1
      simp only [pow_zero, h0, iteratedDeriv_const_zero, Nat.succ_ne_zero, ↓reduceIte]
    | succ j =>
      have hd : deriv (fun x : ℝ => (x - b) ^ (j + 1)) = fun x => ((j + 1 : ℕ) : ℝ) * (x - b) ^ j := by
        funext x
        have h1 : HasDerivAt (fun z => z - b) 1 x := (hasDerivAt_id x).sub_const b
        have h2 := (h1.pow (j + 1)).deriv
        rwa [mul_one] at h2
      rw [hd, iteratedDeriv_const_mul_field, ihk j]
      by_cases hkj : k = j
      · subst hkj; simp [Nat.factorial_succ]
      · simp [hkj]

/-- For every `λ > 0`, the native support radius `a_q = bohrRawRadius λ` lies strictly inside the
wall half-width `b_q = bohrRawWallScale q * bohrRawWallFactor q`, so `[-a_q, a_q] ⊆ [-b_q, b_q]`. -/
theorem bohr_raw_radius_lt_wall {lam : ℝ} (hlam : 0 < lam) :
    let q := canonicalHeatQ lam
    let a := bohrRawRadius lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    0 < a ∧ a < b ∧ Icc (-a) a ⊆ Icc (-b) b := by
  dsimp only
  let q := canonicalHeatQ lam
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have ha : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq1))
  have hF : 1 < bohrRawWallFactor q := by
    rw [bohrRawWallFactor, show q = canonicalHeatQ lam from rfl, canonicalHeatQ, Real.log_exp,
      neg_neg, lt_add_iff_pos_right]
    exact lt_min
      (div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr (div_pos hlam two_pos).ne')) (by norm_num))
      (div_pos (sq_pos_of_pos hlam) (by norm_num))
  have hab : bohrRawRadius lam < bohrRawWallScale q * bohrRawWallFactor q := by
    change bohrRawWallScale q < bohrRawWallScale q * bohrRawWallFactor q
    simpa only [mul_one] using mul_lt_mul_of_pos_left hF ha
  exact ⟨ha, hab, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- Properties of the genuine `C^4` confining global extension `bohrC4GlobalPotential q c`:
1. Globally `ContDiff ℝ 4` on ALL of `ℝ`;
2. Even on `ℝ`;
3. Exact agreement with `bohrRawPotential q` on the full wall `[-b_q, b_q]` and on the native
   support `[-a_q, a_q]`;
4. Confining growth to `+∞` at both `+∞` and `-∞` for every `c > 0`. -/
theorem bohr_c4_global_potential_properties
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let a := bohrRawRadius lam
    ContDiff ℝ 4 (bohrC4GlobalPotential q c) ∧
    (∀ x, bohrC4GlobalPotential q c (-x) = bohrC4GlobalPotential q c x) ∧
    EqOn (bohrC4GlobalPotential q c) (bohrRawPotential q) (Icc (-b) b) ∧
    EqOn (bohrC4GlobalPotential q c) (bohrRawPotential q) (Icc (-a) a) ∧
    Tendsto (bohrC4GlobalPotential q c) atTop atTop ∧
    Tendsto (bohrC4GlobalPotential q c) atBot atTop := by
  dsimp only
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  let a := bohrRawRadius lam
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hrad := bohr_raw_radius_lt_wall hlam
  have hb_pos : 0 < b := lt_trans hrad.1 hrad.2.1
  have heven : ∀ x, bohrC4GlobalPotential q c (-x) = bohrC4GlobalPotential q c x := by
    intro x
    unfold bohrC4GlobalPotential
    dsimp only
    change (if b < -x then _ else if -x < -b then _ else _) = (if b < x then _ else if x < -b then _ else _)
    by_cases h1 : b < x
    · have h2 : ¬ b < -x := by linarith
      have h3 : -x < -b := by linarith
      simp [h1, h2, h3]
    · by_cases h2 : x < -b
      · have h3 : b < -x := by linarith
        simp [h1, h2, h3]
      · have h3 : ¬ b < -x := by linarith
        have h4 : ¬ -x < -b := by linarith
        simp [h1, h2, h3, h4, bohrRawPotential_even]
  have hwall : EqOn (bohrC4GlobalPotential q c) (bohrRawPotential q) (Icc (-b) b) := by
    intro x hx
    unfold bohrC4GlobalPotential
    dsimp only
    rw [if_neg (not_lt.mpr hx.2), if_neg (not_lt.mpr hx.1)]
  have hsupp : EqOn (bohrC4GlobalPotential q c) (bohrRawPotential q) (Icc (-a) a) :=
    hwall.mono hrad.2.2
  let P_R (x : ℝ) : ℝ :=
    (∑ k ∈ Finset.range 5, (iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)) * (x - b) ^ k) +
      c * (x - b) ^ 6
  have hPR_cd : ContDiff ℝ 4 P_R :=
    (ContDiff.sum fun k _ => contDiff_const.mul ((contDiff_id.sub contDiff_const).pow k)).add
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 6))
  have hV_cd : ContDiff ℝ 4 (bohrRawPotential q) := bohr_raw_potential_contDiff_four hq0 hq1
  have hcd_at_b : ContDiffAt ℝ 4 (bohrC4GlobalPotential q c) b := by
    have hev : bohrC4GlobalPotential q c =ᶠ[𝓝 b]
        fun x => bohrRawPotential q x + (if b < x then P_R x - bohrRawPotential q x else 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -b < b)] with x hx
      unfold bohrC4GlobalPotential
      dsimp only [P_R]
      rw [if_neg (not_lt.mpr (Set.mem_Ioi.mp hx).le)]
      split_ifs <;> ring
    refine (ContDiffAt.add hV_cd.contDiffAt ?_).congr_of_eventuallyEq hev
    refine contDiffAt_right_cutoff_of_vanishing_jet 4 (fun x => P_R x - bohrRawPotential q x) b
      (hPR_cd.contDiffAt.sub hV_cd.contDiffAt) ?_
    intro k hk
    change iteratedDeriv k (P_R - bohrRawPotential q) b = 0
    rw [iteratedDeriv_sub (hPR_cd.contDiffAt.of_le (by exact_mod_cast hk))
      (hV_cd.contDiffAt.of_le (by exact_mod_cast hk))]
    have hPR_k : iteratedDeriv k P_R b = iteratedDeriv k (bohrRawPotential q) b := by
      have hcd_sum : ContDiffAt ℝ k (fun x => ∑ j ∈ Finset.range 5,
          (iteratedDeriv j (bohrRawPotential q) b / (j.factorial : ℝ)) * (x - b) ^ j) b :=
        ContDiffAt.sum fun j _ => contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow j)
      have hcd_c6 : ContDiffAt ℝ k (fun x => c * (x - b) ^ 6) b :=
        contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 6)
      have hPR_eq : P_R = (fun x => ∑ j ∈ Finset.range 5,
          (iteratedDeriv j (bohrRawPotential q) b / (j.factorial : ℝ)) * (x - b) ^ j) +
          (fun x => c * (x - b) ^ 6) := rfl
      rw [hPR_eq, iteratedDeriv_add hcd_sum hcd_c6, iteratedDeriv_const_mul_field,
        iteratedDeriv_sub_pow_at b 6 k, if_neg (by omega), mul_zero, add_zero]
      have hsum_fn : (fun x => ∑ j ∈ Finset.range 5,
          (iteratedDeriv j (bohrRawPotential q) b / (j.factorial : ℝ)) * (x - b) ^ j) =
          ∑ j ∈ Finset.range 5, fun x =>
            (iteratedDeriv j (bohrRawPotential q) b / (j.factorial : ℝ)) * (x - b) ^ j := by
        funext x; simp [Finset.sum_apply]
      rw [hsum_fn, iteratedDeriv_sum (fun j _ => contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow j))]
      have hterm (j : ℕ) :
          iteratedDeriv k (fun x => (iteratedDeriv j (bohrRawPotential q) b / (j.factorial : ℝ)) * (x - b) ^ j) b =
            if k = j then iteratedDeriv j (bohrRawPotential q) b else 0 := by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_at b j k]
        by_cases hkj : k = j
        · rw [if_pos hkj, if_pos hkj, div_mul_cancel₀]
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        · rw [if_neg hkj, if_neg hkj, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk_not; exfalso; exact hk_not (Finset.mem_range.mpr (by omega))
    rw [hPR_k, sub_self]
  have hcd : ContDiff ℝ 4 (bohrC4GlobalPotential q c) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_trichotomy b x with hbx | rfl | hxb
    · refine hPR_cd.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hbx] with z hz
      unfold bohrC4GlobalPotential; dsimp only [P_R]
      change (if b < z then _ else _) = _
      rw [if_pos (Set.mem_Ioi.mp hz)]
    · exact hcd_at_b
    · rcases lt_trichotomy x (-b) with hxm | rfl | hmx
      · have hcd_neg : ContDiffAt ℝ 4 (fun z => P_R (-z)) x :=
          hPR_cd.contDiffAt.comp x contDiffAt_id.neg
        refine hcd_neg.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Iio.mem_nhds hxm] with z hz
        unfold bohrC4GlobalPotential; dsimp only [P_R]
        change (if b < z then _ else if z < -b then _ else _) = _
        rw [if_neg (by linarith [Set.mem_Iio.mp hz]), if_pos (Set.mem_Iio.mp hz)]
      · have hcomp : ContDiffAt ℝ 4 (fun z => bohrC4GlobalPotential q c (-z)) (-b) :=
          (by simpa using hcd_at_b : ContDiffAt ℝ 4 (bohrC4GlobalPotential q c) (-(-b))).comp (-b) contDiffAt_id.neg
        exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (heven z).symm)
      · refine hV_cd.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hmx, hxb⟩] with z hz
        exact hwall ⟨hz.1.le, hz.2.le⟩
  have htop : Tendsto (bohrC4GlobalPotential q c) atTop atTop := by
    have hPR_top : Tendsto P_R atTop atTop := by
      let M : ℝ := ∑ k ∈ Finset.range 5, |iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)|
      have hlin : Tendsto (fun x : ℝ => (c / 2) * (x - b) ^ 6) atTop atTop := by
        have hsub : Tendsto (fun x : ℝ => x - b) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-b) tendsto_id
        have hpow : Tendsto (fun x : ℝ => (x - b) ^ 6) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp hsub
        exact hpow.const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (b + max 1 (2 * M / c))] with x hx
      have ht1 : 1 ≤ x - b := by linarith [le_max_left 1 (2 * M / c)]
      have htM : 2 * M / c ≤ x - b := by linarith [le_max_right 1 (2 * M / c)]
      have hsum_le : |∑ k ∈ Finset.range 5,
          (iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)) * (x - b) ^ k| ≤ M * (x - b) ^ 5 := by
        calc _ ≤ ∑ k ∈ Finset.range 5,
              |(iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)) * (x - b) ^ k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range 5,
              |iteratedDeriv k (bohrRawPotential q) b / (k.factorial : ℝ)| * (x - b) ^ 5 := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ x - b) k)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
          _ = M * (x - b) ^ 5 := by rw [← Finset.sum_mul]
      have hdom : M * (x - b) ^ 5 ≤ (c / 2) * (x - b) ^ 6 := by
        have h1 : M ≤ (c / 2) * (x - b) := by
          have := (div_le_iff₀ hc).mp htM; linarith
        have hpow5 : 0 ≤ (x - b) ^ 5 := by positivity
        calc M * (x - b) ^ 5 ≤ ((c / 2) * (x - b)) * (x - b) ^ 5 :=
              mul_le_mul_of_nonneg_right h1 hpow5
          _ = (c / 2) * (x - b) ^ 6 := by ring
      have hlo := (abs_le.mp hsum_le).1
      dsimp only [P_R]; linarith
    refine hPR_top.congr' ?_
    filter_upwards [eventually_gt_atTop b] with x hx
    unfold bohrC4GlobalPotential; dsimp only [P_R]
    change _ = if b < x then _ else _
    rw [if_pos hx]
  have hbot : Tendsto (bohrC4GlobalPotential q c) atBot atTop := by
    have hcomp := htop.comp tendsto_neg_atBot_atTop
    exact hcomp.congr fun x => heven x
  exact ⟨hcd, heven, hwall, hsupp, htop, hbot⟩

/-- Continuous-mapping pushforward of weak convergence of probability measures on `ℝ` under
scalar multiplication `t ↦ c * t`. -/
private theorem probability_measure_tendsto_map_const_mul
    (P : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ) (c : ℝ)
    (hlim : Tendsto P atTop (𝓝 ν)) :
    let f : ℝ → ℝ := fun t => c * t
    have hf : Continuous f := continuous_const.mul continuous_id
    Tendsto (fun n => (P n).map hf.aemeasurable) atTop (𝓝 (ν.map hf.aemeasurable)) := by
  intro f hf
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢
  intro g
  let gf : BoundedContinuousFunction ℝ ℝ := g.compContinuous ⟨f, hf⟩
  have hmap_int (Q : ProbabilityMeasure ℝ) :
      (∫ y, g y ∂(Q.map hf.aemeasurable : Measure ℝ)) = ∫ x, gf x ∂(Q : Measure ℝ) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  simpa only [hmap_int] using hlim gf

/-- Exact reflected edge density scaling conversion between `BohrRawQEdge` (`k = 1`, leading
coefficient `1`) and Wigner/BEY/RRV (`k = π^(2/3)`, leading coefficient `1 / π`):
1. `bohrRawQDensity lam (a - ell / (π^(2/3) * bohrRawQEdgeScale lam)) / (π^(2/3) * bohrRawQEdgeScale lam)`
   `= (1 / π) * √ell * R (ell / π^(2/3))` with `R(s) - 1 = O(s)`;
2. `bohrRawSecondEdge lam 1 hD x = π^(-(2/3)) * bohrRawSecondEdge lam (π^(2/3)) hD x` identically;
3. Under `t ↦ π^(-(2/3)) * t`, the preimage of `Iio 0` is `Iio 0` and the preimage of
   `Iio (-π^(-(2/3)))` is `Iio (-1)`. -/
theorem bohr_raw_edge_rrv_to_qedge_scaling_conversion
    {lam : ℝ} (hlam : 0 < lam) :
    (∃ R : ℝ → ℝ,
      (fun ell => R ell - 1) =O[𝓝 (0 : ℝ)] (fun ell => ell) ∧
      ∀ ell ∈ Set.Icc 0 (2 * bohrRawRadius lam * (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)),
        bohrRawQDensity lam (bohrRawRadius lam - ell / (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)) /
          (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam) =
        (1 / Real.pi) * Real.sqrt ell * R (ell / Real.pi ^ (2 / 3 : ℝ))) ∧
    (∀ {D : ℕ} (hD : 2 ≤ D) (x : Fin D → ℝ),
      bohrRawSecondEdge lam 1 hD x =
        Real.pi ^ (-(2 / 3 : ℝ)) * bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) hD x) ∧
    (((fun t : ℝ => Real.pi ^ (-(2 / 3 : ℝ)) * t) ⁻¹' Set.Iio (0 : ℝ)) = Set.Iio (0 : ℝ)) ∧
    (((fun t : ℝ => Real.pi ^ (-(2 / 3 : ℝ)) * t) ⁻¹' Set.Iio (-Real.pi ^ (-(2 / 3 : ℝ)))) =
      Set.Iio (-1 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi23 : 0 < Real.pi ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hpi _
  have hpin23 : 0 < Real.pi ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hpi _
  have hprod_pi : Real.pi ^ (-(2 / 3 : ℝ)) * Real.pi ^ (2 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hpi]; norm_num
  obtain ⟨hs_pos, R, hR_O, hR_eq⟩ := bohr_raw_q_reflected_edge hlam
  refine ⟨⟨R, hR_O, fun ell hell => ?_⟩, fun {D} hD x => ?_, ?_, ?_⟩
  · have hell' : ell / Real.pi ^ (2 / 3 : ℝ) ∈ Set.Icc 0 (2 * bohrRawRadius lam * bohrRawQEdgeScale lam) := by
      refine ⟨div_nonneg hell.1 hpi23.le, (div_le_iff₀ hpi23).mpr ?_⟩
      linarith [hell.2]
    have href := hR_eq (ell / Real.pi ^ (2 / 3 : ℝ)) hell'
    unfold bohrReflectedQDensity at href
    have hdiv_arg : ell / (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam) =
        (ell / Real.pi ^ (2 / 3 : ℝ)) / bohrRawQEdgeScale lam := by
      rw [div_div]
    have hdiv_out : bohrRawQDensity lam (bohrRawRadius lam - ell / (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)) /
          (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam) =
        (bohrRawQDensity lam (bohrRawRadius lam - (ell / Real.pi ^ (2 / 3 : ℝ)) / bohrRawQEdgeScale lam) /
          bohrRawQEdgeScale lam) / Real.pi ^ (2 / 3 : ℝ) := by
      rw [hdiv_arg, mul_comm (Real.pi ^ (2 / 3 : ℝ)), ← div_div]
    rw [hdiv_out, href, Real.sqrt_div hell.1]
    have hsqrt_pi : Real.sqrt (Real.pi ^ (2 / 3 : ℝ)) * Real.pi ^ (2 / 3 : ℝ) = Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le, ← Real.rpow_add hpi]
      norm_num
    calc Real.sqrt ell / Real.sqrt (Real.pi ^ (2 / 3 : ℝ)) * R (ell / Real.pi ^ (2 / 3 : ℝ)) /
            Real.pi ^ (2 / 3 : ℝ)
        = Real.sqrt ell * R (ell / Real.pi ^ (2 / 3 : ℝ)) /
            (Real.sqrt (Real.pi ^ (2 / 3 : ℝ)) * Real.pi ^ (2 / 3 : ℝ)) := by ring
      _ = (1 / Real.pi) * Real.sqrt ell * R (ell / Real.pi ^ (2 / 3 : ℝ)) := by
          rw [hsqrt_pi]; ring
  · unfold bohrRawSecondEdge hardBohrAnalysisScale
    calc 1 * bohrRawQEdgeScale lam * (D : ℝ) ^ (2 / 3 : ℝ) *
          (bohrRawRadius lam - x (bohrTopDiary hD 0))
        = (Real.pi ^ (-(2 / 3 : ℝ)) * Real.pi ^ (2 / 3 : ℝ)) * bohrRawQEdgeScale lam *
          (D : ℝ) ^ (2 / 3 : ℝ) * (bohrRawRadius lam - x (bohrTopDiary hD 0)) := by rw [hprod_pi]
      _ = Real.pi ^ (-(2 / 3 : ℝ)) *
          (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam * (D : ℝ) ^ (2 / 3 : ℝ) *
            (bohrRawRadius lam - x (bohrTopDiary hD 0))) := by ring
  · ext t
    simp only [Set.mem_preimage, Set.mem_Iio]
    exact mul_neg_iff.trans (by
      constructor
      · rintro (⟨_, ht⟩ | ⟨hneg, _⟩); exact ht; linarith
      · intro ht; exact Or.inl ⟨hpin23, ht⟩)
  · ext t
    simp only [Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro h
      have h1 : Real.pi ^ (-(2 / 3 : ℝ)) * t < Real.pi ^ (-(2 / 3 : ℝ)) * (-1) := by linarith
      exact (mul_lt_mul_iff_right₀ hpin23).mp h1
    · intro h
      have h1 := mul_lt_mul_of_pos_left h hpin23
      linarith

/-- Minimal typed published-RMT edge record for `prop:cooling` (iv) (`app_g.tex:284-314`),
pinned LITERALLY to our constructed `C^4` confining global extension
`V_ext := bohrC4GlobalPotential (canonicalHeatQ lam) c_ext` (`c_ext > 0`) and stating `hEdgeWeak`
in the exact Wigner/BEY/RRV `(1 / π) √ell` normalization (`k = π^(2/3)`, scale
`(π C_q)^(2/3) = π^(2/3) bohrRawQEdgeScale lam`), whence `bohr_hard_clip_published_rmt_fidelity_return`
proves the explicit `π^(-(2/3))` continuous-mapping conversion to `bohrRawSecondEdge lam 1` (with
`Iio 0` invariance and `Iio (-π^(-(2/3)))` tail mass), discharges the `exp(-430) / 9` drift tube via
`BohrAiryTube.bohr_airy_wiener_tube`, and derives the `1 - exp(-430) / 12` fidelity limsup. -/
structure PublishedRMTEdgePackage (lam c_ext : ℝ) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) where
  Ω_B : Type
  instMeasB : MeasurableSpace Ω_B
  μ_B : @Measure Ω_B instMeasB
  instProbB : @IsProbabilityMeasure Ω_B instMeasB μ_B
  B_proc : ℝ → Ω_B → ℝ
  hB_cont : ∀ ω, Continuous (fun t => B_proc t ω)
  hB_meas : ∀ t, @Measurable Ω_B ℝ instMeasB _ (B_proc t)
  /-- Standard Brownian terminal law `B(2) ~ 𝒩(0, 2)` on `(Ω_B, μ_B)`. -/
  hB_terminal : letI := instMeasB; μ_B.map (B_proc 2) = ProbabilityTheory.gaussianReal 0 2
  /-- Nested dense evaluation grids, filtrations, and Girsanov-tilted squared-submartingale /
  second-moment bounds on `[0, 2]` feeding `BohrAiryTube.bohr_airy_wiener_tube`. -/
  τ_grid : ℕ → ℕ → ℝ
  N_grid : ℕ → ℕ
  𝒢_grid : ℕ → MeasureTheory.Filtration ℕ instMeasB
  hGrid_nested : Monotone (fun n => (τ_grid n) '' Set.Iic (N_grid n))
  hGrid_dense : Set.Icc (0 : ℝ) 2 ⊆ closure (⋃ n, (τ_grid n) '' Set.Iic (N_grid n))
  hTubeMeas : @MeasurableSet Ω_B instMeasB {ω | ∀ t ∈ Set.Icc (0 : ℝ) 2, |B_proc t ω + 20 * t| ≤ 3 / 2}
  hGrid_tilted :
    letI := instMeasB
    let tilted := μ_B.withDensity (fun ω => ENNReal.ofReal (Real.exp (-20 * B_proc 2 ω - 400)))
    (∀ n, Submartingale (fun k ω => (B_proc (τ_grid n k) ω + 20 * τ_grid n k) ^ 2) (𝒢_grid n) tilted) ∧
    (∀ n, (∫ ω, (B_proc (τ_grid n (N_grid n)) ω + 20 * τ_grid n (N_grid n)) ^ 2 ∂tilted) ≤ 2)
  ψ_ground : Ω_B → ℝ → ℝ
  Λ₂ : Ω_B → ℝ
  hΛ₂_meas : @Measurable Ω_B ℝ instMeasB _ Λ₂
  /-- Explicit one-cut regular equilibrium variational condition on `bohrC4GlobalPotential (canonicalHeatQ lam) c_ext`
  with equilibrium density `bohrRawQDensity lam` supported on `[-bohrRawRadius lam, bohrRawRadius lam]`. -/
  ℓ_eq : ℝ
  hOneCutRegularEquilibrium :
    let V_ext := bohrC4GlobalPotential (canonicalHeatQ lam) c_ext
    (∀ x ∈ Set.Icc (-bohrRawRadius lam) (bohrRawRadius lam),
      2 * (∫ y : ℝ, Real.log |x - y| * bohrRawQDensity lam y) - V_ext x = ℓ_eq) ∧
    (∀ x : ℝ, bohrRawRadius lam < |x| →
      2 * (∫ y : ℝ, Real.log |x - y| * bohrRawQDensity lam y) - V_ext x < ℓ_eq)
  hZ₀ : ∀ n, bohrGlobalRawWeight (D n) (bohrC4GlobalPotential (canonicalHeatQ lam) c_ext) univ ≠ 0
  hZfin : ∀ n, bohrGlobalRawWeight (D n) (bohrC4GlobalPotential (canonicalHeatQ lam) c_ext) univ ≠ ⊤
  γ : ∀ n, Fin (D n) → ℝ
  hγ : ∀ n i, |γ n i| ≤ bohrRawRadius lam
  c_rig : ℝ
  hc_rig : 0 < c_rig
  /-- Published Theorem 1: per-slot edge rigidity at `ξ = 1/3` on `bohrC4GlobalPotential`. -/
  hRigidity :
    ∀ᶠ n in atTop, ∀ i : Fin (D n),
      (bohrGlobalRawLaw (D n) (bohrC4GlobalPotential (canonicalHeatQ lam) c_ext)).real
        {x | bohrRawRigidityRadius i < |x i - γ n i|} ≤ Real.exp (-(D n : ℝ) ^ c_rig)
  /-- Published Theorem 2 (Bourgade–Erdős–Yau): reflected second-edge weak convergence on
  `bohrC4GlobalPotential` in the exact Wigner/BEY/RRV `(1 / π) √ell` normalization
  (`k = π^(2/3)`, scale `(π C_q)^(2/3) = π^(2/3) bohrRawQEdgeScale lam`) to `ν_Airy = Law Λ₂`. -/
  hEdgeWeak :
    let μ_glob (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrGlobalRawLaw (D n) (bohrC4GlobalPotential (canonicalHeatQ lam) c_ext),
        bohr_global_raw_probability _ _ (hZ₀ n) (hZfin n)⟩
    let ν_Airy : ProbabilityMeasure ℝ :=
      letI := instMeasB; letI := instProbB
      ⟨μ_B.map Λ₂, Measure.isProbabilityMeasure_map hΛ₂_meas.aemeasurable⟩
    Tendsto (fun n => (μ_glob n).map
      ((measurable_const.mul (measurable_const.sub
        (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
        AEMeasurable (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n))
          (μ_glob n : Measure (Fin (D n) → ℝ))))
      atTop (𝓝 ν_Airy)
  /-- Published Theorem 3 (Ramírez–Rider–Virág): orthogonal Rayleigh bound for `Λ₂`. -/
  hRRV_Rayleigh :
    letI := instMeasB
    ∀ᵐ ω ∂μ_B, Continuous (ψ_ground ω) ∧
      ∀ f g, BohrAiryCompactTrial f g →
        (∫ x in Ioi (0 : ℝ), (f x) ^ 2) = 1 →
        (∫ x in Ioi (0 : ℝ), f x * ψ_ground ω x) = 0 →
        Λ₂ ω ≤ bohrAiryDirichletForm (fun t => B_proc t ω) f g

set_option maxHeartbeats 1500000 in
/-- The hard-wall spectral limit and its negative tail imply both native
clipping bounds on the ordered spectrum, with the supplied mode correction. -/
theorem bohr_hard_clip_from_wall_limit
    {margin : ℝ} (hmargin : 0 < margin) {lam C_en : ℝ} (hlam : 0 < lam) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (ν_Airy : ProbabilityMeasure ℝ)
    (A L B₀ B₁ : ℕ → ℝ) (φ φ' : ℕ → ℝ → ℝ) (hL : ∀ m, 0 ≤ L m)
    (hMeas : ∀ m, Measurable (φ m))
    (hφ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + margin)) (b + margin) → HasDerivAt (φ m) (φ' m z) z)
    (h₀ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + margin)) (b + margin) → |φ m z| ≤ B₀ m)
    (h₁ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + margin)) (b + margin) → |φ' m z| ≤ B₁ m)
    (hs₀ : Summable (fun m => |A m| * (m + 1 : ℝ) ^ 2 * L m * B₀ m))
    (hs₁ : Summable (fun m => |A m| * (m + 1 : ℝ) ^ 2 * L m * B₁ m))
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) A L φ s))
        (clock n s)) Qubit (K n s)) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let μwallP (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨μwall n, (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam) A L φ
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, Integrable (F n) (μwall n)) →
    Tendsto (fun n => (μwallP n).map
      ((measurable_const.mul (measurable_const.sub
        (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
        AEMeasurable (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n))
          (μwallP n : Measure (Fin (D n) → ℝ)))) atTop (𝓝 ν_Airy) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Airy : Measure ℝ) (Iio (-1)) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 := by
  dsimp only
  intro hF hlim_wall hν_mass
  let q := canonicalHeatQ lam
  let a := bohrRawRadius lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have ha_pos : 0 < a := (bohr_raw_radius_lt_wall hlam).1
  have hκ_pos : 0 < Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (bohr_raw_q_reflected_edge hlam).1
  let μwallP (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
    ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
      (bohr_soft_actual_raw_spacing_normalized (hD n) hq0 hq1).1⟩
  -- Restrict to the full-measure ordered wall so order and the wall bounds hold pointwise.
  let S (n : ℕ) := {s : Fin (D n) → ℝ // s ∈ bohrOrderedSpectrum (D n) (-b) b}
  have hS_meas (n : ℕ) : MeasurableSet (bohrOrderedSpectrum (D n) (-b) b) :=
    bohrOrderedSpectrum_measurable (D n) (-b) b
  have hS_compl_zero (n : ℕ) :
      (μwallP n : Measure (Fin (D n) → ℝ)) (bohrOrderedSpectrum (D n) (-b) b)ᶜ = 0 := by
    change bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
      (bohrOrderedSpectrum (D n) (-b) b)ᶜ = 0
    unfold bohrRawSpectrumLaw
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (hS_meas n).compl,
      Measure.restrict_restrict (hS_meas n).compl, compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure, mul_zero]
  have hS_one (n : ℕ) : (μwallP n : Measure (Fin (D n) → ℝ)) (bohrOrderedSpectrum (D n) (-b) b) = 1 := by
    have h1 := prob_compl_eq_zero_iff (μ := (μwallP n : Measure (Fin (D n) → ℝ))) (hS_meas n)
    exact h1.mp (hS_compl_zero n)
  let μS (n : ℕ) : ProbabilityMeasure (S n) :=
    ⟨(μwallP n : Measure (Fin (D n) → ℝ)).comap Subtype.val,
      ⟨by
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs => (hS_meas n).subtype_image hs) _ MeasurableSet.univ,
          Set.image_univ, Subtype.range_coe]
        exact hS_one n⟩⟩
  have hmap_val (n : ℕ) :
      (μS n : Measure (S n)).map Subtype.val = (μwallP n : Measure (Fin (D n) → ℝ)) := by
    ext A hA
    rw [Measure.map_apply measurable_subtype_coe hA]
    change ((μwallP n : Measure (Fin (D n) → ℝ)).comap Subtype.val) (Subtype.val ⁻¹' A) = _
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs => (hS_meas n).subtype_image hs) _ (measurable_subtype_coe hA),
      Set.image_preimage_eq_inter_range, Subtype.range_coe]
    have hsub : A = (A ∩ bohrOrderedSpectrum (D n) (-b) b) ∪ (A ∩ (bohrOrderedSpectrum (D n) (-b) b)ᶜ) := by
      ext x; simp
    have hdisj : Disjoint (A ∩ bohrOrderedSpectrum (D n) (-b) b) (A ∩ (bohrOrderedSpectrum (D n) (-b) b)ᶜ) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
    have h0 : (μwallP n : Measure (Fin (D n) → ℝ)) (A ∩ (bohrOrderedSpectrum (D n) (-b) b)ᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right (hS_compl_zero n)
    conv_rhs => rw [hsub, measure_union hdisj (hA.inter (hS_meas n).compl), h0, add_zero]
  have hlim_S :
      Tendsto (fun n => (μS n).map
        ((measurable_const.mul (measurable_const.sub
          ((measurable_pi_apply (bohrTopDiary (hD n) 0)).comp measurable_subtype_coe))).aemeasurable :
          AEMeasurable (fun s : S n => bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n) s.val)
            (μS n : Measure (S n))))
        atTop (𝓝 ν_Airy) := by
    refine hlim_wall.congr fun n => ?_
    apply Subtype.ext
    change ((μwallP n : Measure (Fin (D n) → ℝ)).map (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n))) =
      ((μS n : Measure (S n)).map ((bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n)) ∘ Subtype.val))
    have hmeas_edge : Measurable (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n)) :=
      measurable_const.mul (measurable_const.sub (measurable_pi_apply (bohrTopDiary (hD n) 0)))
    rw [← Measure.map_map hmeas_edge measurable_subtype_coe, hmap_val n]
  have hspec_eq (n : ℕ) (s : S n) :
      hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s =
        hardBohrLatentSpectrum (μwallP n : Measure (Fin (D n) → ℝ)) id a A L φ s.val := by
    funext i
    unfold hardBohrLatentSpectrum
    dsimp only
    congr 1
    have htr_eq : ∀ m,
        (∫ t : S n, ∑ j : Fin (D n), (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval (t.val j / a)
            ∂(μS n : Measure (S n))) =
        (∫ t : Fin (D n) → ℝ, ∑ j : Fin (D n), (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval (t j / a)
            ∂(μwallP n : Measure (Fin (D n) → ℝ))) := by
      intro m
      rw [← hmap_val n, integral_map measurable_subtype_coe.aemeasurable]
      exact (continuous_finset_sum Finset.univ fun j _ =>
        (Polynomial.continuous (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1))).comp
          (Continuous.div_const (continuous_apply j : Continuous fun t : Fin (D n) → ℝ => t j) a)).aestronglyMeasurable
    congr 1
    funext m
    congr 1
    exact htr_eq m
  let decS (n : ℕ) (s : S n) :
      KrausFamily (BohrRadiation
        (hardBohrEnergy a C_en (hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s))
        (clock n s.val)) Qubit (K n s.val) :=
    hspec_eq n s ▸ decoder n s.val
  have hF_eq (n : ℕ) (s : S n) :
      bohrDiaryFidelity (hardBohrEnergy a C_en
          (hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s))
        (O n s.val) g Ω hδ (bohrTopDiary (hD n)) (clock n s.val) (decS n s) =
      bohrDiaryFidelity (hardBohrEnergy a C_en
          (hardBohrLatentSpectrum (μwallP n : Measure (Fin (D n) → ℝ)) id a A L φ s.val))
        (O n s.val) g Ω hδ (bohrTopDiary (hD n)) (clock n s.val) (decoder n s.val) := by
    have hgen : ∀ (y₁ y₂ : Fin (D n) → ℝ) (hy : y₁ = y₂)
        (d : KrausFamily (BohrRadiation (hardBohrEnergy a C_en y₂) (clock n s.val)) Qubit (K n s.val)),
        bohrDiaryFidelity (hardBohrEnergy a C_en y₁) (O n s.val) g Ω hδ (bohrTopDiary (hD n))
          (clock n s.val) (hy ▸ d) =
        bohrDiaryFidelity (hardBohrEnergy a C_en y₂) (O n s.val) g Ω hδ (bohrTopDiary (hD n))
          (clock n s.val) d := by
      intro y₁ y₂ hy d; subst hy; rfl
    exact hgen _ _ (hspec_eq n s) (decoder n s.val)
  let g_wall (n : ℕ) (s : Fin (D n) → ℝ) : ℝ :=
    bohrDiaryFidelity
      (hardBohrEnergy a C_en (hardBohrLatentSpectrum (μwallP n : Measure (Fin (D n) → ℝ)) id a A L φ s))
      (O n s) g Ω hδ (bohrTopDiary (hD n)) (clock n s) (decoder n s)
  have hF_wall (n : ℕ) : Integrable (g_wall n) (μwallP n : Measure (Fin (D n) → ℝ)) := hF n
  have hF_intS (n : ℕ) :
      Integrable (fun s : S n => bohrDiaryFidelity
        (hardBohrEnergy a C_en (hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s))
        (O n s.val) g Ω hδ (bohrTopDiary (hD n)) (clock n s.val) (decS n s))
        (μS n : Measure (S n)) := by
    have h1 : Integrable (g_wall n) ((μS n : Measure (S n)).map Subtype.val) := by
      rw [hmap_val n]; exact hF_wall n
    have h2 := (integrable_map_measure h1.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp h1
    exact h2.congr (ae_of_all _ fun s => (hF_eq n s).symm)
  have hret := hard_bohr_latent_clipping_return μS ν_Airy D hD hDlim
    (fun n => Subtype.val) (fun _ => measurable_subtype_coe) (fun _ s => s.property.1)
    a C_en (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam) (-(b + margin)) (b + margin) ha_pos hC_en hκ_pos
    (fun _ s i => ⟨by linarith [(s.property.2 i).1], by linarith [(s.property.2 i).2]⟩)
    A L B₀ B₁ φ φ' hL hMeas hφ h₀ h₁ hs₀ hs₁ hlim_S hν_mass
    (fun n s => O n s.val) g Ω δ hδ (fun n s => clock n s.val) decS hF_intS
  refine ⟨?_, ?_⟩
  · -- Lift ground-multiplicity liminf from S n back to μwallP n via hmap_val
    have hmeas_eq (n : ℕ) :
        (μS n : Measure (S n)) {s | 2 ≤ Fintype.card {i // hardBohrEnergy a C_en
            (hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s) i = 0}} ≤
        (μwallP n : Measure (Fin (D n) → ℝ)) {s | 2 ≤ Fintype.card {i // hardBohrEnergy a C_en
            (hardBohrLatentSpectrum (μwallP n : Measure (Fin (D n) → ℝ)) id a A L φ s) i = 0}} := by
      have hset : {s : S n | 2 ≤ Fintype.card {i // hardBohrEnergy a C_en
          (hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s) i = 0}} =
        Subtype.val ⁻¹' {s : Fin (D n) → ℝ | 2 ≤ Fintype.card {i // hardBohrEnergy a C_en
          (hardBohrLatentSpectrum (μwallP n : Measure (Fin (D n) → ℝ)) id a A L φ s) i = 0}} := by
        ext s; simp only [Set.mem_setOf_eq, Set.mem_preimage, hspec_eq n s]
      rw [hset, ← hmap_val n]
      exact Measure.le_map_apply measurable_subtype_coe.aemeasurable _
    change ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      (μwallP n : Measure (Fin (D n) → ℝ)) {s | 2 ≤ Fintype.card {i // hardBohrEnergy a C_en
        (hardBohrLatentSpectrum (μwallP n : Measure (Fin (D n) → ℝ)) id a A L φ s) i = 0}})
    exact hret.2.1.trans (liminf_le_liminf (Filter.Eventually.of_forall hmeas_eq)
      (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
      (isBoundedUnder_of ⟨1, fun n => prob_le_one (μ := (μwallP n : Measure (Fin (D n) → ℝ)))⟩).isCoboundedUnder_ge)
  · -- Lift integral limsup from S n back to μwallP n via hmap_val
    have hint_eq (n : ℕ) :
        (∫ s : Fin (D n) → ℝ, g_wall n s ∂(μwallP n : Measure (Fin (D n) → ℝ))) =
        (∫ s : S n, bohrDiaryFidelity
          (hardBohrEnergy a C_en (hardBohrLatentSpectrum (μS n : Measure (S n)) Subtype.val a A L φ s))
          (O n s.val) g Ω hδ (bohrTopDiary (hD n)) (clock n s.val) (decS n s) ∂(μS n : Measure (S n))) := by
      have h1 : Integrable (g_wall n) ((μS n : Measure (S n)).map Subtype.val) := by
        rw [hmap_val n]; exact hF_wall n
      rw [← hmap_val n, integral_map measurable_subtype_coe.aemeasurable h1.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun s => (hF_eq n s).symm)
    change atTop.limsup (fun n => ∫ s : Fin (D n) → ℝ, g_wall n s ∂(μwallP n : Measure (Fin (D n) → ℝ))) ≤ _
    simp_rw [hint_eq]
    exact hret.2.2

set_option maxHeartbeats 1500000 in
/-- End-to-end `prop:cooling` (iv) hard-clipping fidelity limsup wired directly from
`PublishedRMTEdgePackage lam c_ext D hD` (pinned to `bohrC4GlobalPotential (canonicalHeatQ lam) c_ext`
in the exact Wigner/BEY/RRV `(1 / π) √ell` normalization):
1. Discharges `ContDiff ℝ 4 (bohrC4GlobalPotential q c_ext)` and wall agreement `hVwall` via
   `bohr_c4_global_potential_properties`;
2. Proves the exact `(1 / π) √ell` reflected-density scaling AND continuous-mapping pushforward by
   `π^(-(2/3))` from the RRV second-edge law `ν_Airy = Law Λ₂` to the `BohrRawQEdge` `k = 1`
   coordinate (`ν_Bohr`), preserving `Iio 0` mass and transferring the `exp(-430) / 9` lower tail to
   `Iio (-π^(-(2/3))) ⊆ Iio 0`;
3. Discharges the `exp(-430) / 9` Brownian drift tube via `BohrAiryTube.bohr_airy_wiener_tube` and
   composes `bohr_raw_second_edge_of_global`, `bohr_airy_second_spectrum_mass`, and
   `hard_bohr_latent_clipping_return` on `bohrRawSpectrumLaw` to prove the `1 - exp(-430) / 12`
   fidelity limsup. -/
theorem bohr_hard_clip_on_wall_neighborhood
    {margin : ℝ} (hmargin : 0 < margin) {lam c_ext C_en : ℝ} (hlam : 0 < lam) (hc_ext : 0 < c_ext) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (pkg : PublishedRMTEdgePackage lam c_ext D hD)
    (A L B₀ B₁ : ℕ → ℝ) (φ φ' : ℕ → ℝ → ℝ) (hL : ∀ m, 0 ≤ L m)
    (hMeas : ∀ m, Measurable (φ m))
    (hφ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + margin)) (b + margin) → HasDerivAt (φ m) (φ' m z) z)
    (h₀ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + margin)) (b + margin) → |φ m z| ≤ B₀ m)
    (h₁ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + margin)) (b + margin) → |φ' m z| ≤ B₁ m)
    (hs₀ : Summable (fun m => |A m| * (m + 1 : ℝ) ^ 2 * L m * B₀ m))
    (hs₁ : Summable (fun m => |A m| * (m + 1 : ℝ) ^ 2 * L m * B₁ m))
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) A L φ s))
        (clock n s)) Qubit (K n s)) :
    letI := pkg.instMeasB
    letI := pkg.instProbB
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let μwallP (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨μwall n, (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    let ν_Airy : ProbabilityMeasure ℝ :=
      ⟨pkg.μ_B.map pkg.Λ₂, Measure.isProbabilityMeasure_map pkg.hΛ₂_meas.aemeasurable⟩
    let ν_Bohr : ProbabilityMeasure ℝ :=
      ν_Airy.map (continuous_const.mul continuous_id : Continuous (fun t : ℝ => Real.pi ^ (-(2 / 3 : ℝ)) * t)).aemeasurable
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam) A L φ
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, Integrable (F n) (μwall n)) →
    ContDiff ℝ 4 (bohrC4GlobalPotential q c_ext) ∧
    (0 < bohrRawQEdgeScale lam ∧ ∃ R : ℝ → ℝ,
      (fun ell => R ell - 1) =O[𝓝 (0 : ℝ)] (fun ell => ell) ∧
      ∀ ell ∈ Set.Icc 0 (2 * bohrRawRadius lam * (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)),
        bohrRawQDensity lam (bohrRawRadius lam - ell / (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)) /
          (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam) =
        (1 / Real.pi) * Real.sqrt ell * R (ell / Real.pi ^ (2 / 3 : ℝ))) ∧
    (Tendsto (fun n => (μwallP n).map
        ((measurable_const.mul (measurable_const.sub
          (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
          AEMeasurable (bohrRawSecondEdge lam 1 (hD n)) (μwallP n : Measure (Fin (D n) → ℝ))))
        atTop (𝓝 ν_Bohr) ∧
      (ν_Bohr : Measure ℝ) (Set.Iio (0 : ℝ)) = (ν_Airy : Measure ℝ) (Set.Iio (0 : ℝ)) ∧
      ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Bohr : Measure ℝ) (Set.Iio (-Real.pi ^ (-(2 / 3 : ℝ)))) ∧
      ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Bohr : Measure ℝ) (Set.Iio (0 : ℝ))) ∧
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 := by
  letI := pkg.instMeasB
  letI := pkg.instProbB
  dsimp only
  intro hF
  let q := canonicalHeatQ lam
  let b := bohrRawWallScale q * bohrRawWallFactor q
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have hc4 := bohr_c4_global_potential_properties hlam hc_ext
  have hVwall : EqOn (bohrC4GlobalPotential q c_ext) (bohrRawPotential q) (Set.Icc (-b) b) := hc4.2.2.1
  have hedge_ref := bohr_raw_q_reflected_edge hlam
  have hconv := bohr_raw_edge_rrv_to_qedge_scaling_conversion hlam
  let μwallP (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
    ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
      (bohr_soft_actual_raw_spacing_normalized (hD n) hq0 hq1).1⟩
  let ν_Airy : ProbabilityMeasure ℝ :=
    ⟨pkg.μ_B.map pkg.Λ₂, Measure.isProbabilityMeasure_map pkg.hΛ₂_meas.aemeasurable⟩
  let f_scale : ℝ → ℝ := fun t => Real.pi ^ (-(2 / 3 : ℝ)) * t
  have hf_cont : Continuous f_scale := continuous_const.mul continuous_id
  let ν_Bohr : ProbabilityMeasure ℝ := ν_Airy.map hf_cont.aemeasurable
  -- Step 1: Transfer RRV second-edge weak convergence from bohrC4GlobalPotential to wall law
  have hlim_wall :
      Tendsto (fun n => (μwallP n).map
        ((measurable_const.mul (measurable_const.sub
          (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
          AEMeasurable (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n))
            (μwallP n : Measure (Fin (D n) → ℝ))))
        atTop (𝓝 ν_Airy) :=
    bohr_raw_second_edge_of_global hlam (Real.pi ^ (2 / 3 : ℝ)) D hD hDlim
      (bohrC4GlobalPotential q c_ext) pkg.γ pkg.hγ pkg.c_rig pkg.hc_rig ν_Airy
      pkg.hZ₀ pkg.hZfin hVwall pkg.hRigidity pkg.hEdgeWeak
  -- Step 1b: Continuous-mapping pushforward by π^(-(2/3)) to bohrRawSecondEdge lam 1
  have hlim_bohr :
      Tendsto (fun n => (μwallP n).map
        ((measurable_const.mul (measurable_const.sub
          (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
          AEMeasurable (bohrRawSecondEdge lam 1 (hD n)) (μwallP n : Measure (Fin (D n) → ℝ))))
        atTop (𝓝 ν_Bohr) := by
    have hpush := probability_measure_tendsto_map_const_mul _ ν_Airy (Real.pi ^ (-(2 / 3 : ℝ))) hlim_wall
    refine hpush.congr fun n => ?_
    apply Subtype.ext
    change (((μwallP n : Measure (Fin (D n) → ℝ)).map
        (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n))).map f_scale) =
      ((μwallP n : Measure (Fin (D n) → ℝ)).map (bohrRawSecondEdge lam 1 (hD n)))
    have hm1 : Measurable (bohrRawSecondEdge lam (Real.pi ^ (2 / 3 : ℝ)) (hD n)) :=
      measurable_const.mul (measurable_const.sub (measurable_pi_apply (bohrTopDiary (hD n) 0)))
    rw [Measure.map_map hf_cont.measurable hm1]
    congr 1
    funext x
    exact (hconv.2.1 (hD n) x).symm
  -- Step 2: Discharge the exp(-430)/9 Brownian drift tube via BohrAiryTube.bohr_airy_wiener_tube
  have hBrownianTube :
      ENNReal.ofReal (Real.exp (-430)) / 9 ≤
        pkg.μ_B {ω | ∀ t ∈ Icc (0 : ℝ) 2, |pkg.B_proc t ω + 20 * t| ≤ 3 / 2} :=
    bohr_airy_wiener_tube pkg.hB_cont pkg.hB_meas pkg.hB_terminal
      pkg.hGrid_nested pkg.hGrid_dense pkg.hTubeMeas pkg.hGrid_tilted
  have hν_mass : ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Airy : Measure ℝ) (Iio (-1)) :=
    bohr_airy_second_spectrum_mass pkg.B_proc pkg.ψ_ground pkg.Λ₂ pkg.hΛ₂_meas.aemeasurable
      pkg.hB_cont pkg.hRRV_Rayleigh hBrownianTube
  have hBohr_Iio0 : (ν_Bohr : Measure ℝ) (Set.Iio (0 : ℝ)) = (ν_Airy : Measure ℝ) (Set.Iio (0 : ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf_cont.measurable measurableSet_Iio]
    exact congrArg (ν_Airy : Measure ℝ) hconv.2.2.1
  have hBohr_shift : ENNReal.ofReal (Real.exp (-430) / 9) ≤
      (ν_Bohr : Measure ℝ) (Set.Iio (-Real.pi ^ (-(2 / 3 : ℝ)))) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf_cont.measurable measurableSet_Iio, hconv.2.2.2]
    exact hν_mass
  have hBohr_zero : ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Bohr : Measure ℝ) (Set.Iio (0 : ℝ)) := by
    rw [hBohr_Iio0]
    exact hν_mass.trans (measure_mono (Set.Iio_subset_Iio (by norm_num : (-1 : ℝ) ≤ 0)))
  refine ⟨hc4.1, ⟨hedge_ref.1, hconv.1⟩, ⟨hlim_bohr, hBohr_Iio0, hBohr_shift, hBohr_zero⟩, ?_⟩
  exact bohr_hard_clip_from_wall_limit hmargin hlam hC_en D hD hDlim ν_Airy
    A L B₀ B₁ φ φ' hL hMeas hφ h₀ h₁ hs₀ hs₁ O g Ω δ hδ clock decoder hF hlim_wall hν_mass

/-- Non-vacuity and negative control for the `1 - exp(-430) / 12` clipping bound:
1. Positive control: the Dirac law `δ_{-2}` satisfies `ENNReal.ofReal (Real.exp (-430) / 9) ≤ δ_{-2} (Iio (-1))`
   and yields `atTop.limsup F ≤ 1 - Real.exp (-430) / 12` via `hard_bohr_fidelity_limsup`;
2. Negative control: when the edge law puts zero mass on `Iio (-1)` (e.g. `δ_0`), `p_n = 0` allows
   constant fidelity `F_n = 1 > 1 - Real.exp (-430) / 12`, proving genuine hypothesis dependence. -/
theorem bohr_hard_clip_edge_nonvacuous_and_control :
    (ENNReal.ofReal (Real.exp (-430) / 9) ≤ (Measure.dirac (-2 : ℝ)) (Set.Iio (-1 : ℝ)) ∧
      atTop.limsup (fun _ : ℕ => (1 - (3 / 4 : ℝ) * (1 : ℝ))) ≤ 1 - Real.exp (-430) / 12) ∧
    ((Measure.dirac (0 : ℝ)) (Set.Iio (-1 : ℝ)) = 0 ∧
      1 - Real.exp (-430) / 12 < (1 : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_mem (by norm_num : (-2 : ℝ) ∈ Set.Iio (-1 : ℝ))]
    have hlt : Real.exp (-430) / 9 ≤ 1 := by
      have h1 : Real.exp (-430) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    exact (ENNReal.ofReal_le_ofReal hlt).trans (by simp)
  · refine hard_bohr_fidelity_limsup (fun _ => 1 - (3 / 4 : ℝ) * 1) (fun _ => 1)
      (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by simp) ?_
    rw [liminf_const]
    have hlt : Real.exp (-430) / 9 ≤ 1 := by
      have h1 : Real.exp (-430) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    exact (ENNReal.ofReal_le_ofReal hlt).trans (by simp)
  · rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ Set.Iio (-1 : ℝ))]
  · have hp : 0 < Real.exp (-430) / 12 := div_pos (Real.exp_pos _) (by norm_num)
    linarith

/-- Physical energy map from spectral coordinate `z ∈ [-a_λ, a_λ]` (`a_λ = bohrRawRadius lam`):
`E(z) = (1 - z / a_λ) / (2 Φ λ²)`, matching `bohrFixedQMehlerKernel`. -/
def bohrSpectralEnergy (Φ lam z : ℝ) : ℝ :=
  (1 - z / bohrRawRadius lam) / (2 * Φ * lam ^ 2)

/-- Exact physical coordinate-and-kernel bridge linking fixed-`q` (`bohrSpectralEnergy`,
`bohrFixedQMehlerKernel`) directly to the `λ → 0⁺` Mehler-to-Gamma scaled edge coordinate
`z(u) = a_λ cos(λ u)` (`canonicalQEdgeEnergy`, `bohrMehlerScaledKernel`):
1. `bohrSpectralEnergy Φ lam (bohrRawRadius lam * cos(λ u)) = canonicalQEdgeEnergy lam Φ u`;
2. `bohrFixedQMehlerKernel g Φ Ω lam (a_λ cos(λ u)) (a_λ cos(λ v)) * canonicalQEdgeProbabilityDensity lam v`
   `= g² * bohrMehlerScaledKernel lam u v * emissionBath Ω (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v)`
   (the literal integrand of `L_lam lam` in `bohr_mehler_to_gamma_semigroup_convergence_and_frequency_return`). -/
theorem bohr_fixed_q_to_scaled_edge_kernel_bridge
    (g Φ Ω lam u v : ℝ) (hlam : 0 < lam) :
    bohrSpectralEnergy Φ lam (bohrRawRadius lam * Real.cos (lam * u)) =
      canonicalQEdgeEnergy lam Φ u ∧
    bohrFixedQMehlerKernel g Φ Ω lam
        (bohrRawRadius lam * Real.cos (lam * u)) (bohrRawRadius lam * Real.cos (lam * v)) *
        canonicalQEdgeProbabilityDensity lam v =
      g ^ 2 * bohrMehlerScaledKernel lam u v *
        emissionBath Ω (canonicalQEdgeEnergy lam Φ u - canonicalQEdgeEnergy lam Φ v) := by
  have hq1 : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam)
  have ha_pos : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq1))
  have hE (w : ℝ) : bohrSpectralEnergy Φ lam (bohrRawRadius lam * Real.cos (lam * w)) =
      canonicalQEdgeEnergy lam Φ w := by
    unfold bohrSpectralEnergy canonicalQEdgeEnergy
    rw [mul_div_cancel_left₀ _ ha_pos.ne']
  refine ⟨hE u, ?_⟩
  unfold bohrFixedQMehlerKernel bohrMehlerScaledKernel
  dsimp only
  have hEu : (1 - bohrRawRadius lam * Real.cos (lam * u) / bohrRawRadius lam) / (2 * Φ * lam ^ 2) =
      canonicalQEdgeEnergy lam Φ u := hE u
  have hEv : (1 - bohrRawRadius lam * Real.cos (lam * v) / bohrRawRadius lam) / (2 * Φ * lam ^ 2) =
      canonicalQEdgeEnergy lam Φ v := hE v
  rw [hEu, hEv]
  ring

/-- Angle-to-spectral-coordinate map `v ↦ a_λ cos(λ v) ∈ [-a_λ, a_λ]`. -/
def bohrRawQAngleMap (lam v : ℝ) : Icc (-bohrRawRadius lam) (bohrRawRadius lam) :=
  ⟨bohrRawRadius lam * Real.cos (lam * v), by
    have ha_nn : 0 ≤ bohrRawRadius lam := by
      unfold bohrRawRadius; positivity
    have hc := abs_le.mp (Real.abs_cos_le_one (lam * v))
    exact ⟨by nlinarith, by nlinarith⟩⟩

private theorem bohr_raw_q_angle_map_continuous (lam : ℝ) :
    Continuous (bohrRawQAngleMap lam) :=
  Continuous.subtype_mk
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) _

/-- Canonical `q`-Hermite probability measure on `[-bohrRawRadius lam, bohrRawRadius lam]`,
defined as the pushforward of `canonicalQEdgeProbabilityDensity lam` on `(0, π / lam)` under
`v ↦ a_λ cos(λ v)` (whose density in the spectral coordinate `x` is `bohrRawQDensity lam x` via
`bohr_raw_q_density_angle_pullback`). -/
def bohrRawQProbabilityMeasure (lam : ℝ) :
    Measure (Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :=
  ((volume.restrict (Ioo 0 (Real.pi / lam))).withDensity
    (fun v => ENNReal.ofReal (canonicalQEdgeProbabilityDensity lam v))).map
    (bohrRawQAngleMap lam)

private theorem canonical_q_edge_density_continuous {lam : ℝ} (hlam : 0 < lam) :
    Continuous (canonicalQEdgeProbabilityDensity lam) := by
  have hcw : Continuous (canonicalQCircleWeight (T := 2 * Real.pi) lam) :=
    canonical_q_circle_weight_continuous lam hlam
  have hA : Continuous (fun u : ℝ => (↑(lam * u) : AddCircle (2 * Real.pi))) :=
    (AddCircle.continuous_mk' _).comp (continuous_const.mul continuous_id)
  have hEq : canonicalQEdgeProbabilityDensity lam =
      fun u => (lam / Real.pi) * (canonicalQCircleWeight lam (↑(lam * u) : AddCircle (2 * Real.pi))).re := by
    funext u
    rw [canonical_q_circle_weight_at_scaled_angle lam u hlam, Complex.ofReal_re]
    field_simp [hlam.ne', Real.pi_ne_zero]
  rw [hEq]
  exact continuous_const.mul (Complex.continuous_re.comp (hcw.comp hA))

private theorem canonical_q_edge_density_nonneg {lam : ℝ} (hlam : 0 < lam) (u : ℝ) :
    0 ≤ canonicalQEdgeProbabilityDensity lam u := by
  rw [canonical_q_edge_density_calibration lam u hlam]
  have hp : 0 < canonicalHeatPochhammer lam := (canonical_heat_pochhammer_range lam hlam).1
  have hq : 0 < 1 - canonicalHeatQ lam := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hb : 0 < canonicalHeatEdgeFactor lam := by unfold canonicalHeatEdgeFactor; positivity
  unfold canonicalQEdgeDensity canonicalQGammaModSq
  positivity

private theorem canonical_q_edge_density_pos_on_Ioo {lam : ℝ} (hlam : 0 < lam)
    {u : ℝ} (hu : u ∈ Ioo 0 (Real.pi / lam)) :
    0 < canonicalQEdgeProbabilityDensity lam u := by
  have hlu : 0 < lam * u := mul_pos hlam hu.1
  have hlu_lt : lam * u < Real.pi := (lt_div_iff₀' hlam).mp hu.2
  have hsin : 0 < Real.sin (lam * u) := Real.sin_pos_of_pos_of_lt_pi hlu hlu_lt
  have hcos : |Real.cos (lam * u)| < 1 := by
    rw [abs_lt]
    have hsq : Real.cos (lam * u) ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq (lam * u), hsin]
    constructor <;> nlinarith
  have ha_pos : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))))
  have hpull := bohr_raw_q_density_angle_pullback lam u hlam hlu.le hlu_lt.le
  rw [← hpull]
  have hx_lt : |bohrRawRadius lam * Real.cos (lam * u)| < bohrRawRadius lam := by
    rw [abs_mul, abs_of_pos ha_pos]
    exact (mul_lt_mul_of_pos_left hcos ha_pos).trans_eq (mul_one _)
  have hrho_pos : 0 < bohrRawQDensity lam (bohrRawRadius lam * Real.cos (lam * u)) :=
    (bohr_raw_q_density_support hlam).1.mpr hx_lt
  positivity

/-- The canonical `q`-Hermite edge density integrates to EXACTLY `1` on `(0, π / lam)`. -/
theorem canonical_q_edge_density_integral_eq_one {lam : ℝ} (hlam : 0 < lam) :
    (∫ u in Ioo 0 (Real.pi / lam), canonicalQEdgeProbabilityDensity lam u) = 1 := by
  haveI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩
  have hcw_cont : Continuous (canonicalQCircleWeight (T := 2 * Real.pi) lam) :=
    canonical_q_circle_weight_continuous lam hlam
  let f : AddCircle (2 * Real.pi) → ℝ := fun θ => (canonicalQCircleWeight lam θ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp hcw_cont
  have hf_even : ∀ θ : AddCircle (2 * Real.pi), f (-θ) = f θ := by
    intro θ
    obtain ⟨x, rfl⟩ := Quotient.exists_rep θ
    have hx : (↑x : AddCircle (2 * Real.pi)) = ↑(lam * (x / lam)) := by
      congr 1; field_simp [hlam.ne']
    have hneg : -(↑x : AddCircle (2 * Real.pi)) = ↑(lam * (-(x / lam))) := by
      rw [← AddCircle.coe_neg]; congr 1; field_simp [hlam.ne']
    change (canonicalQCircleWeight lam (-(↑x : AddCircle (2 * Real.pi)))).re =
      (canonicalQCircleWeight lam (↑x : AddCircle (2 * Real.pi))).re
    rw [hneg, hx, canonical_q_circle_weight_at_scaled_angle lam (-(x / lam)) hlam,
      canonical_q_circle_weight_at_scaled_angle lam (x / lam) hlam,
      Complex.ofReal_re, Complex.ofReal_re]
    congr 1
    unfold canonicalQEdgeProbabilityDensity
    congr 1
    apply tprod_congr
    intro n
    simp [canonicalQFactorModSq, mul_neg, Real.cos_neg, Real.sin_neg]
  have hnorm : (∫ θ : AddCircle (2 * Real.pi), f θ ∂haarAddCircle) = 1 := by
    have h1 := congrArg Complex.re (canonical_q_circle_normalized (T := 2 * Real.pi) lam hlam)
    rw [Complex.one_re] at h1
    rw [← h1]
    have hint : Integrable (canonicalQCircleWeight (T := 2 * Real.pi) lam) haarAddCircle :=
      hcw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact Complex.reCLM.integral_comp_comm hint
  let g (x : ℝ) : ℝ := f (↑x : AddCircle (2 * Real.pi))
  have hg : Continuous g := hf_cont.comp (AddCircle.continuous_mk' _)
  have hneg : (∫ x in -Real.pi..0, g x) = ∫ x in (0 : ℝ)..Real.pi, g x := by
    have h := (intervalIntegral.integral_comp_neg g (a := 0) (b := Real.pi)).symm
    simpa only [g, neg_zero, AddCircle.coe_neg, hf_even] using h
  have hfold : (∫ θ : AddCircle (2 * Real.pi), f θ ∂haarAddCircle) =
      (lam / Real.pi) * (∫ u in Ioo 0 (Real.pi / lam), f (↑(lam * u) : AddCircle (2 * Real.pi))) := by
    rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-Real.pi) f]
    change ((2 * Real.pi)⁻¹ : ℝ) • (∫ x in -Real.pi..-Real.pi + 2 * Real.pi, g x) = _
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-Real.pi) 0) (hg.intervalIntegrable 0 Real.pi), hneg]
    have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := Real.pi / lam) g lam
    rw [mul_zero, mul_div_cancel₀ _ hlam.ne'] at hsub
    rw [← hsub, intervalIntegral.integral_of_le (by positivity), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simp only [smul_eq_mul, g]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hfold] at hnorm
  have hval : ∀ u : ℝ, f (↑(lam * u) : AddCircle (2 * Real.pi)) =
      (Real.pi / lam) * canonicalQEdgeProbabilityDensity lam u := fun u => by
    dsimp [f]
    rw [canonical_q_circle_weight_at_scaled_angle lam u hlam, Complex.ofReal_re]
  simp_rw [hval, integral_const_mul] at hnorm
  have hcancel : (lam / Real.pi) * (Real.pi / lam) = 1 := by field_simp [hlam.ne', Real.pi_ne_zero]
  rw [← mul_assoc, hcancel, one_mul] at hnorm
  exact hnorm

/-- `bohrRawQProbabilityMeasure lam` is a genuine probability measure on `[-a_λ, a_λ]` for every
`lam > 0`. -/
theorem bohr_raw_q_probability_measure_isProb {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (bohrRawQProbabilityMeasure lam) := by
  have hcont := canonical_q_edge_density_continuous hlam
  have hnn : ∀ u, 0 ≤ canonicalQEdgeProbabilityDensity lam u := canonical_q_edge_density_nonneg hlam
  have hint : IntegrableOn (canonicalQEdgeProbabilityDensity lam) (Ioo 0 (Real.pi / lam)) volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmass : (volume.restrict (Ioo 0 (Real.pi / lam))).withDensity
      (fun v => ENNReal.ofReal (canonicalQEdgeProbabilityDensity lam v)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      canonical_q_edge_density_integral_eq_one hlam, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure ((volume.restrict (Ioo 0 (Real.pi / lam))).withDensity
      (fun v => ENNReal.ofReal (canonicalQEdgeProbabilityDensity lam v))) := ⟨hmass⟩
  exact Measure.isProbabilityMeasure_map (bohr_raw_q_angle_map_continuous lam).measurable.aemeasurable

/-- Exact angle-integral representation of `bohrRawQProbabilityMeasure lam` on every continuous
observable `φ ∈ C([-a_λ, a_λ], ℝ)`. -/
theorem bohr_raw_q_probability_measure_integral {lam : ℝ} (hlam : 0 < lam)
    (φ : C(Icc (-bohrRawRadius lam) (bohrRawRadius lam), ℝ)) :
    (∫ y, φ y ∂bohrRawQProbabilityMeasure lam) =
      ∫ v in (0 : ℝ)..(Real.pi / lam),
        φ (bohrRawQAngleMap lam v) * canonicalQEdgeProbabilityDensity lam v := by
  unfold bohrRawQProbabilityMeasure
  rw [integral_map (bohr_raw_q_angle_map_continuous lam).measurable.aemeasurable
    φ.continuous.aestronglyMeasurable]
  have hρ_meas : Measurable (fun v => ENNReal.ofReal (canonicalQEdgeProbabilityDensity lam v)) :=
    ENNReal.measurable_ofReal.comp (canonical_q_edge_density_continuous hlam).measurable
  have hρ_lt : ∀ᵐ v ∂(volume.restrict (Ioo 0 (Real.pi / lam))),
      ENNReal.ofReal (canonicalQEdgeProbabilityDensity lam v) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
  have hEq : (fun v => (ENNReal.ofReal (canonicalQEdgeProbabilityDensity lam v)).toReal •
      φ (bohrRawQAngleMap lam v)) =
      fun v => φ (bohrRawQAngleMap lam v) * canonicalQEdgeProbabilityDensity lam v := by
    funext v
    rw [ENNReal.toReal_ofReal (canonical_q_edge_density_nonneg hlam v), smul_eq_mul, mul_comm]
  rw [hEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / lam)]

private theorem clm_eval_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    Continuous (fun T : E →L[ℝ] E => T v) := by
  refine Metric.continuous_iff.mpr fun T ε hε => ⟨ε / (‖v‖ + 1), by positivity, fun S hS => ?_⟩
  rw [dist_eq_norm] at hS ⊢
  calc ‖S v - T v‖ = ‖(S - T) v‖ := by rfl
    _ ≤ ‖S - T‖ * ‖v‖ := (S - T).le_opNorm v
    _ ≤ ‖S - T‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hS (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Abstract Banach-space semigroup intertwining: if a bounded linear map `R : E₁ →L[ℝ] E₂`
intertwines bounded operators `A : E₁ →L[ℝ] E₁` and `B : E₂ →L[ℝ] E₂` (`R ∘ A = B ∘ R`), then
`R (exp (t • A) x) = exp (t • B) (R x)` for all `t : ℝ` and `x : E₁`. -/
private theorem clm_exp_intertwine
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (R : E₁ →L[ℝ] E₂) (A : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₂)
    (hAB : ∀ x : E₁, R (A x) = B (R x)) (t : ℝ) (x : E₁) :
    R (NormedSpace.exp (t • A) x) = NormedSpace.exp (t • B) (R x) := by
  have hpow : ∀ (n : ℕ) (y : E₁), R (((t • A) ^ n) y) = ((t • B) ^ n) (R y) := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
        ih ((t • A) y)]
      congr 1
      change R (t • A y) = t • B (R y)
      rw [map_smul, hAB]
  have hsum_A : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((t • A) ^ n)) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) (t • A)
  have hsum_B : Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((t • B) ^ n)) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable (𝕂 := ℝ) (t • B)
  have hA_has : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((t • A) ^ n)) (NormedSpace.exp (t • A)) := by
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := E₁ →L[ℝ] E₁)) (t • A)]
    exact hsum_A.hasSum
  have hB_has : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((t • B) ^ n)) (NormedSpace.exp (t • B)) := by
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := E₂ →L[ℝ] E₂)) (t • B)]
    exact hsum_B.hasSum
  let ev₁ : (E₁ →L[ℝ] E₁) →+ E₁ := ⟨⟨fun T => T x, rfl⟩, fun _ _ => rfl⟩
  let ev₂ : (E₂ →L[ℝ] E₂) →+ E₂ := ⟨⟨fun T => T (R x), rfl⟩, fun _ _ => rfl⟩
  have h1 : HasSum (fun n : ℕ => R (((n.factorial : ℝ)⁻¹ • ((t • A) ^ n)) x))
      (R (NormedSpace.exp (t • A) x)) :=
    (hA_has.map ev₁ (clm_eval_continuous x)).map R.toAddMonoidHom R.continuous
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • ((t • B) ^ n)) (R x))
      (NormedSpace.exp (t • B) (R x)) :=
    hB_has.map ev₂ (clm_eval_continuous (R x))
  have hterm : (fun n : ℕ => R (((n.factorial : ℝ)⁻¹ • ((t • A) ^ n)) x)) =
      fun n : ℕ => ((n.factorial : ℝ)⁻¹ • ((t • B) ^ n)) (R x) := by
    funext n
    change R ((n.factorial : ℝ)⁻¹ • ((t • A) ^ n) x) = (n.factorial : ℝ)⁻¹ • ((t • B) ^ n) (R x)
    rw [map_smul, hpow n x]
  rw [hterm] at h1
  exact h1.unique h2

/-- Exact **Stage-2-to-Stage-3 Generator and Semigroup Intertwining** (`prop:cooling` (i)):
for any `lam > 0`, `U ≥ 0` with `lam * U ≤ π`, `Φ > 0`, `Ω > 0`, if `L_q` is the fixed-`q`
Mehler generator on `C([-a_λ, a_λ], ℝ)` with the canonical `q`-Hermite probability measure
`bohrRawQProbabilityMeasure lam`, and `L_lam` is the Stage-3 scaled-edge generator on `C([0, U], ℝ)`,
then:
1. For EVERY `F ∈ C([-a_λ, a_λ], ℝ)` and `f ∈ C([0, U], ℝ)` with
   `∀ u : Icc 0 U, F (bohrRawQAngleMap lam u.1) = f u`,
   - **Generator intertwining:** `(L_q F) (bohrRawQAngleMap lam u.1) = (L_lam f) u` for all `u : Icc 0 U`;
   - **Semigroup intertwining:** `(NormedSpace.exp (t • L_q) F) (bohrRawQAngleMap lam u.1) =
     (NormedSpace.exp (t • L_lam) f) u` for ALL `t : ℝ` and ALL `u : Icc 0 U`;
2. **Canonical continuous extension:** for EVERY `f ∈ C([0, U], ℝ)`, there exists
   `F ∈ C([-a_λ, a_λ], ℝ)` satisfying `∀ u : Icc 0 U, F (bohrRawQAngleMap lam u.1) = f u`. -/
theorem bohr_stage2_to_stage3_generator_and_semigroup_intertwining
    {g Φ Ω lam U : ℝ} (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hlam : 0 < lam) (hU : 0 ≤ U)
    (hlamU : lam * U ≤ Real.pi)
    (L_q : C(Icc (-bohrRawRadius lam) (bohrRawRadius lam), ℝ) →L[ℝ]
      C(Icc (-bohrRawRadius lam) (bohrRawRadius lam), ℝ))
    (hLq_def : ∀ (F : C(Icc (-bohrRawRadius lam) (bohrRawRadius lam), ℝ))
        (x : Icc (-bohrRawRadius lam) (bohrRawRadius lam)),
      (L_q F) x = ∫ y, bohrFixedQMehlerKernel g Φ Ω lam x.1 y.1 * (F y - F x)
        ∂bohrRawQProbabilityMeasure lam)
    (L_lam : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))
    (hLlam_def : ∀ (f : C(Icc 0 U, ℝ)) (u : Icc 0 U),
      (L_lam f) u = ∫ v in (0 : ℝ)..(u : ℝ),
        (g ^ 2 * bohrMehlerScaledKernel lam (u : ℝ) v *
          emissionBath Ω (canonicalQEdgeEnergy lam Φ (u : ℝ) - canonicalQEdgeEnergy lam Φ v)) *
        (f ⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩ - f u)) :
    let I_a := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    (∀ (F : C(I_a, ℝ)) (f : C(Icc 0 U, ℝ)),
      (∀ u : Icc 0 U, F (bohrRawQAngleMap lam u.1) = f u) →
      (∀ u : Icc 0 U, (L_q F) (bohrRawQAngleMap lam u.1) = (L_lam f) u) ∧
      (∀ (t : ℝ) (u : Icc 0 U),
        (NormedSpace.exp (t • L_q) F) (bohrRawQAngleMap lam u.1) =
          (NormedSpace.exp (t • L_lam) f) u)) ∧
    (∀ f : C(Icc 0 U, ℝ), ∃ F : C(I_a, ℝ), ∀ u : Icc 0 U, F (bohrRawQAngleMap lam u.1) = f u) := by
  dsimp only
  let I_a := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  have ha_pos : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))))
  have hU_le : U ≤ Real.pi / lam := (le_div_iff₀' hlam).mpr hlamU
  have hkern_cont : Continuous (fun p : I_a × I_a => bohrFixedQMehlerKernel g Φ Ω lam p.1.1 p.2.1) := by
    have h0_unit : |(0 : ℝ) / bohrRawRadius lam| ≤ 1 := by simp
    have hK0_pos : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos hlam h0_unit h0_unit
    have hrat := bohr_mehler_ratio_continuousOn hlam h0_unit h0_unit
    have hM_cont : Continuous (fun p : I_a × I_a => bohrMehlerKernel lam p.1.1 p.2.1) := by
      have hc : Continuous (fun p : I_a × I_a =>
          bohrMehlerKernel lam 0 0 * (bohrMehlerRatio lam p.1.1 p.2.1 0 0) ^ 2) :=
        continuous_const.mul ((hrat.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
          (fun p => ⟨p.1.2, p.2.2⟩)).pow 2)
      refine hc.congr fun p => ?_
      unfold bohrMehlerRatio
      have hunit (x : I_a) : |x.1 / bohrRawRadius lam| ≤ 1 := by
        rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]; exact abs_le.mpr x.2
      have hpxy := bohr_mehler_kernel_pos hlam (hunit p.1) (hunit p.2)
      rw [Real.sq_sqrt (div_nonneg hpxy.le hK0_pos.le), mul_div_cancel₀ _ hK0_pos.ne']
    have hbath_c : Continuous (fun w : ℝ => max w 0 / (Ω + max w 0)) :=
      (continuous_id.max continuous_const).div
        (continuous_const.add (continuous_id.max continuous_const))
        (fun w => (add_pos_of_pos_of_nonneg hΩ (le_max_right w 0)).ne')
    have hE_c : Continuous (fun x : I_a => (1 - x.1 / bohrRawRadius lam) / (2 * Φ * lam ^ 2)) :=
      (continuous_const.sub (continuous_subtype_val.div_const _)).div_const _
    unfold bohrFixedQMehlerKernel emissionBath
    exact ((continuous_const.mul hM_cont).mul
      (hbath_c.comp ((hE_c.comp continuous_fst).sub (hE_c.comp continuous_snd))))
  have hgen : ∀ (F : C(I_a, ℝ)) (f : C(Icc 0 U, ℝ)),
      (∀ u : Icc 0 U, F (bohrRawQAngleMap lam u.1) = f u) →
      ∀ u : Icc 0 U, (L_q F) (bohrRawQAngleMap lam u.1) = (L_lam f) u := by
    intro F f hFf u
    rw [hLq_def F (bohrRawQAngleMap lam u.1), hLlam_def f u]
    let φ : C(I_a, ℝ) :=
      ⟨fun y => bohrFixedQMehlerKernel g Φ Ω lam (bohrRawQAngleMap lam u.1).1 y.1 *
          (F y - F (bohrRawQAngleMap lam u.1)),
        (hkern_cont.comp (continuous_const.prodMk continuous_id)).mul
          (F.continuous.sub continuous_const)⟩
    change (∫ y, φ y ∂bohrRawQProbabilityMeasure lam) = _
    rw [bohr_raw_q_probability_measure_integral hlam φ]
    have hcont_int : Continuous (fun v : ℝ =>
        φ (bohrRawQAngleMap lam v) * canonicalQEdgeProbabilityDensity lam v) :=
      (φ.continuous.comp (bohr_raw_q_angle_map_continuous lam)).mul
        (canonical_q_edge_density_continuous hlam)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_int.intervalIntegrable 0 u.1)
      (hcont_int.intervalIntegrable u.1 (Real.pi / lam))]
    have htail_zero : (∫ v in u.1..(Real.pi / lam),
        φ (bohrRawQAngleMap lam v) * canonicalQEdgeProbabilityDensity lam v) = 0 := by
      have hu_le_pi : u.1 ≤ Real.pi / lam := u.2.2.trans hU_le
      rw [intervalIntegral.integral_of_le hu_le_pi]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      have hlu_mem : lam * u.1 ∈ Icc 0 Real.pi :=
        ⟨mul_nonneg hlam.le u.2.1, (mul_le_mul_of_nonneg_left u.2.2 hlam.le).trans hlamU⟩
      have hlv_mem : lam * v ∈ Icc 0 Real.pi :=
        ⟨mul_nonneg hlam.le (u.2.1.trans hv.1.le), (le_div_iff₀' hlam).mp hv.2⟩
      have hcos_le : Real.cos (lam * v) ≤ Real.cos (lam * u.1) :=
        Real.strictAntiOn_cos.antitoneOn hlu_mem hlv_mem (mul_le_mul_of_nonneg_left hv.1.le hlam.le)
      have hdiff_nonpos : (1 - (bohrRawQAngleMap lam u.1).1 / bohrRawRadius lam) / (2 * Φ * lam ^ 2) -
          (1 - (bohrRawQAngleMap lam v).1 / bohrRawRadius lam) / (2 * Φ * lam ^ 2) ≤ 0 := by
        dsimp [bohrRawQAngleMap]
        rw [mul_div_cancel_left₀ _ ha_pos.ne', mul_div_cancel_left₀ _ ha_pos.ne', ← sub_div]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hK0 : bohrFixedQMehlerKernel g Φ Ω lam (bohrRawQAngleMap lam u.1).1 (bohrRawQAngleMap lam v).1 = 0 := by
        unfold bohrFixedQMehlerKernel emissionBath
        dsimp only
        rw [max_eq_right hdiff_nonpos, zero_div, mul_zero]
      dsimp [φ]
      rw [hK0, zero_mul, zero_mul]
    rw [htail_zero, add_zero]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le u.2.1] at hv
    have hvU : v ∈ Icc 0 U := ⟨hv.1, hv.2.trans u.2.2⟩
    have hclamp : (⟨max 0 (min U v), ⟨le_max_left _ _, max_le hU (min_le_left _ _)⟩⟩ : Icc 0 U) = ⟨v, hvU⟩ := by
      apply Subtype.ext
      dsimp only
      rw [min_eq_right hvU.2, max_eq_right hvU.1]
    rw [hclamp, ← hFf ⟨v, hvU⟩, ← hFf u]
    have hbridge : bohrFixedQMehlerKernel g Φ Ω lam
          (bohrRawQAngleMap lam u.1).1 (bohrRawQAngleMap lam v).1 *
          canonicalQEdgeProbabilityDensity lam v =
        g ^ 2 * bohrMehlerScaledKernel lam u.1 v *
          emissionBath Ω (canonicalQEdgeEnergy lam Φ u.1 - canonicalQEdgeEnergy lam Φ v) := by
      unfold bohrFixedQMehlerKernel bohrMehlerScaledKernel canonicalQEdgeEnergy bohrRawQAngleMap
      dsimp only
      rw [mul_div_cancel_left₀ _ ha_pos.ne', mul_div_cancel_left₀ _ ha_pos.ne']
      ring
    dsimp only [φ]
    calc bohrFixedQMehlerKernel g Φ Ω lam (bohrRawQAngleMap lam u.1).1 (bohrRawQAngleMap lam v).1 *
            (F (bohrRawQAngleMap lam v) - F (bohrRawQAngleMap lam u.1)) *
            canonicalQEdgeProbabilityDensity lam v
        = (bohrFixedQMehlerKernel g Φ Ω lam (bohrRawQAngleMap lam u.1).1 (bohrRawQAngleMap lam v).1 *
            canonicalQEdgeProbabilityDensity lam v) *
            (F (bohrRawQAngleMap lam v) - F (bohrRawQAngleMap lam u.1)) := by ring
      _ = _ := by rw [hbridge]
  let R_lin : C(I_a, ℝ) →ₗ[ℝ] C(Icc 0 U, ℝ) :=
    { toFun := fun F => ⟨fun u => F (bohrRawQAngleMap lam u.1),
        F.continuous.comp ((bohr_raw_q_angle_map_continuous lam).comp continuous_subtype_val)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let R_u : C(I_a, ℝ) →L[ℝ] C(Icc 0 U, ℝ) :=
    R_lin.mkContinuous 1 fun F => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg F)]
      intro u
      exact ContinuousMap.norm_coe_le_norm F (bohrRawQAngleMap lam u.1)
  have hRu_intertwine : ∀ F : C(I_a, ℝ), R_u (L_q F) = L_lam (R_u F) := fun F => by
    ext u
    exact hgen F (R_u F) (fun _ => rfl) u
  constructor
  · intro F f hFf
    have hRuF : R_u F = f := by ext u; exact hFf u
    refine ⟨hgen F f hFf, fun t u => ?_⟩
    have hexp_eq : R_u (NormedSpace.exp (t • L_q) F) = NormedSpace.exp (t • L_lam) f := by
      rw [← hRuF]
      exact clm_exp_intertwine R_u L_q L_lam hRu_intertwine t F
    exact congrArg (fun g : C(Icc 0 U, ℝ) => g u) hexp_eq
  · intro f
    let extMap : I_a → Icc 0 U := fun x =>
      ⟨min U (Real.arccos (x.1 / bohrRawRadius lam) / lam),
        ⟨le_min hU (div_nonneg (Real.arccos_nonneg _) hlam.le), min_le_left _ _⟩⟩
    have hext_cont : Continuous extMap := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.min
        ((Real.continuous_arccos.comp (continuous_subtype_val.div_const _)).div_const _)
    refine ⟨⟨fun x => f (extMap x), f.continuous.comp hext_cont⟩, fun u => ?_⟩
    change f (extMap (bohrRawQAngleMap lam u.1)) = f u
    refine congrArg f (Subtype.ext ?_)
    dsimp [extMap, bohrRawQAngleMap]
    rw [mul_div_cancel_left₀ _ ha_pos.ne',
      Real.arccos_cos (mul_nonneg hlam.le u.2.1) ((mul_le_mul_of_nonneg_left u.2.2 hlam.le).trans hlamU),
      mul_div_cancel_left₀ _ hlam.ne', min_eq_right u.2.2]

/-- **Law-Backed Common-Draw Ordered-Limit RMT Package (`prop:cooling` (i)):**
ONE ensemble `(W D, μ D)` with ONE draw `(z, O)`, ONE measurable high-probability good-draw
event `E_good D` (`μ D (E_good D)ᶜ ≤ p_bad D → 0`, hence `μ D (E_good D) → 1`), and empirical
spectral limit pinned LITERALLY to the canonical `q`-Hermite probability measure
`bohrRawQProbabilityMeasure lam` drives ALL THREE ordered limits:
1. **Stage 1 (fixed `D`, `δ_tick m → 0⁺`):** vanishing discrete tick schedule `(δ_tick, N_tick)`
   with `0 < δ_tick m`, `δ_tick → 0`, `N_tick m * δ_tick m ≤ T` feeding
   `bohr_discrete_tick_to_continuous_semigroup_tendsto_zero` directly on `bohrGeneratorMatrix (E_phys D w) (O D w) g Ω`;
2. **Stage 2 (`D → ∞` at fixed `q = e^{-λ}`):**
   - `μ D`-averaged growing-source clipping quantum-vs-classical record convergence to `0` (with
     vanishing `δ D → 0` and `k_bad ≤ C_q D^{1/12}` on `E_good D`);
   - Uniform-on-`E_good D` AND in-`μ D`-probability finite-source-to-Mehler semigroup convergence
     from THAT SAME `bohrGeneratorMatrix (E_phys D w) (O D w) g Ω` to `exp(t • L_q)` (with `L_q`
     literally integrating against `bohrRawQProbabilityMeasure lam`);
3. **Stage 3 (`λ → 0⁺`):** exact Stage-2-to-Stage-3 generator and semigroup intertwining
   `(exp(t • L_q) F) (z(u)) = (exp(t • L_lam lam) f) u` into `L_lam → L_0` semigroup convergence
   and emitted-frequency pushforward. -/
structure PublishedRMTCoolingDrawPackage
    (g Φ Ω lam T U z_min C_q M₂ F : ℝ) where
  W : ℕ → Type
  instMeas : ∀ D, MeasurableSpace (W D)
  μ : ∀ D, @Measure (W D) (instMeas D)
  instProb : ∀ D, @IsProbabilityMeasure (W D) (instMeas D) (μ D)
  /-- Single drawn spectral coordinates `z D w i ∈ [-a_λ, a_λ]`. -/
  z : ∀ D, W D → Fin D → Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  /-- Single drawn coupling matrix `O D w : Matrix (Fin D) (Fin D) ℂ`. -/
  O : ∀ D, W D → Matrix (Fin D) (Fin D) ℂ
  bad : ∀ D, W D → Finset (Fin D)
  prior : ∀ D, W D → Fin D → ℝ
  /-- Common high-probability good-draw event `E_good D` (`μ D (E_good D) → 1`). -/
  E_good : ∀ D, Set (W D)
  p_bad : ℕ → ℝ
  hgood_meas : ∀ D, @MeasurableSet (W D) (instMeas D) (E_good D)
  hgood_prob : ∀ D, (μ D) (E_good D)ᶜ ≤ ENNReal.ofReal (p_bad D)
  hbad_tendsto : Tendsto p_bad atTop (𝓝 0)
  /-- Simple-spectrum condition on `E_phys = bohrSpectralEnergy Φ lam ∘ z` for all `w ∈ E_good D`. -/
  hsimple : ∀ D w, w ∈ E_good D → ∀ i, i ∉ bad D w → ∀ l,
    bohrSpectralEnergy Φ lam (z D w l).val = bohrSpectralEnergy Φ lam (z D w i).val → l = i
  /-- Published RMT clipping-rank bound `k_bad ≤ C_q D^{1/12}` on `E_good D`. -/
  hcard : ∀ D w, w ∈ E_good D → ((bad D w).card : ℝ) ≤ C_q * (D : ℝ) ^ ((1 : ℝ) / 12)
  hprior_nn : ∀ D w i, 0 ≤ prior D w i
  hprior_sum : ∀ D, 0 < D → ∀ w, (∑ i, prior D w i) = 1
  hprior_ub : ∀ D w, w ∈ E_good D → ∀ i, prior D w i ≤ 1 / ((D : ℝ) * z_min)
  hO_meas : ∀ D, @Measurable (W D) ℝ (instMeas D) _ (fun w => ‖O D w‖)
  hO_mom : ∀ D, ∫⁻ w, ENNReal.ofReal (‖O D w‖ ^ 2) ∂(μ D) ≤ ENNReal.ofReal M₂
  /-- Vanishing tick schedule `(δ_tick, N_tick)` for the fixed-`D` discrete-to-continuous limit `δ → 0⁺`. -/
  δ_tick : ℕ → ℝ
  N_tick : ℕ → ℕ
  hδ_tick_pos : ∀ m, 0 < δ_tick m
  hδ_tick_tendsto : Tendsto δ_tick atTop (𝓝 0)
  hNδ_tick : ∀ m, (N_tick m : ℝ) * δ_tick m ≤ T
  /-- Vanishing tick schedule `(δ, N)` for the growing-source clipping comparison. -/
  δ : ℕ → ℝ
  N : ℕ → ℕ
  hδ_pos : ∀ D, 0 < δ D
  hδ_tendsto : Tendsto δ atTop (𝓝 0)
  hNδ : ∀ D, (N D : ℝ) * δ D ≤ T
  Φ_test : ∀ D, (Fin (N D) → Option ℝ) → ℝ
  hΦ_test : ∀ D r, |Φ_test D r| ≤ F
  /-- Uniform empirical spectral convergence `μ_D(w) → bohrRawQProbabilityMeasure lam`
      (literally the canonical `q`-Hermite probability measure) over ALL good draws `w ∈ E_good D`. -/
  hWeak_good : ∀ φ : C(Icc (-bohrRawRadius lam) (bohrRawRadius lam), ℝ),
    ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ w ∈ E_good D,
      |((D : ℝ)⁻¹) * (∑ j : Fin D, φ (z D w j)) - ∫ y, φ y ∂bohrRawQProbabilityMeasure lam| ≤ ε
  /-- Uniform row-`ℓ¹` agreement of the ACTUAL physical transition rates
      `bohrSimpleTransitionRate (E_phys D w) (O D w) g Ω` with `(1/D) K_q` over ALL `w ∈ E_good D`. -/
  hr_row_l1_good : ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ w ∈ E_good D, ∀ i : Fin D,
    (∑ j : Fin D,
      |bohrSimpleTransitionRate (fun k => bohrSpectralEnergy Φ lam (z D w k).val)
          (O D w) g Ω i j -
        ((D : ℝ)⁻¹) * bohrFixedQMehlerKernel g Φ Ω lam (z D w i).val (z D w j).val|) ≤ ε

/-- **End-to-End Law-Backed Ordered Cooling Limit Return (`prop:cooling` (i), `δ → 0⁺`, `D → ∞`, `λ → 0⁺`):**
1. Law-backed good-draw event `μ D (E_good D) → 1`;
2. **Stage 1 (`δ → 0⁺` at fixed `D`):** for EVERY `D > 0`, EVERY `w : pkg.W D`, and EVERY
   `f ∈ C([-a_λ, a_λ], ℝ)`, discrete ticks converge to `exp((N_tick m * δ_tick m) • bohrGeneratorMatrix (E_phys D w) (O D w) g Ω)`;
3. **Stage 2a (`D → ∞` clipping):** `μ D`-averaged quantum-vs-classical record discrepancy → `0`;
4. **Stage 2b (`D → ∞` Mehler limit on EVERY `w ∈ E_good D` AND in `μ D`-probability):**
   `exp(t • bohrGeneratorMatrix (E_phys D w) (O D w) g Ω)` converges uniformly on `[0, T]` to
   `exp(t • L_q)` (with `L_q` integrating against the canonical `bohrRawQProbabilityMeasure lam`)
   on EVERY draw `w ∈ E_good D`, and its failure probability under `μ D` tends to `0`;
5. **Stage 3 (`λ → 0⁺`) WITH EXACT STAGE-2-TO-STAGE-3 INTERTWINING:**
   both generator intertwining `(L_q F) (z(u)) = (L_lam lam f) u` AND semigroup intertwining
   `(exp(t • L_q) F) (z(u)) = (exp(t • L_lam lam) f) u` hold identically for every `F ∈ C([-a_λ, a_λ], ℝ)`
   extending `f ∈ C([0, U], ℝ)` (and every `f ∈ C([0, U], ℝ)` admits an explicit continuous extension `F`),
   wired into `L_lam → L_0` semigroup convergence and the emitted-frequency pushforward. -/
theorem bohr_cooling_published_rmt_draw_return
    {g Φ Ω lam T U z_min C_q M₂ F : ℝ}
    (hg : 0 < g) (hΦ : 0 < Φ) (hΩ : 0 < Ω) (hlam : 0 < lam)
    (hT : 0 < T) (hU : 0 ≤ U) (hlamU : lam * U ≤ Real.pi)
    (hz : 0 < z_min) (hCq : 0 ≤ C_q) (hM₂ : 0 ≤ M₂) (hF : 0 ≤ F)
    (pkg : PublishedRMTCoolingDrawPackage g Φ Ω lam T U z_min C_q M₂ F) :
    letI := pkg.instMeas
    letI := pkg.instProb
    let I_a := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
    let K_q (x y : I_a) : ℝ := bohrFixedQMehlerKernel g Φ Ω lam x.1 y.1
    let E_phys (D : ℕ) (w : pkg.W D) (i : Fin D) : ℝ := bohrSpectralEnergy Φ lam (pkg.z D w i).val
    let L_phys (D : ℕ) (w : pkg.W D) : Matrix (Fin D) (Fin D) ℝ :=
      bohrGeneratorMatrix (E_phys D w) (pkg.O D w) g Ω
    Tendsto (fun D => (pkg.μ D) (pkg.E_good D)) atTop (𝓝 1) ∧
    (∀ (D : ℕ), 0 < D → ∀ (w : pkg.W D) (f : C(I_a, ℝ)),
      let P (m : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
        fun a b => bohrTickPopulation (E_phys D w) (pkg.O D w) g Ω (pkg.δ_tick m) a b
      Tendsto (fun m =>
        |∑ i : Fin D, pkg.prior D w i *
          (((P m ^ pkg.N_tick m) *ᵥ (fun j => f (pkg.z D w j))) i -
           (NormedSpace.exp (((pkg.N_tick m : ℝ) * pkg.δ_tick m) • L_phys D w) *ᵥ
             (fun j => f (pkg.z D w j))) i)|) atTop (𝓝 0)) ∧
    Tendsto (fun D => ENNReal.toReal
      (∫⁻ w, ENNReal.ofReal
        |bohrQuantumRecordExpectation (E_phys D w) (pkg.O D w) g Ω (pkg.δ D) (pkg.prior D w) (pkg.N D) (pkg.Φ_test D) -
         bohrPathRecordExpectation (E_phys D w) (pkg.O D w) g Ω (pkg.δ D) (pkg.prior D w) (pkg.N D) (pkg.Φ_test D)|
        ∂(pkg.μ D))) atTop (𝓝 0) ∧
    (∃ (L_q : C(I_a, ℝ) →L[ℝ] C(I_a, ℝ))
       (L_0 : C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ))
       (L_lam : ℝ → C(Icc 0 U, ℝ) →L[ℝ] C(Icc 0 U, ℝ)),
      (∀ (f : C(I_a, ℝ)) (x : I_a), (L_q f) x = ∫ y, K_q x y * (f y - f x) ∂bohrRawQProbabilityMeasure lam) ∧
      (∀ (f : C(I_a, ℝ)), ∀ ε > 0,
        (∀ᶠ D : ℕ in atTop, ∀ w ∈ pkg.E_good D, ∀ t ∈ Icc 0 T, ∀ i : Fin D,
          |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
            (NormedSpace.exp (t • L_q) f) (pkg.z D w i)| ≤ ε) ∧
        Tendsto (fun D => (pkg.μ D) {w | ∃ t ∈ Icc 0 T, ∃ i : Fin D,
          ε < |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
            (NormedSpace.exp (t • L_q) f) (pkg.z D w i)|}) atTop (𝓝 0)) ∧
      (∀ (F_z : C(I_a, ℝ)) (f : C(Icc 0 U, ℝ)),
        (∀ u : Icc 0 U, F_z (bohrRawQAngleMap lam u.1) = f u) →
        (∀ u : Icc 0 U, (L_q F_z) (bohrRawQAngleMap lam u.1) = (L_lam lam f) u) ∧
        (∀ (t : ℝ) (u : Icc 0 U),
          (NormedSpace.exp (t • L_q) F_z) (bohrRawQAngleMap lam u.1) =
            (NormedSpace.exp (t • L_lam lam) f) u)) ∧
      (∀ f : C(Icc 0 U, ℝ), ∃ F_z : C(I_a, ℝ), ∀ u : Icc 0 U, F_z (bohrRawQAngleMap lam u.1) = f u) ∧
      Tendsto (fun l => ‖L_lam l - L_0‖) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T,
        ‖NormedSpace.exp (t • L_lam l) - NormedSpace.exp (t • L_0)‖ ≤ ε) ∧
      (∀ u ∈ Ioc 0 U, ∀ test : ℝ → ℝ,
        (∫ ω in Ioo 0 (spectralEnergy Φ u), test ω * emittedFrequencyRate g Φ Ω u ω) =
          ∫ x in Ioo 0 u, test (recoilFrequency Φ u x) * sourceDropRate g Φ Ω u x)) := by
  letI := pkg.instMeas
  letI := pkg.instProb
  haveI : IsProbabilityMeasure (bohrRawQProbabilityMeasure lam) :=
    bohr_raw_q_probability_measure_isProb hlam
  let I_a := Icc (-bohrRawRadius lam) (bohrRawRadius lam)
  let K_q (x y : I_a) : ℝ := bohrFixedQMehlerKernel g Φ Ω lam x.1 y.1
  let E_phys (D : ℕ) (w : pkg.W D) (i : Fin D) : ℝ := bohrSpectralEnergy Φ lam (pkg.z D w i).val
  let L_phys (D : ℕ) (w : pkg.W D) : Matrix (Fin D) (Fin D) ℝ :=
    bohrGeneratorMatrix (E_phys D w) (pkg.O D w) g Ω
  have hcompl_zero : Tendsto (fun D => (pkg.μ D) (pkg.E_good D)ᶜ) atTop (𝓝 0) := by
    have hofReal : Tendsto (fun D => ENNReal.ofReal (pkg.p_bad D)) atTop (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp pkg.hbad_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
      (fun _ => zero_le _) pkg.hgood_prob
  have hgood_one : Tendsto (fun D => (pkg.μ D) (pkg.E_good D)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun D => (1 : ℝ≥0∞) - (pkg.μ D) (pkg.E_good D)ᶜ) atTop (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hcompl_zero (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hsub
    refine hsub.congr fun D => ?_
    rw [prob_compl_eq_one_sub (pkg.hgood_meas D),
      ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one)]
  have hgood_nonempty : ∀ᶠ D : ℕ in atTop, (pkg.E_good D).Nonempty := by
    have hpos : ∀ᶠ D : ℕ in atTop, (0 : ℝ≥0∞) < (pkg.μ D) (pkg.E_good D) :=
      hgood_one.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hpos] with D hD
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hD
    exact lt_irrefl 0 hD
  have hstage1 : ∀ (D : ℕ), 0 < D → ∀ (w : pkg.W D) (f : C(I_a, ℝ)),
      let P (m : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
        fun a b => bohrTickPopulation (E_phys D w) (pkg.O D w) g Ω (pkg.δ_tick m) a b
      Tendsto (fun m =>
        |∑ i : Fin D, pkg.prior D w i *
          (((P m ^ pkg.N_tick m) *ᵥ (fun j => f (pkg.z D w j))) i -
           (NormedSpace.exp (((pkg.N_tick m : ℝ) * pkg.δ_tick m) • L_phys D w) *ᵥ
             (fun j => f (pkg.z D w j))) i)|) atTop (𝓝 0) := by
    intro D hD w f
    have hF_bd : ∀ j : Fin D, |f (pkg.z D w j)| ≤ ‖f‖ := fun j => by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (pkg.z D w j)
    exact bohr_discrete_tick_to_continuous_semigroup_tendsto_zero
      (E_phys D w) (pkg.O D w) g hΩ (pkg.prior D w) (pkg.hprior_nn D w) (pkg.hprior_sum D hD w)
      (fun j => f (pkg.z D w j)) (norm_nonneg f) hF_bd pkg.δ_tick pkg.N_tick
      (fun m => (pkg.hδ_tick_pos m).le) pkg.hδ_tick_tendsto pkg.hNδ_tick
  have hclip := bohr_growing_source_clipping_record_tendsto_zero pkg.μ E_phys pkg.O pkg.bad pkg.prior
    pkg.E_good pkg.p_bad hg hΩ hT hz hCq (by norm_num : (1 : ℝ) / 12 < 1) hM₂ hF
    pkg.hgood_meas pkg.hgood_prob pkg.hbad_tendsto pkg.hsimple pkg.hcard pkg.hprior_nn
    pkg.hprior_sum pkg.hprior_ub pkg.hO_meas pkg.hO_mom pkg.δ pkg.N
    (fun D => (pkg.hδ_pos D).le) pkg.hNδ pkg.Φ_test pkg.hΦ_test
  have ha_pos : 0 < bohrRawRadius lam :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))))
  let z_fallback : I_a := ⟨0, ⟨by linarith, ha_pos.le⟩⟩
  have hseq_tendsto : ∀ (z_seq : ∀ D : ℕ, Fin D → I_a) (r_seq : ∀ D : ℕ, Fin D → Fin D → ℝ),
      (∀ D i j, 0 ≤ r_seq D i j) →
      (∀ φ : C(I_a, ℝ), Tendsto (fun D : ℕ => ((D : ℝ)⁻¹) * ∑ j : Fin D, φ (z_seq D j))
        atTop (𝓝 (∫ y, φ y ∂bohrRawQProbabilityMeasure lam))) →
      (∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ i : Fin D,
        (∑ j : Fin D, |r_seq D i j - ((D : ℝ)⁻¹) * K_q (z_seq D i) (z_seq D j)|) ≤ ε) →
      ∃ L_q : C(I_a, ℝ) →L[ℝ] C(I_a, ℝ),
        (∀ (f : C(I_a, ℝ)) (x : I_a), (L_q f) x = ∫ y, K_q x y * (f y - f x) ∂bohrRawQProbabilityMeasure lam) ∧
        (∀ (f : C(I_a, ℝ)), ∀ ε > 0, ∀ᶠ D : ℕ in atTop, ∀ t ∈ Icc 0 T, ∀ i : Fin D,
          let L_D : Matrix (Fin D) (Fin D) ℝ := fun a b =>
            if a = b then -(∑ k : Fin D, if k = a then 0 else r_seq D a k) else r_seq D a b
          |(NormedSpace.exp (t • L_D) *ᵥ (fun j => f (z_seq D j))) i -
            (NormedSpace.exp (t • L_q) f) (z_seq D i)| ≤ ε) := by
    intro z_seq r_seq hr_nn hweak hr_l1
    obtain ⟨L_q, hLq_def, _, hLq_semi⟩ :=
      bohr_finite_source_to_mehler_generator_and_semigroup_tendsto
        (g := g) (Φ := Φ) hΩ hlam hT.le (bohrRawQProbabilityMeasure lam) z_seq hweak
    exact ⟨L_q, hLq_def, hLq_semi r_seq hr_nn hr_l1⟩
  classical
  let z_base (D : ℕ) : Fin D → I_a :=
    if h : (pkg.E_good D).Nonempty then pkg.z D h.some else fun _ => z_fallback
  let r_base (D : ℕ) : Fin D → Fin D → ℝ :=
    if h : (pkg.E_good D).Nonempty then
      bohrSimpleTransitionRate (E_phys D h.some) (pkg.O D h.some) g Ω
    else fun _ _ => 0
  have hr_phys_nn (D : ℕ) (w : pkg.W D) (i j : Fin D) :
      0 ≤ bohrSimpleTransitionRate (E_phys D w) (pkg.O D w) g Ω i j := by
    unfold bohrSimpleTransitionRate emissionBath
    have hden : 0 < Ω + max (E_phys D w i - E_phys D w j) 0 :=
      add_pos_of_pos_of_nonneg hΩ (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (sq_nonneg g) (div_nonneg (le_max_right _ _) hden.le))
      (Complex.normSq_nonneg _)
  have hweak_of_sel : ∀ (z_s : ∀ D, Fin D → I_a),
      (∀ᶠ D in atTop, ∃ w ∈ pkg.E_good D, z_s D = pkg.z D w) →
      ∀ φ : C(I_a, ℝ), Tendsto (fun D : ℕ => ((D : ℝ)⁻¹) * ∑ j : Fin D, φ (z_s D j))
        atTop (𝓝 (∫ y, φ y ∂bohrRawQProbabilityMeasure lam)) := by
    intro z_s hsel φ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (pkg.hWeak_good φ (ε / 2) (by linarith)).and hsel
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    refine ⟨N0, fun D hD => ?_⟩
    obtain ⟨hW, w, hw, hzeq⟩ := hN0 D hD
    rw [hzeq, Real.dist_eq]
    exact (hW w hw).trans_lt (by linarith)
  have hbase_sel : ∀ᶠ D in atTop, ∃ w ∈ pkg.E_good D, z_base D = pkg.z D w := by
    filter_upwards [hgood_nonempty] with D hD
    exact ⟨hD.some, hD.some_mem, dif_pos hD⟩
  obtain ⟨L_q, hLq_def, _⟩ := hseq_tendsto z_base r_base
    (fun D i j => by dsimp [r_base]; split_ifs with h; exact hr_phys_nn D h.some i j; exact le_rfl)
    (hweak_of_sel z_base hbase_sel)
    (fun ε hε => by
      filter_upwards [pkg.hr_row_l1_good ε hε, hgood_nonempty] with D hR hD i
      simp only [z_base, r_base, dif_pos hD]
      exact hR hD.some hD.some_mem i)
  have hstage2b : ∀ (f : C(I_a, ℝ)), ∀ ε > 0,
      (∀ᶠ D : ℕ in atTop, ∀ w ∈ pkg.E_good D, ∀ t ∈ Icc 0 T, ∀ i : Fin D,
        |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
          (NormedSpace.exp (t • L_q) f) (pkg.z D w i)| ≤ ε) ∧
      Tendsto (fun D => (pkg.μ D) {w | ∃ t ∈ Icc 0 T, ∃ i : Fin D,
        ε < |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
          (NormedSpace.exp (t • L_q) f) (pkg.z D w i)|}) atTop (𝓝 0) := by
    intro f ε hε
    have hunif : ∀ᶠ D : ℕ in atTop, ∀ w ∈ pkg.E_good D, ∀ t ∈ Icc 0 T, ∀ i : Fin D,
        |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
          (NormedSpace.exp (t • L_q) f) (pkg.z D w i)| ≤ ε := by
      by_contra hnot
      have hfreq : ∃ᶠ D : ℕ in atTop, ∃ w ∈ pkg.E_good D, ∃ t ∈ Icc 0 T, ∃ i : Fin D,
          ε < |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
            (NormedSpace.exp (t • L_q) f) (pkg.z D w i)| := by
        rw [Filter.not_eventually] at hnot
        refine hnot.mono fun D hD => ?_
        push_neg at hD; exact hD
      let BadP (D : ℕ) : Prop := ∃ w ∈ pkg.E_good D, ∃ t ∈ Icc 0 T, ∃ i : Fin D,
          ε < |(NormedSpace.exp (t • L_phys D w) *ᵥ (fun j => f (pkg.z D w j))) i -
            (NormedSpace.exp (t • L_q) f) (pkg.z D w i)|
      let z_bad (D : ℕ) : Fin D → I_a :=
        if hB : BadP D then pkg.z D hB.choose
        else if hG : (pkg.E_good D).Nonempty then pkg.z D hG.some
        else fun _ => z_fallback
      let r_bad (D : ℕ) : Fin D → Fin D → ℝ :=
        if hB : BadP D then bohrSimpleTransitionRate (E_phys D hB.choose) (pkg.O D hB.choose) g Ω
        else if hG : (pkg.E_good D).Nonempty then
          bohrSimpleTransitionRate (E_phys D hG.some) (pkg.O D hG.some) g Ω
        else fun _ _ => 0
      have hbad_sel : ∀ᶠ D in atTop, ∃ w ∈ pkg.E_good D, z_bad D = pkg.z D w := by
        filter_upwards [hgood_nonempty] with D hG
        by_cases hB : BadP D
        · exact ⟨hB.choose, hB.choose_spec.1, by simp [z_bad, hB]⟩
        · exact ⟨hG.some, hG.some_mem, by simp [z_bad, hB, hG]⟩
      have hbad_l1 : ∀ η > 0, ∀ᶠ D : ℕ in atTop, ∀ i : Fin D,
          (∑ j : Fin D, |r_bad D i j - ((D : ℝ)⁻¹) * K_q (z_bad D i) (z_bad D j)|) ≤ η := by
        intro η hη
        filter_upwards [pkg.hr_row_l1_good η hη, hgood_nonempty] with D hR hG i
        by_cases hB : BadP D
        · simp only [z_bad, r_bad, dif_pos hB]
          exact hR hB.choose hB.choose_spec.1 i
        · simp only [z_bad, r_bad, dif_neg hB, dif_pos hG]
          exact hR hG.some hG.some_mem i
      obtain ⟨L_q', hLq'_def, hLq'_semi⟩ := hseq_tendsto z_bad r_bad
        (fun D i j => by
          dsimp [r_bad]
          split_ifs with hB hG
          · exact hr_phys_nn D hB.choose i j
          · exact hr_phys_nn D hG.some i j
          · exact le_rfl)
        (hweak_of_sel z_bad hbad_sel) hbad_l1
      have hLq_eq : L_q' = L_q := by
        ext g_f x; rw [hLq'_def, hLq_def]
      rw [hLq_eq] at hLq'_semi
      have hcontra := (hLq'_semi f ε hε).and_frequently hfreq
      obtain ⟨D, hD_ok, hD_bad⟩ := hcontra.exists
      have hB : BadP D := hD_bad
      obtain ⟨_, t, ht, i, hgt⟩ := hB.choose_spec
      have hle := hD_ok t ht i
      have hL_eq : (fun a b => if a = b then -(∑ k : Fin D, if k = a then 0 else r_bad D a k) else r_bad D a b) =
          L_phys D hB.choose := by
        ext a b; simp only [r_bad, dif_pos hB, L_phys, bohrGeneratorMatrix]
      have hz_eq : z_bad D = pkg.z D hB.choose := dif_pos hB
      rw [hL_eq, hz_eq] at hle
      linarith
    refine ⟨hunif, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcompl_zero
      (Filter.Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hunif] with D hD
    refine measure_mono fun w hw => ?_
    intro hgood
    obtain ⟨t, ht, i, hgt⟩ := hw
    linarith [hD w hgood t ht i]
  obtain ⟨L_0, L_lam, _, hLlam_def, hL_op, hL_semi, hfreq⟩ :=
    bohr_mehler_to_gamma_semigroup_convergence_and_frequency_return (g := g) hΦ hΩ hU hT.le
  obtain ⟨hintertwine, hext⟩ :=
    bohr_stage2_to_stage3_generator_and_semigroup_intertwining hΦ hΩ hlam hU hlamU
      L_q hLq_def (L_lam lam) (hLlam_def lam hlam)
  exact ⟨hgood_one, hstage1, hclip,
    ⟨L_q, L_0, L_lam, hLq_def, hstage2b, hintertwine, hext, hL_op, hL_semi, hfreq⟩⟩

/-- Minimal typed RMT-draw record for `prop:cooling` (vi) (`app_g.tex:362-378`), supplying the
high-probability `k_bad ≤ C_q D^{1/12}` rank bound and weak empirical convergence with atomless
interval endpoints `ν {a} = 0, ν {b} = 0`. -/
structure PublishedRMTDarkPlusDrawPackage
    (q Φ_scale g Ω β δ_max T M F L_test a b C_q : ℝ) where
  E : ∀ D, Fin D → ℝ
  B : ∀ D, Matrix (Fin D) (Fin D) ℂ
  δ : ℕ → ℝ
  hδ : ∀ D, 0 ≤ δ D ∧ δ D ≤ δ_max
  ξ : ℕ → ℝ
  hξ : ∀ D, ξ D ∈ Set.Icc 1 2
  hE_nn : ∀ D i, 0 ≤ E D i
  bad_clip : ∀ D, Finset (Fin D)
  hE_pos : ∀ D, 2 ≤ D → ∀ i : Fin D, i ∉ bad_clip D → 2 ≤ i.val → 0 < E D i
  hE_simple : ∀ D, 2 ≤ D → ∀ i ∉ bad_clip D, ∀ l, E D l = E D i → l = i
  hEp_inj : ∀ D, 2 ≤ D → Function.Injective (plusBohrEnergy (E D) Φ_scale (ξ D))
  /-- Published RMT clipping-rank bound `k_bad ≤ C_q D^{1/12}` (automatically yielding `o(D)`). -/
  hbad_card : ∀ D, ((bad_clip D).card : ℝ) ≤ C_q * (D : ℝ) ^ ((1 : ℝ) / 12)
  hO : ∀ D, ‖selectedBohrCoupling q (B D)‖ ≤ M
  N : ℕ → ℕ
  hT : ∀ D, (N D : ℝ) * δ D ≤ T
  Φ_test : ∀ D, (Fin (N D) → Option ℝ) → ℝ
  hΦ_test : ∀ D r, |Φ_test D r| ≤ F
  hΦ_lip : ∀ D, IsBohrRecordLipschitz L_test (Φ_test D)
  ν : MeasureTheory.Measure ℝ
  instFiniteNu : MeasureTheory.IsFiniteMeasure ν
  hweak : ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun D : ℕ => ((D : ℝ)⁻¹) * ∑ i : Fin D, f (E D i)) atTop (𝓝 (∫ x, f x ∂ν))
  ha_atom : ν {a} = 0
  hb_atom : ν {b} = 0
  hm_pos : 0 < ∫ x, (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) x ∂ν

/-- End-to-end `prop:cooling` (vi) wiring from `PublishedRMTDarkPlusDrawPackage` directly into
`BohrDarkPlusReturn.bohr_interval_conditioned_gibbs_prior_tendsto_zero`: automatically derives
`(bad_clip D).card / D → 0` from `k_bad ≤ C_q D^{1/12}` and returns vanishing DARK-vs-ORIGINAL
and PLUS-vs-ORIGINAL quantum Born record discrepancies on each model's own `[a, b]`-conditioned
Gibbs prior. -/
theorem bohr_dark_plus_published_rmt_draw_return
    {q Φ_scale g Ω β δ_max T M F L_test a b C_q : ℝ}
    (hΦs : 0 < Φ_scale) (hΩ : 0 < Ω) (hβ : 0 ≤ β) (hδm : 0 ≤ δ_max) (hT_nn : 0 ≤ T)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hL : 0 ≤ L_test)
    (pkg : PublishedRMTDarkPlusDrawPackage q Φ_scale g Ω β δ_max T M F L_test a b C_q) :
    letI := pkg.instFiniteNu
    let m_lim := ∫ x, (Set.Icc a b).indicator (fun t => Real.exp (-(β * max t 0))) x ∂pkg.ν
    let pred (x : ℝ) : Prop := x ∈ Set.Icc a b
    let Ed (D : ℕ) := darkBohrEnergy (pkg.E D)
    let Ep (D : ℕ) := plusBohrEnergy (pkg.E D) Φ_scale (pkg.ξ D)
    let w_orig (D : ℕ) (i : Fin D) := if pred (pkg.E D i) then Real.exp (-(β * pkg.E D i)) else 0
    let w_dark (D : ℕ) (i : Fin D) := if pred (Ed D i) then Real.exp (-(β * Ed D i)) else 0
    let w_plus (D : ℕ) (i : Fin D) := if pred (Ep D i) then Real.exp (-(β * Ep D i)) else 0
    let prior_orig (D : ℕ) (i : Fin D) := w_orig D i / (∑ j, w_orig D j)
    let prior_dark (D : ℕ) (i : Fin D) := w_dark D i / (∑ j, w_dark D j)
    let prior_plus (D : ℕ) (i : Fin D) := w_plus D i / (∑ j, w_plus D j)
    let bdy_card (D : ℕ) : ℕ :=
      (univ.filter (fun i : Fin D => (pred (Ep D i) ↔ ¬ pred (Ed D i)))).card
    Tendsto (fun D : ℕ => (bdy_card D : ℝ) / (D : ℝ)) atTop (𝓝 0) ∧
    (∀ᶠ D : ℕ in atTop,
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_orig D j ∧
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_dark D j ∧
      (m_lim / 2) * (D : ℝ) ≤ ∑ j, w_plus D j) ∧
    Tendsto (fun D : ℕ =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (Ed D) (selectedBohrCoupling q (darkBohrCoupling (pkg.B D)))
            g Ω (pkg.δ D) (prior_dark D) (pkg.N D) (pkg.Φ_test D) -
          bohrQuantumRecordExpectation (pkg.E D) (selectedBohrCoupling q (pkg.B D))
            g Ω (pkg.δ D) (prior_orig D) (pkg.N D) (pkg.Φ_test D)|
      else 0) atTop (𝓝 0) ∧
    Tendsto (fun D : ℕ =>
      if 2 ≤ D then
        |bohrQuantumRecordExpectation (Ep D) (selectedBohrCoupling q (plusBohrCoupling (pkg.B D)))
            g Ω (pkg.δ D) (prior_plus D) (pkg.N D) (pkg.Φ_test D) -
          bohrQuantumRecordExpectation (pkg.E D) (selectedBohrCoupling q (pkg.B D))
            g Ω (pkg.δ D) (prior_orig D) (pkg.N D) (pkg.Φ_test D)|
      else 0) atTop (𝓝 0) := by
  letI := pkg.instFiniteNu
  have hbad_lim : Tendsto (fun D : ℕ => ((pkg.bad_clip D).card : ℝ) / (D : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun D : ℕ => C_q * (D : ℝ) ^ (-(11 / 12 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 11 / 12)).comp
        tendsto_natCast_atTop_atTop).const_mul C_q
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hDpos.le)]
    calc ((pkg.bad_clip D).card : ℝ) / (D : ℝ)
        ≤ (C_q * (D : ℝ) ^ ((1 : ℝ) / 12)) / (D : ℝ) :=
          div_le_div_of_nonneg_right (pkg.hbad_card D) hDpos.le
      _ = C_q * (D : ℝ) ^ (-(11 / 12 : ℝ)) := by
          have hdiv : (D : ℝ) ^ ((1 : ℝ) / 12) / (D : ℝ) = (D : ℝ) ^ (-(11 / 12 : ℝ)) := by
            conv_lhs => rhs; rw [← Real.rpow_one (D : ℝ)]
            rw [← Real.rpow_sub hDpos]
            congr 1; norm_num
          rw [mul_div_assoc, hdiv]
  exact bohr_interval_conditioned_gibbs_prior_tendsto_zero pkg.E pkg.B
    hΦs hΩ hβ hδm hT_nn hM hF hL pkg.δ pkg.hδ pkg.ξ pkg.hξ pkg.hE_nn pkg.bad_clip
    pkg.hE_pos pkg.hE_simple pkg.hEp_inj hbad_lim pkg.hO pkg.N pkg.hT pkg.Φ_test pkg.hΦ_test
    pkg.hΦ_lip pkg.ν pkg.hweak pkg.ha_atom pkg.hb_atom pkg.hm_pos

/-- Exact unitary DFT matrix `F_D j i = (1 / √D) exp(2π i (j * i) / D)` satisfies `‖F_D‖ ≤ 1`. -/
private theorem dft_matrix_opNorm_le_one (D : ℕ) (hD : 0 < D) :
    let F_D : Matrix (Fin D) (Fin D) ℂ := fun j i =>
      (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((j.val * i.val : ℕ) : ℝ) / (D : ℝ)))
    ‖F_D‖ ≤ 1 := by
  intro F_D
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hF_unitary : F_Dᴴ * F_D = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, F_D]
    have hconj (j : Fin D) :
        star ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j.val * a.val : ℕ) : ℝ) / (D : ℝ)))) =
        (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (((j.val * a.val : ℕ) : ℝ) / (D : ℝ)))) := by
      rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 1
      simp [map_mul, map_ofNat, Complex.conj_ofReal]
    simp_rw [hconj]
    have hterm (j : Fin D) :
        (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (((j.val * a.val : ℕ) : ℝ) / (D : ℝ)))) *
        ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((j.val * b.val : ℕ) : ℝ) / (D : ℝ)))) =
        ((D : ℂ)⁻¹) * (Complex.exp (2 * Real.pi * Complex.I * ((((b.val : ℝ) - (a.val : ℝ)) / (D : ℝ) : ℝ) : ℂ))) ^ j.val := by
      have hsq : ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ)) = ((D : ℂ)⁻¹) := by
        rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt hDpos.le, ofReal_inv, ofReal_natCast]
      rw [← Complex.exp_nat_mul]
      calc _ = ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (((j.val * a.val : ℕ) : ℝ) / (D : ℝ)))) *
               Complex.exp (2 * Real.pi * Complex.I * (((j.val * b.val : ℕ) : ℝ) / (D : ℝ)))) := by ring
        _ = ((D : ℂ)⁻¹) * Complex.exp (-(2 * Real.pi * Complex.I * (((j.val * a.val : ℕ) : ℝ) / (D : ℝ))) +
              2 * Real.pi * Complex.I * (((j.val * b.val : ℕ) : ℝ) / (D : ℝ))) := by
              rw [hsq, ← Complex.exp_add]
        _ = _ := by
              congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((((b.val : ℝ) - (a.val : ℝ)) / (D : ℝ) : ℝ) : ℂ))
    by_cases hab : a = b
    · subst hab
      have hζ1 : ζ = 1 := by simp [ζ]
      rw [if_pos rfl, hζ1]
      have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
      simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hDc]
    · rw [if_neg hab]
      have hζD : ζ ^ D = 1 := by
        dsimp [ζ]; rw [← Complex.exp_nat_mul]
        have harg : (D : ℂ) * (2 * Real.pi * Complex.I * ((((b.val : ℝ) - (a.val : ℝ)) / (D : ℝ) : ℝ) : ℂ)) =
            (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
          push_cast; field_simp [hDc]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
        have hrat : ((((b.val : ℝ) - (a.val : ℝ)) / (D : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ h2piI
          calc 2 * Real.pi * Complex.I * ((((b.val : ℝ) - (a.val : ℝ)) / (D : ℝ) : ℝ) : ℂ)
              = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
        have hratR : ((b.val : ℝ) - (a.val : ℝ)) / (D : ℝ) = (k : ℝ) := by
          exact_mod_cast hrat
        have hlt1 : |(k : ℝ)| < 1 := by
          rw [← hratR, abs_div, abs_of_pos hDpos, div_lt_one hDpos, abs_lt]
          have ha : (a.val : ℝ) < (D : ℝ) := by exact_mod_cast a.isLt
          have hb : (b.val : ℝ) < (D : ℝ) := by exact_mod_cast b.isLt
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) b.val]
        have hk0 : k = 0 := by
          have hltZ : |k| < 1 := by exact_mod_cast hlt1
          have := abs_lt.mp hltZ
          omega
        subst hk0
        simp only [Int.cast_zero, div_eq_zero_iff, hDpos.ne', or_false] at hratR
        exact hab (Fin.ext (by exact_mod_cast (by linarith : (a.val : ℝ) = (b.val : ℝ))))
      have hgeom : (∑ j : Fin D, ζ ^ j.val) = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hmul := geom_sum_mul ζ D
        rw [hζD, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne1)
      rw [hgeom, mul_zero]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  change ‖Matrix.toLpLin 2 2 F_D v‖ ≤ ‖v‖
  rw [Matrix.toLpLin_apply]
  have hsq : ‖WithLp.toLp 2 (F_D *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnormC : (∑ j : Fin D, ‖(F_D *ᵥ v.ofLp) j‖ ^ 2 : ℝ) =
        (star (F_D *ᵥ v.ofLp) ⬝ᵥ (F_D *ᵥ v.ofLp)).re := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hvC : (∑ i : Fin D, ‖v i‖ ^ 2 : ℝ) = (star v.ofLp ⬝ᵥ v.ofLp).re := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdot : star (F_D *ᵥ v.ofLp) ⬝ᵥ (F_D *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hF_unitary, Matrix.vecMul_one]
    have h1 : (∑ j : Fin D, ‖(WithLp.toLp 2 (F_D *ᵥ v.ofLp)) j‖ ^ 2) =
        (star (F_D *ᵥ v.ofLp) ⬝ᵥ (F_D *ᵥ v.ofLp)).re := hnormC
    rw [h1, hdot, ← hvC]
  nlinarith [norm_nonneg (WithLp.toLp 2 (F_D *ᵥ v.ofLp)), norm_nonneg v]

private theorem bohr_mehler_kernel_symm (lam x y : ℝ) :
    bohrMehlerKernel lam y x = bohrMehlerKernel lam x y := by
  unfold bohrMehlerKernel
  dsimp only
  congr 1
  apply tprod_congr
  intro j
  unfold bohrMehlerDenomFactor
  ring

private theorem canonical_q1_quantile_quadrature :
    ∃ u_grid : ∀ D : ℕ, Fin D → Icc (0 : ℝ) Real.pi,
      (∀ D : ℕ, StrictMono (fun i : Fin D => (u_grid D i).1)) ∧
      (∀ φ : C(Icc (-bohrRawRadius 1) (bohrRawRadius 1), ℝ),
        ∀ ε > 0, ∀ᶠ D : ℕ in atTop,
          |((D : ℝ)⁻¹) * (∑ j : Fin D, φ (bohrRawQAngleMap 1 (u_grid D j).1)) -
            ∫ y, φ y ∂bohrRawQProbabilityMeasure 1| ≤ ε) := by
  have hnorm : (∫ u in Ioo (0 : ℝ) Real.pi, canonicalQEdgeProbabilityDensity 1 u) = 1 := by
    simpa [div_one] using canonical_q_edge_density_integral_eq_one zero_lt_one
  let ρ : ℝ → ℝ := canonicalQEdgeProbabilityDensity 1
  have hρ_cont : Continuous ρ := canonical_q_edge_density_continuous zero_lt_one
  have hρ_nn : ∀ t, 0 ≤ ρ t := canonical_q_edge_density_nonneg zero_lt_one
  have hρ_pos : ∀ t ∈ Ioo (0 : ℝ) Real.pi, 0 < ρ t := fun t ht =>
    canonical_q_edge_density_pos_on_Ioo zero_lt_one (by simpa [div_one] using ht)
  let F_raw : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, ρ t
  have hF_cont : Continuous F_raw :=
    intervalIntegral.continuous_primitive (fun a b => hρ_cont.intervalIntegrable a b) 0
  have hF0 : F_raw 0 = 0 := intervalIntegral.integral_same
  have hFpi : F_raw Real.pi = 1 := by
    dsimp [F_raw]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hnorm
  have hF_strict : StrictMonoOn F_raw (Icc (0 : ℝ) Real.pi) := by
    intro x hx y hy hxy
    have hdiff : F_raw y - F_raw x = ∫ t in x..y, ρ t := by
      dsimp [F_raw]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hρ_cont.intervalIntegrable 0 x) (hρ_cont.intervalIntegrable x y)]
      ring
    have hpos : 0 < ∫ t in x..y, ρ t := by
      refine intervalIntegral.integral_pos hxy hρ_cont.continuousOn (fun t _ => hρ_nn t) ?_
      refine ⟨(x + y) / 2, ⟨by linarith, by linarith⟩,
        hρ_pos ((x + y) / 2) ⟨by linarith [hx.1], by linarith [hy.2]⟩⟩
    linarith
  have hF_mem (u : Icc (0 : ℝ) Real.pi) : F_raw u.1 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have h0 := hF_strict.monotoneOn ⟨le_rfl, Real.pi_pos.le⟩ u.2 u.2.1; linarith [hF0]
    · have h1 := hF_strict.monotoneOn u.2 ⟨Real.pi_pos.le, le_rfl⟩ u.2.2; linarith [hFpi]
  let F_sub : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) 1 := fun u => ⟨F_raw u.1, hF_mem u⟩
  have hF_sub_cont : Continuous F_sub :=
    Continuous.subtype_mk (hF_cont.comp continuous_subtype_val) _
  have hF_sub_strict : StrictMono F_sub := fun a b hab => hF_strict a.2 b.2 hab
  have hF_sub_bij : Function.Bijective F_sub := by
    refine ⟨hF_sub_strict.injective, fun y => ?_⟩
    have himg : y.1 ∈ Icc (F_raw 0) (F_raw Real.pi) := by rw [hF0, hFpi]; exact y.2
    obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc Real.pi_pos.le hF_cont.continuousOn himg
    exact ⟨⟨u, hu⟩, Subtype.ext hFu⟩
  let e : Icc (0 : ℝ) Real.pi ≃ Icc (0 : ℝ) 1 := Equiv.ofBijective F_sub hF_sub_bij
  let H : Icc (0 : ℝ) Real.pi ≃ₜ Icc (0 : ℝ) 1 := hF_sub_cont.homeoOfEquivCompactToT2 (f := e)
  have hH_apply (u : Icc (0 : ℝ) Real.pi) : (H u).1 = F_raw u.1 := rfl
  have hH_symm_strict : StrictMono H.symm := by
    intro y₁ y₂ hy
    by_contra hnot
    push_neg at hnot
    have h1 : H (H.symm y₂) ≤ H (H.symm y₁) := hF_sub_strict.monotone hnot
    rw [H.apply_symm_apply, H.apply_symm_apply] at h1
    exact not_le_of_gt hy h1
  have hH_symm_zero : (H.symm ⟨0, ⟨le_rfl, zero_le_one⟩⟩).1 = 0 := by
    have h1 : H ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩ = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext hF0
    have h2 := congrArg Subtype.val (H.symm_apply_apply ⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩)
    rw [h1] at h2
    exact h2
  have hH_symm_one : (H.symm ⟨1, ⟨zero_le_one, le_rfl⟩⟩).1 = Real.pi := by
    have h1 : H ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩⟩ = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Subtype.ext hFpi
    have h2 := congrArg Subtype.val (H.symm_apply_apply ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩⟩)
    rw [h1] at h2
    exact h2
  let midPt (D : ℕ) (j : Fin D) : Icc (0 : ℝ) 1 :=
    ⟨((j.val : ℝ) + 1 / 2) / (D : ℝ), by
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos j).ne')
      have hj1 : (j.val : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast j.isLt
      exact ⟨by positivity, (div_le_one hDpos).mpr (by linarith)⟩⟩
  let u_grid (D : ℕ) (j : Fin D) : Icc (0 : ℝ) Real.pi := H.symm (midPt D j)
  refine ⟨u_grid, fun D i j hij => ?_, fun φ ε hε => ?_⟩
  · have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos i).ne')
    have hmid : midPt D i < midPt D j := by
      change ((i.val : ℝ) + 1 / 2) / (D : ℝ) < ((j.val : ℝ) + 1 / 2) / (D : ℝ)
      have hijR : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
      exact div_lt_div_of_pos_right (by linarith) hDpos
    exact hH_symm_strict hmid
  · rw [bohr_raw_q_probability_measure_integral zero_lt_one φ, div_one]
    let g : Icc (0 : ℝ) 1 → ℝ := fun y => φ (bohrRawQAngleMap 1 (H.symm y).1)
    have hg_cont : Continuous g :=
      φ.continuous.comp ((bohr_raw_q_angle_map_continuous 1).comp (continuous_subtype_val.comp H.symm.continuous))
    have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg_cont
    rw [Metric.uniformContinuous_iff] at hg_uc
    obtain ⟨η, hη, hη_uc⟩ := hg_uc ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max (1 / η) 1)
    filter_upwards [eventually_ge_atTop N0] with D hD
    have hD_pos_nat : 0 < D := by
      have : (1 : ℝ) < (D : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN0 (by exact_mod_cast hD))
      exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
    have hstep_lt : (1 : ℝ) / (D : ℝ) < η := by
      have h1 : 1 / η < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN0 (by exact_mod_cast hD))
      rw [div_lt_iff₀ hDpos]
      exact (div_lt_iff₀ hη).mp h1 |>.trans_eq (mul_comm _ _)
    let bp (k : ℕ) : Icc (0 : ℝ) 1 :=
      ⟨min 1 ((k : ℝ) / (D : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
    let b (k : ℕ) : ℝ := (H.symm (bp k)).1
    have hb0 : b 0 = 0 := by
      have : bp 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Subtype.ext (by simp [bp])
      dsimp [b]; rw [this, hH_symm_zero]
    have hbD : b D = Real.pi := by
      have : bp D = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := Subtype.ext (by simp [bp, div_self hDpos.ne'])
      dsimp [b]; rw [this, hH_symm_one]
    have hFb (k : ℕ) (hk : k ≤ D) : F_raw (b k) = (k : ℝ) / (D : ℝ) := by
      have hk1 : (k : ℝ) / (D : ℝ) ≤ 1 := (div_le_one hDpos).mpr (by exact_mod_cast hk)
      have h1 : (H (H.symm (bp k))).1 = (bp k).1 := congrArg Subtype.val (H.apply_symm_apply (bp k))
      rw [hH_apply] at h1
      simpa [b, bp, min_eq_right hk1] using h1
    have hbin_mass (j : Fin D) : (∫ t in b j.val..b (j.val + 1), ρ t) = (D : ℝ)⁻¹ := by
      have hsub : (∫ t in b j.val..b (j.val + 1), ρ t) = F_raw (b (j.val + 1)) - F_raw (b j.val) := by
        dsimp [F_raw]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hρ_cont.intervalIntegrable 0 (b j.val)) (hρ_cont.intervalIntegrable (b j.val) (b (j.val + 1)))]
        ring
      rw [hsub, hFb (j.val + 1) j.isLt, hFb j.val j.isLt.le]
      push_cast; field_simp [hDpos.ne']; ring
    have hbin_le (j : Fin D) : b j.val ≤ b (j.val + 1) := by
      apply hH_symm_strict.monotone
      change min 1 ((j.val : ℝ) / (D : ℝ)) ≤ min 1 (((j.val + 1 : ℕ) : ℝ) / (D : ℝ))
      gcongr; omega
    have hψ_cont : Continuous (fun t : ℝ => φ (bohrRawQAngleMap 1 t) * ρ t) :=
      (φ.continuous.comp (bohr_raw_q_angle_map_continuous 1)).mul hρ_cont
    have hsplit : (∫ v in (0 : ℝ)..Real.pi, φ (bohrRawQAngleMap 1 v) * ρ v) =
        ∑ j : Fin D, ∫ v in b j.val..b (j.val + 1), φ (bohrRawQAngleMap 1 v) * ρ v := by
      rw [← hb0, ← hbD, Fin.sum_univ_eq_sum_range (fun k => ∫ v in b k..b (k + 1), φ (bohrRawQAngleMap 1 v) * ρ v) D]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ =>
        hψ_cont.intervalIntegrable (b k) (b (k + 1))).symm
    have hsum_eq : ((D : ℝ)⁻¹) * (∑ j : Fin D, φ (bohrRawQAngleMap 1 (u_grid D j).1)) =
        ∑ j : Fin D, ∫ v in b j.val..b (j.val + 1), φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, hbin_mass j, mul_comm]
    rw [hsplit, hsum_eq, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin D, ((∫ v in b j.val..b (j.val + 1), φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v) -
            (∫ v in b j.val..b (j.val + 1), φ (bohrRawQAngleMap 1 v) * ρ v))|
        ≤ ∑ j : Fin D, |(∫ v in b j.val..b (j.val + 1), φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v) -
            (∫ v in b j.val..b (j.val + 1), φ (bohrRawQAngleMap 1 v) * ρ v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin D, ε * (D : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hc_int : IntervalIntegrable (fun v => φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v)
              volume (b j.val) (b (j.val + 1)) :=
            (continuous_const.mul hρ_cont).intervalIntegrable _ _
          rw [← intervalIntegral.integral_sub hc_int (hψ_cont.intervalIntegrable _ _)]
          have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
            (a := b j.val) (b := b (j.val + 1))
            (f := fun v => φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v - φ (bohrRawQAngleMap 1 v) * ρ v)
            (hbin_le j)
          refine habs_int.trans ?_
          have hpt : ∀ v ∈ Icc (b j.val) (b (j.val + 1)),
              |φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v - φ (bohrRawQAngleMap 1 v) * ρ v| ≤ ε * ρ v := by
            intro v hv
            have hv_pi : v ∈ Icc (0 : ℝ) Real.pi :=
              ⟨(H.symm (bp j.val)).2.1.trans hv.1, hv.2.trans (H.symm (bp (j.val + 1))).2.2⟩
            have hFv_lo : (j.val : ℝ) / (D : ℝ) ≤ F_raw v := by
              rw [← hFb j.val j.isLt.le]
              exact hF_strict.monotoneOn (H.symm (bp j.val)).2 hv_pi hv.1
            have hFv_hi : F_raw v ≤ ((j.val : ℝ) + 1) / (D : ℝ) := by
              have h1 := hFb (j.val + 1) j.isLt
              push_cast at h1; rw [← h1]
              exact hF_strict.monotoneOn hv_pi (H.symm (bp (j.val + 1))).2 hv.2
            have hdist : dist (midPt D j) (H ⟨v, hv_pi⟩) < η := by
              change |((j.val : ℝ) + 1 / 2) / (D : ℝ) - F_raw v| < η
              have habs : |((j.val : ℝ) + 1 / 2) / (D : ℝ) - F_raw v| ≤ (1 : ℝ) / (D : ℝ) := by
                rw [abs_le]
                have hhalf : (1 / 2 : ℝ) / (D : ℝ) ≤ (1 : ℝ) / (D : ℝ) := by gcongr; norm_num
                constructor
                · have h1 : ((j.val : ℝ) + 1 / 2) / (D : ℝ) - ((j.val : ℝ) + 1) / (D : ℝ) = -((1 / 2 : ℝ) / (D : ℝ)) := by ring
                  linarith
                · have h1 : ((j.val : ℝ) + 1 / 2) / (D : ℝ) - (j.val : ℝ) / (D : ℝ) = (1 / 2 : ℝ) / (D : ℝ) := by ring
                  linarith
              exact habs.trans_lt hstep_lt
            have hclose : |g (midPt D j) - g (H ⟨v, hv_pi⟩)| < ε := by
              simpa [Real.dist_eq] using hη_uc hdist
            have hg_eq : g (H ⟨v, hv_pi⟩) = φ (bohrRawQAngleMap 1 v) := by
              dsimp [g]; rw [H.symm_apply_apply]
            rw [hg_eq] at hclose
            have hfac : φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v - φ (bohrRawQAngleMap 1 v) * ρ v =
                (g (midPt D j) - φ (bohrRawQAngleMap 1 v)) * ρ v := by
              dsimp [g, u_grid]; ring
            rw [hfac, abs_mul, abs_of_nonneg (hρ_nn v)]
            exact mul_le_mul_of_nonneg_right hclose.le (hρ_nn v)
          have hint_le : (∫ v in b j.val..b (j.val + 1),
              |φ (bohrRawQAngleMap 1 (u_grid D j).1) * ρ v - φ (bohrRawQAngleMap 1 v) * ρ v|) ≤
              ∫ v in b j.val..b (j.val + 1), ε * ρ v := by
            refine intervalIntegral.integral_mono_on (hbin_le j) ?_
              ((continuous_const.mul hρ_cont).intervalIntegrable _ _) hpt
            exact (((continuous_const.mul hρ_cont).sub hψ_cont).abs).intervalIntegrable _ _
          exact hint_le.trans_eq (by rw [intervalIntegral.integral_const_mul, hbin_mass j])
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hDpos.ne']

private theorem bohr_cooling_draw_package_nonvacuous :
    let M₂ := selectedBohrCouplingScale (canonicalHeatQ 1) ^ 2 * bohrMehlerKernel 1 0 0 *
      Real.exp (2 * bohrMehlerLogPrice 1) ^ 2
    ∃ pkg : PublishedRMTCoolingDrawPackage 1 1 1 1 1 1 1 0 M₂ 1,
      (∀ D, 0 < D → ∀ w ∈ pkg.E_good D, pkg.O D w ≠ 0) ∧
      (∀ m, 0 < pkg.N_tick m ∧ 0 < pkg.δ_tick m ∧ (pkg.N_tick m : ℝ) * pkg.δ_tick m = 1) ∧
      Tendsto pkg.δ_tick atTop (𝓝 0) ∧
      Tendsto pkg.δ atTop (𝓝 0) := by
  dsimp only
  let q := canonicalHeatQ 1
  let a := bohrRawRadius 1
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ha_pos : 0 < a := (bohr_raw_radius_lt_wall zero_lt_one).1
  have h0_unit : |(0 : ℝ) / a| ≤ 1 := by simp
  have hK0_pos : 0 < bohrMehlerKernel 1 0 0 := bohr_mehler_kernel_pos zero_lt_one h0_unit h0_unit
  have hS_pos : 0 < selectedBohrCouplingScale q := by
    unfold selectedBohrCouplingScale
    have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
    have h1 : 0 < 1 - q := sub_pos.mpr hq1
    exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hlog (pow_pos h1 3)))
  let c0 : ℝ := Real.sqrt (selectedBohrCouplingScale q ^ 2 * bohrMehlerKernel 1 0 0)
  have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos hS_pos) hK0_pos)
  have hc0_sq : c0 ^ 2 = selectedBohrCouplingScale q ^ 2 * bohrMehlerKernel 1 0 0 :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) hK0_pos.le)
  obtain ⟨u_grid, hu_strict, hu_quad⟩ := canonical_q1_quantile_quadrature
  let z_fn (D : ℕ) (_ : Unit) (i : Fin D) : Icc (-a) a := bohrRawQAngleMap 1 (u_grid D i).1
  let F_mat (D : ℕ) : Matrix (Fin D) (Fin D) ℂ := fun j i =>
    (((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((j.val * i.val : ℕ) : ℝ) / (D : ℝ)))
  let O_fn (D : ℕ) (_ : Unit) : Matrix (Fin D) (Fin D) ℂ :=
    (c0 : ℂ) • bohrMehlerBaseMatrix 1 (fun i => (z_fn D () i).val) (fun _ => 0) (F_mat D)
  have hz_unit (D : ℕ) (i : Fin D) : |(z_fn D () i).val / a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
    exact abs_le.mpr (z_fn D () i).2
  have hO_norm (D : ℕ) : ‖O_fn D ()‖ ≤ c0 * Real.exp (2 * bohrMehlerLogPrice 1) := by
    by_cases hD : D = 0
    · subst hD
      have h0 : O_fn 0 () = 0 := by ext i; exact Fin.elim0 i
      rw [h0, norm_zero]; positivity
    · have hDpos : 0 < D := Nat.pos_of_ne_zero hD
      change ‖(c0 : ℂ) • bohrMehlerBaseMatrix 1 (fun i => (z_fn D () i).val) (fun _ => 0) (F_mat D)‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0_pos.le]
      have hschur := bohr_mehler_base_schur_bound zero_lt_one
        (fun i => (z_fn D () i).val) (fun _ => 0) (hz_unit D) (fun _ => h0_unit) (F_mat D)
      have hdft := dft_matrix_opNorm_le_one D hDpos
      calc c0 * ‖bohrMehlerBaseMatrix 1 (fun i => (z_fn D () i).val) (fun _ => 0) (F_mat D)‖
          ≤ c0 * (Real.exp (2 * bohrMehlerLogPrice 1) * ‖F_mat D‖) :=
            mul_le_mul_of_nonneg_left hschur hc0_pos.le
        _ ≤ c0 * (Real.exp (2 * bohrMehlerLogPrice 1) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdft (Real.exp_pos _).le) hc0_pos.le
        _ = c0 * Real.exp (2 * bohrMehlerLogPrice 1) := by ring
  have hO_ne (D : ℕ) (hD : 0 < D) : O_fn D () ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 ⟨0, hD⟩) ⟨0, hD⟩
    change (c0 : ℂ) * ((bohrMehlerRatio 1 (z_fn D () ⟨0, hD⟩).val (z_fn D () ⟨0, hD⟩).val 0 0 : ℂ) *
        ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((0 * 0 : ℕ) : ℝ) / (D : ℝ))))) = 0 at hent
    simp only [mul_zero, Nat.cast_zero, Complex.ofReal_zero, zero_div, Complex.exp_zero, mul_one,
      mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero] at hent
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hrat_pos : 0 < bohrMehlerRatio 1 (z_fn D () ⟨0, hD⟩).val (z_fn D () ⟨0, hD⟩).val 0 0 := by
      unfold bohrMehlerRatio
      exact Real.sqrt_pos.mpr (div_pos
        (bohr_mehler_kernel_pos zero_lt_one (hz_unit D ⟨0, hD⟩) (hz_unit D ⟨0, hD⟩)) hK0_pos)
    rcases hent with hc | hr | hs
    · exact hc0_pos.ne' hc
    · exact hrat_pos.ne' hr
    · exact (Real.sqrt_pos.mpr hDpos).ne' hs
  have hinv_tendsto : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let M₂ : ℝ := selectedBohrCouplingScale q ^ 2 * bohrMehlerKernel 1 0 0 *
    Real.exp (2 * bohrMehlerLogPrice 1) ^ 2
  let pkg : PublishedRMTCoolingDrawPackage 1 1 1 1 1 1 1 0 M₂ 1 :=
      { W := fun _ => Unit
        instMeas := fun _ => inferInstance
        μ := fun _ => Measure.dirac ()
        instProb := fun _ => inferInstance
        z := z_fn
        O := O_fn
        bad := fun _ _ => ∅
        prior := fun D _ _ => 1 / (D : ℝ)
        E_good := fun _ => Set.univ
        p_bad := fun _ => 0
        hgood_meas := fun _ => MeasurableSet.univ
        hgood_prob := fun _ => by simp
        hbad_tendsto := tendsto_const_nhds
        hsimple := fun D _ _ i _ l h => by
          unfold bohrSpectralEnergy at h
          dsimp only [z_fn, bohrRawQAngleMap] at h
          rw [one_mul, one_mul, mul_div_cancel_left₀ _ ha_pos.ne', mul_div_cancel_left₀ _ ha_pos.ne'] at h
          have hcos : Real.cos (u_grid D l).1 = Real.cos (u_grid D i).1 := by linarith
          have hu_eq : (u_grid D l).1 = (u_grid D i).1 :=
            Real.strictAntiOn_cos.injOn (u_grid D l).2 (u_grid D i).2 hcos
          exact (hu_strict D).injective hu_eq
        hcard := fun _ _ _ => by simp
        hprior_nn := fun _ _ _ => by positivity
        hprior_sum := fun D hD _ => by
          have hDpos : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
          simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hDpos]
        hprior_ub := fun _ _ _ _ => by simp
        hO_meas := fun D => by
          have hconst : (fun w : Unit => ‖O_fn D w‖) = fun _ => ‖O_fn D ()‖ := by
            funext ⟨⟩; rfl
          rw [hconst]; exact measurable_const
        hO_mom := fun D => by
          rw [lintegral_dirac]
          apply ENNReal.ofReal_le_ofReal
          have hsq_eq : (c0 * Real.exp (2 * bohrMehlerLogPrice 1)) ^ 2 = M₂ := by
            dsimp [M₂]; rw [mul_pow, hc0_sq]
          rw [← hsq_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hO_norm D) 2
        δ_tick := fun m => ((m : ℝ) + 2)⁻¹
        N_tick := fun m => m + 2
        hδ_tick_pos := fun m => by positivity
        hδ_tick_tendsto := hinv_tendsto
        hNδ_tick := fun m => by
          have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          push_cast; rw [mul_inv_cancel₀ hpos.ne']
        δ := fun D => ((D : ℝ) + 2)⁻¹
        N := fun D => D + 2
        hδ_pos := fun D => by positivity
        hδ_tendsto := hinv_tendsto
        hNδ := fun D => by
          have hpos : (0 : ℝ) < (D : ℝ) + 2 := by positivity
          push_cast; rw [mul_inv_cancel₀ hpos.ne']
        Φ_test := fun _ _ => 0
        hΦ_test := fun _ _ => by norm_num
        hWeak_good := fun φ ε hε => by
          filter_upwards [hu_quad φ ε hε] with D hD w _
          rcases w with ⟨⟩
          exact hD
        hr_row_l1_good := fun ε hε => by
          filter_upwards [eventually_ge_atTop 1] with D hD w _ i
          rcases w with ⟨⟩
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
          have hterm_zero (j : Fin D) :
              |bohrSimpleTransitionRate (fun k => bohrSpectralEnergy 1 1 (z_fn D () k).val) (O_fn D ()) 1 1 i j -
                ((D : ℝ)⁻¹) * bohrFixedQMehlerKernel 1 1 1 1 (z_fn D () i).val (z_fn D () j).val| = 0 := by
            have hnsq : Complex.normSq (O_fn D () j i) =
                ((D : ℝ)⁻¹) * (selectedBohrCouplingScale q ^ 2 *
                  bohrMehlerKernel 1 (z_fn D () i).val (z_fn D () j).val) := by
              change Complex.normSq ((c0 : ℂ) *
                ((bohrMehlerRatio 1 (z_fn D () j).val (z_fn D () i).val 0 0 : ℂ) *
                  ((((Real.sqrt (D : ℝ))⁻¹ : ℝ) : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I * (((j.val * i.val : ℕ) : ℝ) / (D : ℝ)))))) = _
              simp only [Complex.normSq_mul, Complex.normSq_ofReal]
              have hexp1 : Complex.normSq (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((((j.val * i.val : ℕ) : ℝ) : ℂ) / (((D : ℕ) : ℝ) : ℂ)))) = 1 := by
                rw [← Complex.ofReal_div, Complex.normSq_eq_norm_sq, Complex.norm_exp]
                have hre : (2 * (Real.pi : ℂ) * Complex.I *
                    ((((j.val * i.val : ℕ) : ℝ) / (D : ℝ) : ℝ) : ℂ)).re = 0 := by
                  simp [Complex.mul_re]
                rw [hre, Real.exp_zero, one_pow]
              rw [hexp1, mul_one]
              have hrat_sq : (bohrMehlerRatio 1 (z_fn D () j).val (z_fn D () i).val 0 0) ^ 2 =
                  bohrMehlerKernel 1 (z_fn D () j).val (z_fn D () i).val / bohrMehlerKernel 1 0 0 := by
                unfold bohrMehlerRatio
                exact Real.sq_sqrt (div_nonneg
                  (bohr_mehler_kernel_pos zero_lt_one (hz_unit D j) (hz_unit D i)).le hK0_pos.le)
              have hinv_D : (Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹ = (D : ℝ)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt hDpos.le]
              calc c0 * c0 *
                    (bohrMehlerRatio 1 (z_fn D () j).val (z_fn D () i).val 0 0 *
                      bohrMehlerRatio 1 (z_fn D () j).val (z_fn D () i).val 0 0 *
                      ((Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹))
                  = c0 ^ 2 * (bohrMehlerRatio 1 (z_fn D () j).val (z_fn D () i).val 0 0) ^ 2 *
                      ((Real.sqrt (D : ℝ))⁻¹ * (Real.sqrt (D : ℝ))⁻¹) := by ring
                _ = (selectedBohrCouplingScale q ^ 2 * bohrMehlerKernel 1 0 0) *
                      (bohrMehlerKernel 1 (z_fn D () j).val (z_fn D () i).val / bohrMehlerKernel 1 0 0) *
                      (D : ℝ)⁻¹ := by rw [hc0_sq, hrat_sq, hinv_D]
                _ = ((D : ℝ)⁻¹) * (selectedBohrCouplingScale q ^ 2 *
                      bohrMehlerKernel 1 (z_fn D () i).val (z_fn D () j).val) := by
                    rw [bohr_mehler_kernel_symm 1 (z_fn D () i).val (z_fn D () j).val]
                    field_simp [hK0_pos.ne']
            have hdiff : bohrSimpleTransitionRate (fun k => bohrSpectralEnergy 1 1 (z_fn D () k).val)
                  (O_fn D ()) 1 1 i j =
                ((D : ℝ)⁻¹) * bohrFixedQMehlerKernel 1 1 1 1 (z_fn D () i).val (z_fn D () j).val := by
              unfold bohrSimpleTransitionRate bohrFixedQMehlerKernel bohrSpectralEnergy
              dsimp only
              rw [hnsq]; dsimp only [q]; ring
            rw [hdiff, sub_self, abs_zero]
          simp only [hterm_zero, Finset.sum_const_zero]
          exact hε.le }
  refine ⟨pkg, fun D hD w _ => ?_, fun m => ⟨by dsimp [pkg]; omega, by positivity, ?_⟩, hinv_tendsto, hinv_tendsto⟩
  · rcases w with ⟨⟩; exact hO_ne D hD
  · have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    dsimp [pkg]; push_cast; rw [mul_inv_cancel₀ hpos.ne']

private theorem bohr_dark_plus_draw_package_nonvacuous :
    Nonempty (PublishedRMTDarkPlusDrawPackage (1 / 2) 1 1 1 1 1 1 0 1 1 0 2 0) := by
  refine ⟨?_⟩
  exact
      { E := fun D i => 1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1)
        B := fun _ => 0
        δ := fun _ => 0
        hδ := fun _ => ⟨le_rfl, zero_le_one⟩
        ξ := fun _ => 1
        hξ := fun _ => ⟨le_rfl, by norm_num⟩
        hE_nn := fun _ _ => by positivity
        bad_clip := fun _ => ∅
        hE_pos := fun _ _ _ _ _ => by positivity
        hE_simple := fun D _ i _ l h => by
          have hDpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
          have h1 : ((l.val : ℝ) + 1) / ((D : ℝ) + 1) = ((i.val : ℝ) + 1) / ((D : ℝ) + 1) := by linarith
          have h2 : (l.val : ℝ) + 1 = (i.val : ℝ) + 1 := (div_left_inj' hDpos.ne').mp h1
          exact Fin.ext (by exact_mod_cast (by linarith : (l.val : ℝ) = (i.val : ℝ)))
        hEp_inj := fun D hD i j h => by
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
          have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
          have hpe : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
          have hmono : StrictMono (plusBohrEnergy (fun k : Fin D => 1 + ((k.val : ℝ) + 1) / ((D : ℝ) + 1)) 1 1) := by
            intro a b hab
            have habR : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
            have hstep : ((a.val : ℝ) / (D : ℝ)) < ((b.val : ℝ) / (D : ℝ)) :=
              div_lt_div_of_pos_right habR hDpos
            have hdark : darkBohrEnergy (fun k : Fin D => 1 + ((k.val : ℝ) + 1) / ((D : ℝ) + 1)) a ≤
                darkBohrEnergy (fun k : Fin D => 1 + ((k.val : ℝ) + 1) / ((D : ℝ) + 1)) b := by
              unfold darkBohrEnergy
              split_ifs with ha hb hb
              · exact le_rfl
              · positivity
              · exfalso; exact ha (lt_trans hab hb)
              · have := div_lt_div_of_pos_right (by linarith : (a.val : ℝ) + 1 < (b.val : ℝ) + 1) hD1
                linarith
            unfold plusBohrEnergy
            nlinarith
          exact hmono.injective h
        hbad_card := fun _ => by simp
        hO := fun _ => by simp [selectedBohrCoupling]
        N := fun _ => 0
        hT := fun _ => by norm_num
        Φ_test := fun _ _ => 0
        hΦ_test := fun _ _ => by norm_num
        hΦ_lip := fun _ _ _ => by simp
        ν := volume.restrict (Set.Icc (1 : ℝ) 2)
        instFiniteNu := by
          refine ⟨?_⟩
          rw [Measure.restrict_apply_univ, Real.volume_Icc]
          norm_num
        hweak := fun f hf _ => by
          -- Riemann sum convergence for continuous f on [1, 2] via uniform continuity on compact [1, 2]
          have huc : UniformContinuousOn f (Set.Icc (1 : ℝ) 2) :=
            isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
          rw [Metric.tendsto_atTop]
          intro ε hε
          rw [Metric.uniformContinuousOn_iff] at huc
          obtain ⟨η, hη, hη_uc⟩ := huc (ε / 2) (by linarith)
          obtain ⟨N0, hN0⟩ := exists_nat_gt (max (2 / η) 1)
          refine ⟨N0, fun D hD => ?_⟩
          have hD_pos_nat : 0 < D := by
            have : (1 : ℝ) < (D : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN0 (by exact_mod_cast hD))
            exact_mod_cast (by linarith : (0 : ℝ) < (D : ℝ))
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
          have hstep_lt : (1 : ℝ) / (D : ℝ) < η := by
            have h1 : 2 / η < (D : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN0 (by exact_mod_cast hD))
            have h2 : 1 / η < (D : ℝ) := by
              have h12 : 1 / η < 2 / η := by rw [div_lt_div_iff_of_pos_right hη]; norm_num
              linarith
            rw [div_lt_iff₀ hDpos]
            exact (div_lt_iff₀ hη).mp h2 |>.trans_eq (mul_comm _ _)
          have hint_eq : (∫ x, f x ∂(volume.restrict (Set.Icc (1 : ℝ) 2))) = ∫ x in (1 : ℝ)..2, f x := by
            rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
              Measure.restrict_congr_set Ioc_ae_eq_Icc]
          rw [Real.dist_eq, hint_eq]
          -- Split ∫_1^2 f = ∑_{i < D} ∫_{1 + i/D}^{1 + (i+1)/D} f
          have hsplit : (∫ x in (1 : ℝ)..2, f x) =
              ∑ i : Fin D, ∫ x in (1 + (i.val : ℝ) / (D : ℝ))..(1 + ((i.val : ℝ) + 1) / (D : ℝ)), f x := by
            have hsum_fin : ∀ m : ℕ, (hm : m ≤ D) →
                (∫ x in (1 : ℝ)..(1 + (m : ℝ) / (D : ℝ)), f x) =
                ∑ i ∈ Finset.range m, ∫ x in (1 + (i : ℝ) / (D : ℝ))..(1 + ((i : ℝ) + 1) / (D : ℝ)), f x := by
              intro m
              induction m with
              | zero => intro _; simp
              | succ m ih =>
                intro hm
                rw [Finset.sum_range_succ, ← ih (by omega),
                  intervalIntegral.integral_add_adjacent_intervals
                    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
                congr 1; push_cast; ring
            have hfull := hsum_fin D le_rfl
            rw [div_self hDpos.ne', show (1 : ℝ) + 1 = 2 by norm_num] at hfull
            rw [hfull, ← Fin.sum_univ_eq_sum_range]
          have hsum_eq : ((D : ℝ)⁻¹) * ∑ i : Fin D, f (1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1)) =
              ∑ i : Fin D, ∫ _x in (1 + (i.val : ℝ) / (D : ℝ))..(1 + ((i.val : ℝ) + 1) / (D : ℝ)),
                f (1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [intervalIntegral.integral_const, smul_eq_mul]
            have hlen : 1 + ((i.val : ℝ) + 1) / (D : ℝ) - (1 + (i.val : ℝ) / (D : ℝ)) = (D : ℝ)⁻¹ := by
              field_simp [hDpos.ne']; ring
            rw [hlen]
          rw [hsum_eq, hsplit, ← Finset.sum_sub_distrib]
          calc |∑ i : Fin D, ((∫ _x in (1 + (i.val : ℝ) / (D : ℝ))..(1 + ((i.val : ℝ) + 1) / (D : ℝ)),
                  f (1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1))) -
                (∫ x in (1 + (i.val : ℝ) / (D : ℝ))..(1 + ((i.val : ℝ) + 1) / (D : ℝ)), f x))|
              ≤ ∑ i : Fin D, |(∫ _x in (1 + (i.val : ℝ) / (D : ℝ))..(1 + ((i.val : ℝ) + 1) / (D : ℝ)),
                  f (1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1))) -
                (∫ x in (1 + (i.val : ℝ) / (D : ℝ))..(1 + ((i.val : ℝ) + 1) / (D : ℝ)), f x)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin D, (ε / 2) * (D : ℝ)⁻¹ := by
                refine Finset.sum_le_sum fun i _ => ?_
                have ha_le : 1 + (i.val : ℝ) / (D : ℝ) ≤ 1 + ((i.val : ℝ) + 1) / (D : ℝ) := by
                  gcongr; linarith
                rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
                have hpt_le : ∀ x ∈ Set.Icc (1 + (i.val : ℝ) / (D : ℝ)) (1 + ((i.val : ℝ) + 1) / (D : ℝ)),
                    ‖f (1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1)) - f x‖ ≤ ε / 2 := by
                  intro x hx
                  have hxi : 1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1) ∈ Set.Icc (1 : ℝ) 2 := by
                    have hi_le : (i.val : ℝ) + 1 ≤ (D : ℝ) + 1 := by
                      have : i.val < D := i.isLt; exact_mod_cast (by omega : i.val + 1 ≤ D + 1)
                    have hnn : (0 : ℝ) ≤ ((i.val : ℝ) + 1) / ((D : ℝ) + 1) := by positivity
                    exact ⟨by linarith, by
                      have := (div_le_one (by positivity : (0 : ℝ) < (D : ℝ) + 1)).mpr hi_le
                      linarith⟩
                  have hx_mem : x ∈ Set.Icc (1 : ℝ) 2 := by
                    have hi_le : (i.val : ℝ) + 1 ≤ (D : ℝ) := by
                      have : i.val + 1 ≤ D := i.isLt; exact_mod_cast this
                    exact ⟨by linarith [hx.1, div_nonneg (Nat.cast_nonneg i.val) hDpos.le], by
                      have := (div_le_one hDpos).mpr hi_le
                      linarith [hx.2]⟩
                  have hdist_x : dist (1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1)) x < η := by
                    rw [Real.dist_eq]
                    have hlo : 1 + (i.val : ℝ) / (D : ℝ) ≤ 1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1) := by
                      have hi_le : (i.val : ℝ) ≤ (D : ℝ) := by exact_mod_cast i.isLt.le
                      rw [add_le_add_iff_left, div_le_div_iff₀ hDpos (by positivity)]
                      nlinarith
                    have hhi : 1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1) ≤ 1 + ((i.val : ℝ) + 1) / (D : ℝ) := by
                      rw [add_le_add_iff_left]
                      exact div_le_div_of_nonneg_left (by positivity) hDpos (by linarith)
                    have habs : |(1 + ((i.val : ℝ) + 1) / ((D : ℝ) + 1)) - x| ≤ (1 : ℝ) / (D : ℝ) := by
                      have hdiff : (1 + ((i.val : ℝ) + 1) / (D : ℝ)) - (1 + (i.val : ℝ) / (D : ℝ)) = 1 / (D : ℝ) := by
                        field_simp [hDpos.ne']; ring
                      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
                    exact habs.trans_lt hstep_lt
                  exact (Real.dist_eq _ _ ▸ hη_uc _ hxi _ hx_mem hdist_x).le
                have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
                  (a := 1 + (i.val : ℝ) / (D : ℝ)) (b := 1 + ((i.val : ℝ) + 1) / (D : ℝ))
                  (C := ε / 2) fun x hx => hpt_le x (by
                    rw [Set.uIoc_of_le ha_le] at hx; exact ⟨hx.1.le, hx.2⟩)
                have hlen : |1 + ((i.val : ℝ) + 1) / (D : ℝ) - (1 + (i.val : ℝ) / (D : ℝ))| = (D : ℝ)⁻¹ := by
                  have h1 : 1 + ((i.val : ℝ) + 1) / (D : ℝ) - (1 + (i.val : ℝ) / (D : ℝ)) = (D : ℝ)⁻¹ := by
                    field_simp [hDpos.ne']; ring
                  rw [h1, abs_of_pos (inv_pos.mpr hDpos)]
                rw [Real.norm_eq_abs, hlen] at hnorm
                exact hnorm
            _ = ε / 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hDpos.ne']
            _ < ε := by linarith
        ha_atom := by simp
        hb_atom := by simp
        hm_pos := by
          have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc (0 : ℝ) 2 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
          have heq : (∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun t => Real.exp (-(1 * max t 0))) x
                ∂(volume.restrict (Set.Icc (1 : ℝ) 2))) =
              ∫ x in Set.Icc (1 : ℝ) 2, Real.exp (-x) := by
            refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
            rw [Set.indicator_of_mem (hsub hx), max_eq_left (by linarith [hx.1]), one_mul]
          rw [heq]
          have hlb : (∫ _x in Set.Icc (1 : ℝ) 2, Real.exp (-2)) ≤
              ∫ x in Set.Icc (1 : ℝ) 2, Real.exp (-x) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp))
              (Real.continuous_exp.comp continuous_neg).continuousOn.integrableOn_Icc
              measurableSet_Icc (fun x hx => Real.exp_le_exp.mpr (by linarith [hx.2]))
          have hconst : (∫ _x in Set.Icc (1 : ℝ) 2, Real.exp (-2)) = Real.exp (-2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
            norm_num
          linarith [Real.exp_pos (-2)] }

/-- Non-trivial canonical-measure inhabitation witness for `PublishedRMTCoolingDrawPackage`
(pinned literally to `bohrRawQProbabilityMeasure 1` via CDF-quantile spectral points, with
strictly nonzero `bohrMehlerBaseMatrix`-weighted unitary-DFT coupling matrices `O D w ≠ 0` on
`E_good D = univ`, exact zero row-`ℓ¹` error against `(1/D) K_q`, vanishing discrete tick sequences
`δ_tick m = 1 / (m + 2) → 0⁺` with `N_tick m * δ_tick m = 1` and `δ D = 1 / (D + 2) → 0⁺`, and
injective physical energies `bohrSpectralEnergy 1 1 ∘ z`) and `PublishedRMTDarkPlusDrawPackage`. -/
theorem bohr_rmt_draw_packages_nonvacuous :
    (let M₂ := selectedBohrCouplingScale (canonicalHeatQ 1) ^ 2 * bohrMehlerKernel 1 0 0 *
        Real.exp (2 * bohrMehlerLogPrice 1) ^ 2
      ∃ pkg : PublishedRMTCoolingDrawPackage 1 1 1 1 1 1 1 0 M₂ 1,
        (∀ D, 0 < D → ∀ w ∈ pkg.E_good D, pkg.O D w ≠ 0) ∧
        (∀ m, 0 < pkg.N_tick m ∧ 0 < pkg.δ_tick m ∧ (pkg.N_tick m : ℝ) * pkg.δ_tick m = 1) ∧
        Tendsto pkg.δ_tick atTop (𝓝 0) ∧
        Tendsto pkg.δ atTop (𝓝 0)) ∧
    Nonempty (PublishedRMTDarkPlusDrawPackage (1 / 2) 1 1 1 1 1 1 0 1 1 0 2 0) :=
  ⟨bohr_cooling_draw_package_nonvacuous, bohr_dark_plus_draw_package_nonvacuous⟩

end BohrCoolingRMTReturn

/-! ============================================================================
    SECTION 4: `prop:instance` (iii) EXACT CQ CLASSICAL-HEADER `{H, S, T, CX}`
    COMPILER `(G_prog, a_prog)` AND PHYSICAL-OPERATION BUDGET COMPOSITION
    ============================================================================ -/

section CQHeaderCompilerReturn

open SixBirdsBH.Prediction
open SixBirdsBH.Closure.Approximate.NativeLaw
open SixBirdsBH.Closure.Approximate.SelectedEntropy127
open SixBirdsBH.Closure.Approximate.PolarReceiverAlignment
open SixBirdsBH.Closure.Approximate.PolarReceiverChannel
open SixBirdsBH.Closure.Approximate.PolarReceiverMetric
open SixBirdsBH.Closure.Approximate.PolarReceiverCalibration
open SixBirdsBH.Closure.Approximate.PolarReceiverNativeSynth

/-- Strict `{H, S, T, CX}` compilation of every `PlacedGate W` into `NativeLetter W`
(expanding `sdg = S³`, `x = H S² H`, `z = S²`, `tdg = S³ T`). -/
def placedGateToNative {W : Type*} : PlacedGate W → List (NativeLetter W)
  | .single .h q => [.single .h q]
  | .single .s q => [.single .s q]
  | .single .sdg q => [.single .s q, .single .s q, .single .s q]
  | .single .x q => [.single .h q, .single .s q, .single .s q, .single .h q]
  | .single .z q => [.single .s q, .single .s q]
  | .single .t q => [.single .t q]
  | .single .tdg q => [.single .s q, .single .s q, .single .s q, .single .t q]
  | .cx p => [.cx p]

/-- Exact 4-gate strict `{H, S, T, CX}` `X` word `H S² H`. -/
def nativeXWord {W : Type*} (q : W) : List (NativeLetter W) :=
  placedGateToNative (.single .x q)

/-- Exact 28-gate strict `{H, S, T, CX}` Toffoli (`CCX`) word obtained by expanding `bohrToffoliWord`. -/
def nativeToffoliWord {W : Type} (c₁ c₂ t : W)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : List (NativeLetter W) :=
  (bohrToffoliWord c₁ c₂ t h12 h1t h2t).flatMap placedGateToNative

/-- Exact 12-gate strict `{H, S, T, CX}` controlled-Hadamard word `S H T · CX · T† H S†`. -/
def controlledHWord {W : Type} (ctrl tgt : W) (hct : ctrl ≠ tgt) : List (NativeLetter W) :=
  [.single .s tgt, .single .s tgt, .single .s tgt, .single .h tgt,
   .single .s tgt, .single .s tgt, .single .s tgt, .single .t tgt,
   .cx ⟨(ctrl, tgt), hct⟩,
   .single .t tgt, .single .h tgt, .single .s tgt]

/-- Exact 8-gate strict `{H, S, T, CX}` controlled-`S` word `(T ⊗ T) · CX · (I ⊗ T†) · CX`. -/
def controlledSWord {W : Type} (ctrl tgt : W) (hct : ctrl ≠ tgt) : List (NativeLetter W) :=
  [.cx ⟨(ctrl, tgt), hct⟩,
   .single .s tgt, .single .s tgt, .single .s tgt, .single .t tgt,
   .cx ⟨(ctrl, tgt), hct⟩,
   .single .t ctrl, .single .t tgt]

/-- Exact 57-gate strict `{H, S, T, CX}` controlled-`T` word using one clean ancilla `anc`:
`CCX(ctrl, tgt, anc) · T(anc) · CCX(ctrl, tgt, anc)`. -/
def controlledTWord {W : Type} (ctrl tgt anc : W)
    (hct : ctrl ≠ tgt) (hca : ctrl ≠ anc) (hta : tgt ≠ anc) : List (NativeLetter W) :=
  nativeToffoliWord ctrl tgt anc hct hca hta ++ [.single .t anc] ++
    nativeToffoliWord ctrl tgt anc hct hca hta

/-- Exact 28-gate strict `{H, S, T, CX}` controlled-`CX` (`CCX`) word. -/
def controlledCXWord {W : Type} (ctrl c t : W)
    (hcc : ctrl ≠ c) (hct : ctrl ≠ t) (hct2 : c ≠ t) : List (NativeLetter W) :=
  nativeToffoliWord ctrl c t hcc hct hct2

private theorem oneGate_s_cube :
    OneGate.s.matrix * OneGate.s.matrix * OneGate.s.matrix = OneGate.sdg.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem oneGate_s_sq :
    OneGate.s.matrix * OneGate.s.matrix = OneGate.z.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, zMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem oneGate_h_s_sq_h :
    OneGate.h.matrix * OneGate.s.matrix * OneGate.s.matrix * OneGate.h.matrix = OneGate.x.matrix := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have h2 : hadamardCoefficient ^ 2 * 2 = 1 := by linear_combination 2 * hh
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, xMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (ring_nf; simp only [Complex.I_sq]; ring_nf; try exact h2)

private theorem oneGate_t_s_cube :
    OneGate.t.matrix * OneGate.s.matrix * OneGate.s.matrix * OneGate.s.matrix = OneGate.tdg.matrix := by
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OneGate.matrix, SingleClifford.matrix, tMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hadamardCoefficient_star]
  ring_nf; simp only [hi3, hi4]; ring

private theorem placedGateToNative_matrix {W : Type} [Fintype W] [DecidableEq W]
    (g : PlacedGate W) :
    nativeListMatrix (placedGateToNative g) = g.matrix := by
  have h1 (q : W) (a : NativeSingle) :
      nativeListMatrix [.single a q] = singleLift q a.toOne.matrix := by
    simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, PlacedGate.matrix]
  cases g with
  | cx p =>
    simp [placedGateToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced]
  | single gate q =>
    cases gate with
    | h => simpa [placedGateToNative, PlacedGate.matrix] using h1 q .h
    | s => simpa [placedGateToNative, PlacedGate.matrix] using h1 q .s
    | t => simpa [placedGateToNative, PlacedGate.matrix] using h1 q .t
    | sdg =>
      simp only [placedGateToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, ← singleLift_oneGate, ← map_mul]
      rw [oneGate_s_cube]
    | z =>
      simp only [placedGateToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, ← singleLift_oneGate, ← map_mul]
      rw [oneGate_s_sq]
    | x =>
      simp only [placedGateToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, ← singleLift_oneGate, ← map_mul]
      rw [oneGate_h_s_sq_h]
    | tdg =>
      simp only [placedGateToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, ← singleLift_oneGate, ← map_mul]
      rw [oneGate_t_s_cube]

private theorem flatMap_placedGateToNative_matrix {W : Type} [Fintype W] [DecidableEq W]
    (w : List (PlacedGate W)) :
    nativeListMatrix (w.flatMap placedGateToNative) = placedWordMatrix w := by
  induction w with
  | nil => simp [nativeListMatrix, placedWordMatrix]
  | cons g tl ih =>
    rw [List.flatMap_cons, native_list_append, ih, placedGateToNative_matrix, placedWordMatrix]

private theorem singleLift_eval_local {W : Type*} [Fintype W] [DecidableEq W]
    (q : W) (U : CMatrix Qubit Qubit) (f g : Basis W) :
    singleLift q U f g = if ∀ w, w ≠ q → f w = g w then U (f q) (g q) else 0 := by
  change relocate (wireBasisEquiv (singleSplit q))
    (tensorOnSum (relocate unitBasisEquiv.symm U) 1) f g = _
  unfold tensorOnSum
  simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
    wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Equiv.symm_symm]
  have hEq :
      ((fun u : {u : W // u ≠ q} => f u.val) = (fun u : {u : W // u ≠ q} => g u.val)) ↔
        (∀ u, u ≠ q → f u = g u) :=
    ⟨fun h u hu => congrFun h ⟨u, hu⟩, fun h => funext fun u => h u.val u.property⟩
  by_cases h : ∀ u, u ≠ q → f u = g u
  · rw [if_pos h, if_pos (hEq.mpr h), mul_one]
  · rw [if_neg h, if_neg (fun he => h (hEq.mp he)), mul_zero]

private theorem cx_eval_local {W : Type*} [Fintype W] [DecidableEq W]
    (c t : W) (hct : c ≠ t) (f g : Basis W) :
    (NativeLetter.cx ⟨(c, t), hct⟩).matrix f g =
      if f = Function.update g t (g t + g c) then 1 else 0 := by
  change (CliffordGate.cx c t hct).matrix f g = _
  unfold CliffordGate.matrix tensorOnSum cxWireMatrix cxMatrix
  simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
    wireBasisEquiv, sumBasisEquiv, twoBasisEquiv, pairSplit,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ↓reduceIte, Equiv.symm_symm]
  by_cases hfg : f = Function.update g t (g t + g c)
  · subst hfg
    have hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => Function.update g t (g t + g c) u.val) =
        (fun u : {u : W // u ≠ c ∧ u ≠ t} => g u.val) :=
      funext fun u => Function.update_of_ne u.property.2 _ _
    rw [if_pos rfl, if_pos hpair, mul_one, Function.update_of_ne hct, Function.update_self]
    generalize hgc : g c = bc; generalize hgt : g t = bt
    fin_cases bc <;> fin_cases bt <;> simp
  · rw [if_neg hfg]
    by_cases hpair : (fun u : {u : W // u ≠ c ∧ u ≠ t} => f u.val) =
        (fun u : {u : W // u ≠ c ∧ u ≠ t} => g u.val)
    · rw [if_pos hpair, mul_one]
      have hne : ¬ (f c = g c ∧ f t = g t + g c) := by
        rintro ⟨hc, ht⟩
        apply hfg; funext u
        by_cases hut : u = t
        · subst hut; simpa using ht
        · rw [Function.update_of_ne hut]
          by_cases huc : u = c
          · subst huc; exact hc
          · exact congrFun hpair ⟨u, huc, hut⟩
      generalize hfc : f c = bfc at hne ⊢
      generalize hft : f t = bft at hne ⊢
      generalize hgc : g c = bgc at hne ⊢
      generalize hgt : g t = bgt at hne ⊢
      fin_cases bfc <;> fin_cases bft <;> fin_cases bgc <;> fin_cases bgt <;> simp_all
    · rw [if_neg hpair, mul_zero]

/-- Exact basis matrix and length (`4`) of `nativeXWord q`. -/
theorem native_x_word_matrix {W : Type} [Fintype W] [DecidableEq W]
    (q : W) (f g : Basis W) :
    (nativeXWord q).length = 4 ∧
    nativeListMatrix (nativeXWord q) f g = if f = Function.update g q (g q + 1) then 1 else 0 := by
  refine ⟨rfl, ?_⟩
  unfold nativeXWord
  rw [placedGateToNative_matrix]
  change singleLift q OneGate.x.matrix f g = _
  rw [singleLift_eval_local]
  by_cases hfg : f = Function.update g q (g q + 1)
  · subst hfg
    rw [if_pos (fun w hw => Function.update_of_ne hw _ _), if_pos rfl, Function.update_self]
    generalize hgq : g q = bq; fin_cases bq <;> simp [OneGate.matrix, xMatrix]
  · rw [if_neg hfg]
    by_cases hrest : ∀ w, w ≠ q → f w = g w
    · rw [if_pos hrest]
      have hne : f q ≠ g q + 1 := fun hq => hfg (funext fun w => by
        by_cases hw : w = q
        · subst hw; simpa using hq
        · rw [Function.update_of_ne hw]; exact hrest w hw)
      generalize hfq : f q = bfq at hne ⊢
      generalize hgq : g q = bgq at hne ⊢
      fin_cases bfq <;> fin_cases bgq <;> simp_all [OneGate.matrix, xMatrix]
    · rw [if_neg hrest]

/-- Exact basis matrix and length (`28`) of the strict `{H, S, T, CX}` Toffoli word `nativeToffoliWord`. -/
theorem native_toffoli_word_matrix {W : Type} [Fintype W] [DecidableEq W]
    (c₁ c₂ t : W) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (f g : Basis W) :
    (nativeToffoliWord c₁ c₂ t h12 h1t h2t).length = 28 ∧
    nativeListMatrix (nativeToffoliWord c₁ c₂ t h12 h1t h2t) f g =
      if f = Function.update g t (g t + g c₁ * g c₂) then 1 else 0 := by
  refine ⟨rfl, ?_⟩
  unfold nativeToffoliWord
  rw [flatMap_placedGateToNative_matrix]
  exact bohr_toffoli_word_matrix c₁ c₂ t h12 h1t h2t f g

/-- Exact basis matrix and length (`12`) of `controlledHWord ctrl tgt hct`:
acts as identity when `g ctrl = 0` and as Hadamard on `tgt` when `g ctrl = 1`. -/
theorem controlled_h_word_matrix {W : Type} [Fintype W] [DecidableEq W]
    (ctrl tgt : W) (hct : ctrl ≠ tgt) (f g : Basis W) :
    (controlledHWord ctrl tgt hct).length = 12 ∧
    nativeListMatrix (controlledHWord ctrl tgt hct) f g =
      if ∀ w, w ≠ tgt → f w = g w then
        (if g ctrl = 0 then (if f tgt = g tgt then 1 else 0) else OneGate.h.matrix (f tgt) (g tgt))
      else 0 := by
  refine ⟨rfl, ?_⟩
  let A : CMatrix Qubit Qubit := OneGate.s.matrix * OneGate.h.matrix * OneGate.t.matrix
  let B : CMatrix Qubit Qubit := OneGate.tdg.matrix * OneGate.h.matrix * OneGate.sdg.matrix
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  have hconj : (starRingEnd ℂ) hadamardCoefficient = hadamardCoefficient := hadamardCoefficient_star
  have hAB_id : A * B = 1 := by
    have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
      simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
    have h2' : hadamardCoefficient ^ 2 = (1 / 2 : ℂ) := by linear_combination hh
    have h4' : hadamardCoefficient ^ 4 = (1 / 4 : ℂ) := by
      linear_combination (hadamardCoefficient ^ 2 + 1 / 2) * h2'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, OneGate.matrix, SingleClifford.matrix, tMatrix, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, hconj]
    all_goals ring_nf
    all_goals try simp only [hi3, hi4, Complex.I_sq]
    all_goals try ring_nf
    all_goals simp only [h2', h4']
    all_goals ring
  have hAXB : A * OneGate.x.matrix * B = OneGate.h.matrix := by
    have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
      simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
    have h2 : hadamardCoefficient ^ 2 * 2 = 1 := by linear_combination 2 * hh
    have h3 : hadamardCoefficient ^ 3 * 2 = hadamardCoefficient := by linear_combination hadamardCoefficient * h2
    have h5 : hadamardCoefficient ^ 5 * 4 = hadamardCoefficient := by
      linear_combination (hadamardCoefficient ^ 3 * 2 + hadamardCoefficient) * h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, OneGate.matrix, SingleClifford.matrix, tMatrix, xMatrix, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, hconj]
    all_goals ring_nf
    all_goals try simp only [Complex.I_sq]
    all_goals try ring_nf
    all_goals first | linear_combination h5 | linear_combination -h5 |
      linear_combination h3 | linear_combination -h3
  have hsplit : nativeListMatrix (controlledHWord ctrl tgt hct) =
      singleLift tgt A * (NativeLetter.cx ⟨(ctrl, tgt), hct⟩).matrix * singleLift tgt B := by
    have hdef : controlledHWord ctrl tgt hct =
        (placedGateToNative (.single .sdg tgt) ++ [.single .h tgt] ++ placedGateToNative (.single .tdg tgt)) ++
        [.cx ⟨(ctrl, tgt), hct⟩] ++ [.single .t tgt, .single .h tgt, .single .s tgt] := rfl
    rw [hdef, native_list_append, native_list_append, native_list_append, native_list_append]
    rw [placedGateToNative_matrix, placedGateToNative_matrix]
    have hcx : nativeListMatrix [.cx ⟨(ctrl, tgt), hct⟩] = (NativeLetter.cx ⟨(ctrl, tgt), hct⟩).matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
    have hright : nativeListMatrix [.single .t tgt, .single .h tgt, .single .s tgt] = singleLift tgt A := by
      simp only [A, nativeListMatrix, List.map_cons, List.map_nil, placedWordMatrix, Matrix.one_mul,
        NativeLetter.toPlaced, NativeSingle.toOne, PlacedGate.matrix, ← singleLift_oneGate, ← map_mul]
    have hmid : nativeListMatrix [.single .h tgt] = singleLift tgt OneGate.h.matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, ← singleLift_oneGate]
    rw [hcx, hright, hmid]
    simp only [PlacedGate.matrix, ← singleLift_oneGate, ← map_mul, ← Matrix.mul_assoc, B]
  rw [hsplit, Matrix.mul_assoc, Matrix.mul_apply]
  have hmid_eval (k : Basis W) :
      ((NativeLetter.cx ⟨(ctrl, tgt), hct⟩).matrix * singleLift tgt B) k g =
        if ∀ w, w ≠ tgt → k w = g w then
          (if g ctrl = 0 then B (k tgt) (g tgt) else (OneGate.x.matrix * B) (k tgt) (g tgt))
        else 0 := by
    rw [Matrix.mul_apply]
    let m : Basis W := Function.update k tgt (k tgt + k ctrl)
    rw [Finset.sum_eq_single m]
    · have hm_eq : k = Function.update m tgt (m tgt + m ctrl) := by
        funext w
        by_cases hw : w = tgt
        · subst w
          simp only [m, Function.update_self, Function.update_of_ne hct]
          generalize hkt : k tgt = bt; generalize hkc : k ctrl = bc
          fin_cases bt <;> fin_cases bc <;> rfl
        · simp [m, hw]
      rw [cx_eval_local, if_pos hm_eq, one_mul, singleLift_eval_local]
      have hrest_iff : (∀ w, w ≠ tgt → m w = g w) ↔ (∀ w, w ≠ tgt → k w = g w) := by
        constructor <;> intro h w hw
        · simpa [m, hw] using h w hw
        · simpa [m, hw] using h w hw
      by_cases hrest : ∀ w, w ≠ tgt → k w = g w
      · rw [if_pos (hrest_iff.mpr hrest), if_pos hrest]
        have hkctrl : k ctrl = g ctrl := hrest ctrl hct
        have hmt : m tgt = k tgt + g ctrl := by simp [m, hkctrl]
        rw [hmt]
        generalize hgc : g ctrl = bc; generalize hkt : k tgt = bkt; generalize hgt : g tgt = bgt
        fin_cases bc <;> fin_cases bkt <;> fin_cases bgt <;>
          simp [OneGate.matrix, xMatrix, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [if_neg (fun h => hrest (hrest_iff.mp h)), if_neg hrest]
    · intro l _ hlm
      rw [cx_eval_local]
      have hne : k ≠ Function.update l tgt (l tgt + l ctrl) := by
        intro heq; apply hlm; funext w
        by_cases hw : w = tgt
        · subst w
          have h1 := congrFun heq tgt; have h2 := congrFun heq ctrl
          simp only [Function.update_self, Function.update_of_ne hct] at h1 h2
          simp only [m, Function.update_self, h1, h2]
          generalize hlt : l tgt = bt; generalize hlc : l ctrl = bc
          fin_cases bt <;> fin_cases bc <;> rfl
        · have h1 := congrFun heq w; rw [Function.update_of_ne hw] at h1
          simp [m, hw, h1]
      rw [if_neg hne, zero_mul]
    · simp
  simp_rw [hmid_eval, singleLift_eval_local]
  by_cases hrest : ∀ w, w ≠ tgt → f w = g w
  · rw [if_pos hrest]
    let k0 : Basis W := Function.update g tgt 0
    let k1 : Basis W := Function.update g tgt 1
    have hsupp : ∀ k : Basis W, k ≠ k0 → k ≠ k1 →
        (if ∀ w, w ≠ tgt → f w = k w then A (f tgt) (k tgt) else 0) *
          (if ∀ w, w ≠ tgt → k w = g w then
            (if g ctrl = 0 then B (k tgt) (g tgt) else (OneGate.x.matrix * B) (k tgt) (g tgt))
          else 0) = 0 := by
      intro k hk0 hk1
      have hnot : ¬ (∀ w, w ≠ tgt → k w = g w) := by
        intro hkg
        have hbt : k tgt = 0 ∨ k tgt = 1 := by generalize k tgt = b; fin_cases b <;> simp
        rcases hbt with h0 | h1
        · apply hk0; funext w; by_cases hw : w = tgt
          · subst w; simpa [k0] using h0
          · simp [k0, hw, hkg w hw]
        · apply hk1; funext w; by_cases hw : w = tgt
          · subst w; simpa [k1] using h1
          · simp [k1, hw, hkg w hw]
      rw [if_neg hnot, mul_zero]
    have hsum2 : (∑ k : Basis W,
        (if ∀ w, w ≠ tgt → f w = k w then A (f tgt) (k tgt) else 0) *
          (if ∀ w, w ≠ tgt → k w = g w then
            (if g ctrl = 0 then B (k tgt) (g tgt) else (OneGate.x.matrix * B) (k tgt) (g tgt))
          else 0)) =
      A (f tgt) 0 * (if g ctrl = 0 then B 0 (g tgt) else (OneGate.x.matrix * B) 0 (g tgt)) +
      A (f tgt) 1 * (if g ctrl = 0 then B 1 (g tgt) else (OneGate.x.matrix * B) 1 (g tgt)) := by
      have hne01 : k0 ≠ k1 := fun h => by
        have := congrFun h tgt; simp [k0, k1] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Basis W)))]
      · rw [Finset.sum_pair hne01]
        have hf0 : ∀ w, w ≠ tgt → f w = k0 w := fun w hw => by simp [k0, hw, hrest w hw]
        have hg0 : ∀ w, w ≠ tgt → k0 w = g w := fun w hw => by simp [k0, hw]
        have hf1 : ∀ w, w ≠ tgt → f w = k1 w := fun w hw => by simp [k1, hw, hrest w hw]
        have hg1 : ∀ w, w ≠ tgt → k1 w = g w := fun w hw => by simp [k1, hw]
        simp only [if_pos hf0, if_pos hg0, if_pos hf1, if_pos hg1, k0, k1, Function.update_self]
      · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsupp k hk.1 hk.2
    rw [hsum2]
    by_cases hgc : g ctrl = 0
    · rw [if_pos hgc, if_pos hgc, if_pos hgc]
      have hmul : A (f tgt) 0 * B 0 (g tgt) + A (f tgt) 1 * B 1 (g tgt) = (A * B) (f tgt) (g tgt) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, hAB_id, Matrix.one_apply]
    · rw [if_neg hgc, if_neg hgc, if_neg hgc]
      have hmul : A (f tgt) 0 * (OneGate.x.matrix * B) 0 (g tgt) +
          A (f tgt) 1 * (OneGate.x.matrix * B) 1 (g tgt) =
          (A * OneGate.x.matrix * B) (f tgt) (g tgt) := by
        rw [Matrix.mul_assoc]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul, hAXB]
  · rw [if_neg hrest]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : ∀ w, w ≠ tgt → f w = k w
    · have h2 : ¬ (∀ w, w ≠ tgt → k w = g w) := fun h2 => hrest fun w hw => (h1 w hw).trans (h2 w hw)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- Exact basis matrix and length (`8`) of `controlledSWord ctrl tgt hct`:
diagonal phase `i` iff `g ctrl = 1 ∧ g tgt = 1`, else `1`. -/
theorem controlled_s_word_matrix {W : Type} [Fintype W] [DecidableEq W]
    (ctrl tgt : W) (hct : ctrl ≠ tgt) (f g : Basis W) :
    (controlledSWord ctrl tgt hct).length = 8 ∧
    nativeListMatrix (controlledSWord ctrl tgt hct) f g =
      if f = g then (if g ctrl = 1 ∧ g tgt = 1 then Complex.I else 1) else 0 := by
  refine ⟨rfl, ?_⟩
  have hdef : controlledSWord ctrl tgt hct =
      [.cx ⟨(ctrl, tgt), hct⟩] ++ placedGateToNative (.single .tdg tgt) ++
      [.cx ⟨(ctrl, tgt), hct⟩] ++ [.single .t ctrl] ++ [.single .t tgt] := rfl
  rw [hdef, native_list_append, native_list_append, native_list_append, native_list_append,
    placedGateToNative_matrix]
  have hcx : nativeListMatrix [.cx ⟨(ctrl, tgt), hct⟩] = (NativeLetter.cx ⟨(ctrl, tgt), hct⟩).matrix := by
    simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
  have ht_eval (q : W) (a b : Basis W) :
      nativeListMatrix [.single .t q] a b = if a = b then OneGate.t.matrix (b q) (b q) else 0 := by
    have h1 : nativeListMatrix [.single .t q] = singleLift q OneGate.t.matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix, ← singleLift_oneGate]
    rw [h1, singleLift_eval_local]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      by_cases hrest : ∀ w, w ≠ q → a w = b w
      · rw [if_pos hrest]
        have hne : a q ≠ b q := fun hq => hab (funext fun w => if hw : w = q then hw ▸ hq else hrest w hw)
        generalize haq : a q = baq at hne ⊢; generalize hbq : b q = bbq at hne ⊢
        fin_cases baq <;> fin_cases bbq <;> simp_all [OneGate.matrix, tMatrix]
      · rw [if_neg hrest]
  have htdg_eval (a b : Basis W) :
      (PlacedGate.single .tdg tgt).matrix a b = if a = b then OneGate.tdg.matrix (b tgt) (b tgt) else 0 := by
    change singleLift tgt OneGate.tdg.matrix a b = _
    rw [singleLift_eval_local]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      by_cases hrest : ∀ w, w ≠ tgt → a w = b w
      · rw [if_pos hrest]
        have hne : a tgt ≠ b tgt := fun hq => hab (funext fun w => if hw : w = tgt then hw ▸ hq else hrest w hw)
        generalize haq : a tgt = baq at hne ⊢; generalize hbq : b tgt = bbq at hne ⊢
        fin_cases baq <;> fin_cases bbq <;> simp_all [OneGate.matrix, tMatrix, Matrix.conjTranspose_apply]
      · rw [if_neg hrest]
  -- Evaluate the conjugated diagonal CX * Tdg(tgt) * CX
  have hconj (a b : Basis W) :
      ((NativeLetter.cx ⟨(ctrl, tgt), hct⟩).matrix * (PlacedGate.single .tdg tgt).matrix *
        (NativeLetter.cx ⟨(ctrl, tgt), hct⟩).matrix) a b =
      if a = b then OneGate.tdg.matrix (b tgt + b ctrl) (b tgt + b ctrl) else 0 := by
    rw [Matrix.mul_apply]
    let m : Basis W := Function.update b tgt (b tgt + b ctrl)
    rw [Finset.sum_eq_single m]
    · rw [cx_eval_local, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single m]
      · rw [cx_eval_local, htdg_eval, if_pos rfl, mul_comm]
        have hm_inv : Function.update m tgt (m tgt + m ctrl) = b := by
          funext w; by_cases hw : w = tgt
          · subst w; simp only [m, Function.update_self, Function.update_of_ne hct]
            generalize hbt : b tgt = bt; generalize hbc : b ctrl = bc
            fin_cases bt <;> fin_cases bc <;> rfl
          · simp [m, hw]
        rw [hm_inv]
        by_cases hab : a = b
        · subst hab; simp [m]
        · simp [hab]
      · intro l _ hlm; rw [htdg_eval, if_neg hlm, mul_zero]
      · simp
    · intro l _ hlm; rw [cx_eval_local, if_neg hlm, mul_zero]
    · simp
  rw [hcx]
  rw [Matrix.mul_apply, Finset.sum_eq_single f]
  · rw [ht_eval, if_pos rfl, Matrix.mul_apply, Finset.sum_eq_single f]
    · rw [ht_eval, if_pos rfl, ← Matrix.mul_assoc, hconj]
      by_cases hfg : f = g
      · subst hfg
        rw [if_pos rfl, if_pos rfl]
        have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
          simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
        have h2 : hadamardCoefficient ^ 2 * 2 = 1 := by linear_combination 2 * hh
        generalize hfc : f ctrl = bc; generalize hft : f tgt = bt
        fin_cases bc <;> fin_cases bt <;>
          simp [OneGate.matrix, tMatrix, Matrix.conjTranspose_apply, hadamardCoefficient_star]
        all_goals try ring_nf
        all_goals try simp only [Complex.I_sq]
        all_goals try ring_nf
        all_goals first | linear_combination h2 | linear_combination Complex.I * h2
      · rw [if_neg hfg, if_neg hfg, mul_zero, mul_zero]
    · intro k _ hkf; rw [ht_eval, if_neg (Ne.symm hkf), zero_mul]
    · simp
  · intro k _ hkf; rw [ht_eval, if_neg (Ne.symm hkf), zero_mul]
  · simp

/-- Exact basis matrix and length (`57`) of `controlledTWord ctrl tgt anc`:
on any state with clean ancilla `g anc = 0`, leaves `anc = 0` untouched and applies exact
controlled-`T` phase `OneGate.t.matrix 1 1` iff `g ctrl = 1 ∧ g tgt = 1`. -/
theorem controlled_t_word_matrix {W : Type} [Fintype W] [DecidableEq W]
    (ctrl tgt anc : W) (hct : ctrl ≠ tgt) (hca : ctrl ≠ anc) (hta : tgt ≠ anc)
    (f g : Basis W) (hanc : g anc = 0) :
    (controlledTWord ctrl tgt anc hct hca hta).length = 57 ∧
    nativeListMatrix (controlledTWord ctrl tgt anc hct hca hta) f g =
      if f = g then (if g ctrl = 1 ∧ g tgt = 1 then OneGate.t.matrix 1 1 else 1) else 0 := by
  refine ⟨rfl, ?_⟩
  unfold controlledTWord
  rw [native_list_append, native_list_append]
  let m : Basis W := Function.update g anc (g anc + g ctrl * g tgt)
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single m]
  · rw [(native_toffoli_word_matrix ctrl tgt anc hct hca hta m g).2, if_pos rfl, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · rw [(native_toffoli_word_matrix ctrl tgt anc hct hca hta f m).2]
      have hm_inv : Function.update m anc (m anc + m ctrl * m tgt) = g := by
        funext w; by_cases hw : w = anc
        · subst w; simp only [m, Function.update_self, Function.update_of_ne hca, Function.update_of_ne hta]
          generalize hga : g anc = ba; generalize hgc : g ctrl = bc; generalize hgt : g tgt = bt
          fin_cases ba <;> fin_cases bc <;> fin_cases bt <;> rfl
        · simp [m, hw]
      rw [hm_inv]
      have ht_m : nativeListMatrix [.single .t anc] m m = OneGate.t.matrix (m anc) (m anc) := by
        have h1 : nativeListMatrix [.single .t anc] = singleLift anc OneGate.t.matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
            PlacedGate.matrix, ← singleLift_oneGate]
        rw [h1, singleLift_eval_local, if_pos (fun _ _ => rfl)]
      rw [ht_m]
      by_cases hfg : f = g
      · subst hfg; rw [if_pos rfl, if_pos rfl, one_mul]
        have hma : m anc = f ctrl * f tgt := by simp [m, hanc]
        rw [hma]
        generalize hfc : f ctrl = bc; generalize hft : f tgt = bt
        fin_cases bc <;> fin_cases bt <;> simp [OneGate.matrix, tMatrix]
      · rw [if_neg hfg, if_neg hfg, zero_mul]
    · intro k _ hkm
      have ht_km : nativeListMatrix [.single .t anc] k m = 0 := by
        have h1 : nativeListMatrix [.single .t anc] = singleLift anc OneGate.t.matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced, NativeSingle.toOne,
            PlacedGate.matrix, ← singleLift_oneGate]
        rw [h1, singleLift_eval_local]
        by_cases hrest : ∀ w, w ≠ anc → k w = m w
        · rw [if_pos hrest]
          have hne : k anc ≠ m anc := fun h => hkm (funext fun w => if hw : w = anc then hw ▸ h else hrest w hw)
          generalize hka : k anc = bka at hne ⊢; generalize hma : m anc = bma at hne ⊢
          fin_cases bka <;> fin_cases bma <;> simp_all [OneGate.matrix, tMatrix]
        · rw [if_neg hrest]
      rw [ht_km, mul_zero]
    · simp
  · intro k _ hkm
    rw [(native_toffoli_word_matrix ctrl tgt anc hct hca hta k g).2, if_neg hkm, mul_zero]
  · simp

/-- Finite wire space for the CQ classical-header multiplexer:
`k_hdr` header wires, `k_hdr` AND-ladder scratch ancillas, `1` branch-enable ancilla, `1` clean
controlled-`T` ancilla, and the target program wires `W`. -/
inductive HeaderMuxWire (W : Type) (k_hdr : ℕ) where
  | hdr (i : Fin k_hdr)
  | ladder (i : Fin k_hdr)
  | enable
  | ctAnc
  | body (w : W)
  deriving DecidableEq

/-- Equivalence computing the exact cardinality of `HeaderMuxWire W k_hdr`. -/
def headerMuxWireEquiv (W : Type) (k_hdr : ℕ) :
    HeaderMuxWire W k_hdr ≃ (Fin k_hdr ⊕ Fin k_hdr ⊕ Bool ⊕ W) where
  toFun
    | .hdr i => .inl i
    | .ladder i => .inr (.inl i)
    | .enable => .inr (.inr (.inl false))
    | .ctAnc => .inr (.inr (.inl true))
    | .body w => .inr (.inr (.inr w))
  invFun
    | .inl i => .hdr i
    | .inr (.inl i) => .ladder i
    | .inr (.inr (.inl false)) => .enable
    | .inr (.inr (.inl true)) => .ctAnc
    | .inr (.inr (.inr w)) => .body w
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | (i | (b | w)) <;> (try cases b) <;> rfl

instance {W : Type} [Fintype W] (k_hdr : ℕ) : Fintype (HeaderMuxWire W k_hdr) :=
  Fintype.ofEquiv _ (headerMuxWireEquiv W k_hdr).symm

/-- Exact wire count of `HeaderMuxWire W k_hdr`: `|W| + 2 * k_hdr + 2`. -/
theorem headerMuxWire_card (W : Type) [Fintype W] (k_hdr : ℕ) :
    Fintype.card (HeaderMuxWire W k_hdr) = Fintype.card W + 2 * k_hdr + 2 := by
  have hc := Fintype.card_congr (headerMuxWireEquiv W k_hdr)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hc
  omega

/-- Controlled execution of a single native `{H, S, T, CX}` gate on `.body` wires, controlled on
`.enable` and using clean `.ctAnc` only for `T`. Every gate compiles to `≤ 57` strict native gates. -/
def controlledNativeGate {W : Type} (k_hdr : ℕ) :
    NativeLetter W → List (NativeLetter (HeaderMuxWire W k_hdr))
  | .single .h w => controlledHWord .enable (.body w) (by simp)
  | .single .s w => controlledSWord .enable (.body w) (by simp)
  | .single .t w => controlledTWord .enable (.body w) .ctAnc (by simp) (by simp) (by simp)
  | .cx p => controlledCXWord .enable (.body p.val.1) (.body p.val.2) (by simp) (by simp)
      (fun h => p.property (HeaderMuxWire.body.inj h))

private theorem controlledNativeGate_length_le {W : Type} (k_hdr : ℕ) (g : NativeLetter W) :
    (controlledNativeGate k_hdr g).length ≤ 57 := by
  cases g with
  | single sg w =>
    cases sg <;>
      simp [controlledNativeGate, controlledHWord, controlledSWord, controlledTWord,
        nativeToffoliWord, bohrToffoliWord, placedGateToNative]
  | cx p =>
    simp [controlledNativeGate, controlledCXWord, nativeToffoliWord, bohrToffoliWord,
      placedGateToNative]

/-- Controlled execution of a list of native gates `prog`, length `≤ 57 * prog.length`. -/
def controlledNativeList {W : Type} (k_hdr : ℕ) (prog : List (NativeLetter W)) :
    List (NativeLetter (HeaderMuxWire W k_hdr)) :=
  prog.flatMap (controlledNativeGate k_hdr)

private theorem controlledNativeList_length_le {W : Type} (k_hdr : ℕ) (prog : List (NativeLetter W)) :
    (controlledNativeList k_hdr prog).length ≤ 57 * prog.length := by
  induction prog with
  | nil => simp [controlledNativeList]
  | cons g tl ih =>
    simp only [controlledNativeList, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have hg := controlledNativeGate_length_le k_hdr g
    omega

/-- Header-bit flips for matching `b : Fin k_hdr → Bool` against all-`1`s. -/
def headerFlipWord {W : Type} (k_hdr : ℕ) (b : Fin k_hdr → Bool) :
    List (NativeLetter (HeaderMuxWire W k_hdr)) :=
  (List.finRange k_hdr).flatMap fun i => if b i then [] else nativeXWord (.hdr i)

private lemma ladder_castSucc_ne_succ {W : Type} {m : ℕ} (j : Fin m) :
    (HeaderMuxWire.ladder (W := W) j.castSucc : HeaderMuxWire W (m + 1)) ≠ .ladder j.succ :=
  fun h => (Fin.castSucc_lt_succ (i := j)).ne (HeaderMuxWire.ladder.inj h)

/-- Prefix AND-ladder computing `hdr 0 ∧ ... ∧ hdr (k-1)` onto `.enable` from clean `.ladder` and `.enable`. -/
def andLadderCompute {W : Type} : (k_hdr : ℕ) → List (NativeLetter (HeaderMuxWire W k_hdr))
  | 0 => nativeXWord .enable
  | m + 1 =>
    [.cx ⟨(.hdr 0, .ladder 0), by simp⟩] ++
    ((List.finRange m).flatMap fun j =>
      nativeToffoliWord (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
        (by simp) (ladder_castSucc_ne_succ j) (by simp)) ++
    [.cx ⟨(.ladder (Fin.last m), .enable), by simp⟩]

/-- Uncomputation of the prefix AND-ladder (leaving `.enable` computed, or uncomputing `.enable` + `.ladder`). -/
def andLadderUncompute {W : Type} : (k_hdr : ℕ) → List (NativeLetter (HeaderMuxWire W k_hdr))
  | 0 => nativeXWord .enable
  | m + 1 =>
    [.cx ⟨(.ladder (Fin.last m), .enable), by simp⟩] ++
    (((List.finRange m).reverse).flatMap fun j =>
      nativeToffoliWord (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
        (by simp) (ladder_castSucc_ne_succ j) (by simp)) ++
    [.cx ⟨(.hdr 0, .ladder 0), by simp⟩]

/-- Complete single-branch compiled `{H, S, T, CX}` word for header value `b : Fin k_hdr → Bool`. -/
def compileHeaderBranch {W : Type} (k_hdr : ℕ) (b : Fin k_hdr → Bool)
    (prog : List (NativeLetter W)) : List (NativeLetter (HeaderMuxWire W k_hdr)) :=
  headerFlipWord k_hdr b ++ andLadderCompute k_hdr ++
    controlledNativeList k_hdr prog ++
    andLadderUncompute k_hdr ++ headerFlipWord k_hdr b

/-- Complete `2^{k_hdr}`-branch CQ classical-header multiplexer compiling a table of `2^{k_hdr}`
native programs `prog : (Fin k_hdr → Bool) → List (NativeLetter W)` into a single strict
`{H, S, T, CX}` native circuit on `HeaderMuxWire W k_hdr`. -/
def compileHeaderMux {W : Type} (k_hdr : ℕ)
    (prog : (Fin k_hdr → Bool) → List (NativeLetter W)) :
    List (NativeLetter (HeaderMuxWire W k_hdr)) :=
  (Finset.univ : Finset (Fin k_hdr → Bool)).toList.flatMap fun b =>
    compileHeaderBranch k_hdr b (prog b)

private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have ha := hf a (List.mem_cons_self ..)
    have htl := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

/-- Clean-ancilla predicate on `HeaderMuxWire W k_hdr`: all ladder wires, `.enable`, and `.ctAnc` are `0`. -/
def headerAncillasClean {W : Type} {k_hdr : ℕ} (g : Basis (HeaderMuxWire W k_hdr)) : Prop :=
  (∀ i, g (.ladder i) = 0) ∧ g .enable = 0 ∧ g .ctAnc = 0

instance {W : Type} {k_hdr : ℕ} (g : Basis (HeaderMuxWire W k_hdr)) :
    Decidable (headerAncillasClean g) := by
  unfold headerAncillasClean; infer_instance

/-- Classical header bits read from a computational basis state `g`. -/
def headerReadBits {W : Type} {k_hdr : ℕ} (g : Basis (HeaderMuxWire W k_hdr)) : Fin k_hdr → Bool :=
  fun i => decide (g (.hdr i) = 1)

private theorem controlledNativeGate_exact_action {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (gate : NativeLetter W) (f g : Basis (HeaderMuxWire W k_hdr))
    (hct : g .ctAnc = 0) :
    nativeListMatrix (controlledNativeGate k_hdr gate) f g =
      if (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
          f .enable = g .enable ∧ f .ctAnc = 0 then
        (if g .enable = 0 then (if (fun w => f (.body w)) = (fun w => g (.body w)) then 1 else 0)
         else gate.matrix (fun w => f (.body w)) (fun w => g (.body w)))
      else 0 := by
  have hfg_body_iff :
      (f = g) ↔
        ((∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
          f .enable = g .enable ∧ f .ctAnc = 0 ∧ (fun w => f (.body w)) = (fun w => g (.body w))) := by
    constructor
    · intro h; subst h; exact ⟨fun _ => rfl, fun _ => rfl, rfl, hct, rfl⟩
    · rintro ⟨hh, hl, he, hc, hb⟩; funext x
      cases x with
      | hdr i => exact hh i
      | ladder i => exact hl i
      | enable => exact he
      | ctAnc => exact hc.trans hct.symm
      | body w => exact congrFun hb w
  cases gate with
  | single sg w =>
    cases sg with
    | h =>
      unfold controlledNativeGate
      rw [(controlled_h_word_matrix .enable (.body w) (by simp) f g).2]
      have hrest_iff :
          (∀ x, x ≠ HeaderMuxWire.body w → f x = g x) ↔
            ((∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
              f .enable = g .enable ∧ f .ctAnc = 0 ∧
              ∀ u, u ≠ w → f (.body u) = g (.body u)) := by
        constructor
        · intro h
          refine ⟨fun i => h _ (by simp), fun i => h _ (by simp), h _ (by simp),
            (h _ (by simp)).trans hct, fun u hu => h _ (fun he => hu (HeaderMuxWire.body.inj he))⟩
        · rintro ⟨hh, hl, he, hc, hb⟩ x hx
          cases x with
          | hdr i => exact hh i
          | ladder i => exact hl i
          | enable => exact he
          | ctAnc => exact hc.trans hct.symm
          | body u => exact hb u (fun h => hx (congrArg HeaderMuxWire.body h))
      by_cases hctrl : (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
          f .enable = g .enable ∧ f .ctAnc = 0
      · rw [if_pos hctrl]
        by_cases hrest_b : ∀ u, u ≠ w → f (.body u) = g (.body u)
        · rw [if_pos (hrest_iff.mpr ⟨hctrl.1, hctrl.2.1, hctrl.2.2.1, hctrl.2.2.2, hrest_b⟩)]
          by_cases he : g .enable = 0
          · rw [if_pos he, if_pos he]
            have hbe : (f (.body w) = g (.body w)) ↔ ((fun u => f (.body u)) = (fun u => g (.body u))) :=
              ⟨fun hw => funext fun u => if hu : u = w then hu ▸ hw else hrest_b u hu,
               fun hb => congrFun hb w⟩
            by_cases hw : f (.body w) = g (.body w)
            · rw [if_pos hw, if_pos (hbe.mp hw)]
            · rw [if_neg hw, if_neg (fun h => hw (hbe.mpr h))]
          · rw [if_neg he, if_neg he]
            change OneGate.h.matrix (f (.body w)) (g (.body w)) =
              singleLift w OneGate.h.matrix (fun u => f (.body u)) (fun u => g (.body u))
            rw [singleLift_eval_local, if_pos hrest_b]
        · rw [if_neg (fun h => hrest_b (hrest_iff.mp h).2.2.2.2)]
          by_cases he : g .enable = 0
          · rw [if_pos he]
            have hne : (fun u => f (.body u)) ≠ (fun u => g (.body u)) :=
              fun hb => hrest_b fun u _ => congrFun hb u
            rw [if_neg hne]
          · rw [if_neg he]
            change (0 : ℂ) = singleLift w OneGate.h.matrix (fun u => f (.body u)) (fun u => g (.body u))
            rw [singleLift_eval_local, if_neg hrest_b]
      · rw [if_neg hctrl, if_neg (fun h => hctrl (by
          have h' := hrest_iff.mp h; exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩))]
    | s =>
      unfold controlledNativeGate
      rw [(controlled_s_word_matrix .enable (.body w) (by simp) f g).2]
      by_cases hctrl : (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
          f .enable = g .enable ∧ f .ctAnc = 0
      · rw [if_pos hctrl]
        by_cases hbody : (fun u => f (.body u)) = (fun u => g (.body u))
        · have hfg : f = g := hfg_body_iff.mpr ⟨hctrl.1, hctrl.2.1, hctrl.2.2.1, hctrl.2.2.2, hbody⟩
          rw [if_pos hfg]
          by_cases he : g .enable = 0
          · rw [if_pos he, if_pos hbody, if_neg (by simp [he])]
          · rw [if_neg he]
            have he1 : g .enable = 1 := by generalize g .enable = b at he ⊢; fin_cases b <;> simp_all
            change (if g .enable = 1 ∧ g (.body w) = 1 then Complex.I else 1) =
              singleLift w OneGate.s.matrix (fun u => f (.body u)) (fun u => g (.body u))
            rw [singleLift_eval_local, if_pos (fun u _ => congrFun hbody u), congrFun hbody w, he1]
            generalize g (.body w) = bw; fin_cases bw <;> simp [OneGate.matrix, SingleClifford.matrix]
        · have hne : f ≠ g := fun h => hbody (hfg_body_iff.mp h).2.2.2.2
          rw [if_neg hne]
          by_cases he : g .enable = 0
          · rw [if_pos he, if_neg hbody]
          · rw [if_neg he]
            change (0 : ℂ) = singleLift w OneGate.s.matrix (fun u => f (.body u)) (fun u => g (.body u))
            rw [singleLift_eval_local]
            by_cases hrest : ∀ u, u ≠ w → f (.body u) = g (.body u)
            · rw [if_pos hrest]
              have hnw : f (.body w) ≠ g (.body w) := fun hw => hbody (funext fun u =>
                if hu : u = w then hu ▸ hw else hrest u hu)
              generalize hfw : f (.body w) = bfw at hnw ⊢; generalize hgw : g (.body w) = bgw at hnw ⊢
              fin_cases bfw <;> fin_cases bgw <;> simp_all [OneGate.matrix, SingleClifford.matrix]
            · rw [if_neg hrest]
      · rw [if_neg hctrl, if_neg (fun h => hctrl (by
          have h' := hfg_body_iff.mp h; exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩))]
    | t =>
      unfold controlledNativeGate
      rw [(controlled_t_word_matrix .enable (.body w) .ctAnc (by simp) (by simp) (by simp) f g hct).2]
      by_cases hctrl : (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
          f .enable = g .enable ∧ f .ctAnc = 0
      · rw [if_pos hctrl]
        by_cases hbody : (fun u => f (.body u)) = (fun u => g (.body u))
        · have hfg : f = g := hfg_body_iff.mpr ⟨hctrl.1, hctrl.2.1, hctrl.2.2.1, hctrl.2.2.2, hbody⟩
          rw [if_pos hfg]
          by_cases he : g .enable = 0
          · rw [if_pos he, if_pos hbody, if_neg (by simp [he])]
          · rw [if_neg he]
            have he1 : g .enable = 1 := by generalize g .enable = b at he ⊢; fin_cases b <;> simp_all
            change (if g .enable = 1 ∧ g (.body w) = 1 then OneGate.t.matrix 1 1 else 1) =
              singleLift w OneGate.t.matrix (fun u => f (.body u)) (fun u => g (.body u))
            rw [singleLift_eval_local, if_pos (fun u _ => congrFun hbody u), congrFun hbody w, he1]
            generalize g (.body w) = bw; fin_cases bw <;> simp [OneGate.matrix, tMatrix]
        · have hne : f ≠ g := fun h => hbody (hfg_body_iff.mp h).2.2.2.2
          rw [if_neg hne]
          by_cases he : g .enable = 0
          · rw [if_pos he, if_neg hbody]
          · rw [if_neg he]
            change (0 : ℂ) = singleLift w OneGate.t.matrix (fun u => f (.body u)) (fun u => g (.body u))
            rw [singleLift_eval_local]
            by_cases hrest : ∀ u, u ≠ w → f (.body u) = g (.body u)
            · rw [if_pos hrest]
              have hnw : f (.body w) ≠ g (.body w) := fun hw => hbody (funext fun u =>
                if hu : u = w then hu ▸ hw else hrest u hu)
              generalize hfw : f (.body w) = bfw at hnw ⊢; generalize hgw : g (.body w) = bgw at hnw ⊢
              fin_cases bfw <;> fin_cases bgw <;> simp_all [OneGate.matrix, tMatrix]
            · rw [if_neg hrest]
      · rw [if_neg hctrl, if_neg (fun h => hctrl (by
          have h' := hfg_body_iff.mp h; exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩))]
  | cx p =>
    unfold controlledNativeGate controlledCXWord
    rw [(native_toffoli_word_matrix .enable (.body p.val.1) (.body p.val.2)
      (by simp) (by simp) (fun h => p.property (HeaderMuxWire.body.inj h)) f g).2]
    by_cases hctrl : (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
        f .enable = g .enable ∧ f .ctAnc = 0
    · rw [if_pos hctrl]
      by_cases he : g .enable = 0
      · rw [if_pos he]
        have hupd : Function.update g (.body p.val.2) (g (.body p.val.2) + g .enable * g (.body p.val.1)) = g := by
          simp [he]
        rw [hupd]
        by_cases hbody : (fun u => f (.body u)) = (fun u => g (.body u))
        · rw [if_pos hbody, if_pos (hfg_body_iff.mpr ⟨hctrl.1, hctrl.2.1, hctrl.2.2.1, hctrl.2.2.2, hbody⟩)]
        · rw [if_neg hbody, if_neg (fun h => hbody (hfg_body_iff.mp h).2.2.2.2)]
      · rw [if_neg he]
        have he1 : g .enable = 1 := by generalize g .enable = b at he ⊢; fin_cases b <;> simp_all
        rw [cx_eval_local p.val.1 p.val.2 p.property]
        have hiff : (f = Function.update g (.body p.val.2) (g (.body p.val.2) + g .enable * g (.body p.val.1))) ↔
            ((fun w => f (.body w)) = Function.update (fun w => g (.body w)) p.val.2
              (g (.body p.val.2) + g (.body p.val.1))) := by
          constructor
          · intro h; funext u
            have hu := congrFun h (.body u)
            by_cases h2 : u = p.val.2
            · subst h2; simpa [he1] using hu
            · simp only [Function.update_of_ne h2]
              simpa [Function.update_of_ne (fun hc => h2 (HeaderMuxWire.body.inj hc))] using hu
          · intro h; funext x
            cases x with
            | hdr i => simpa using hctrl.1 i
            | ladder i => simpa using hctrl.2.1 i
            | enable => simpa using hctrl.2.2.1
            | ctAnc => simpa [hct] using hctrl.2.2.2
            | body u =>
              have hu := congrFun h u
              by_cases h2 : u = p.val.2
              · subst h2; simpa [he1] using hu
              · simpa [Function.update_of_ne h2,
                  Function.update_of_ne (fun hc => h2 (HeaderMuxWire.body.inj hc))] using hu
        by_cases hcond : (fun w => f (.body w)) = Function.update (fun w => g (.body w)) p.val.2
            (g (.body p.val.2) + g (.body p.val.1))
        · rw [if_pos hcond, if_pos (hiff.mpr hcond)]
        · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mp h))]
    · rw [if_neg hctrl, if_neg]
      intro h; apply hctrl
      refine ⟨fun i => by simpa using congrFun h (.hdr i),
        fun i => by simpa using congrFun h (.ladder i),
        by simpa using congrFun h .enable,
        (by simpa using congrFun h .ctAnc : f .ctAnc = g .ctAnc).trans hct⟩

private theorem controlledNativeList_exact_action {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (prog : List (NativeLetter W)) (f g : Basis (HeaderMuxWire W k_hdr))
    (hct : g .ctAnc = 0) :
    nativeListMatrix (controlledNativeList k_hdr prog) f g =
      if (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
          f .enable = g .enable ∧ f .ctAnc = 0 then
        (if g .enable = 0 then (if (fun w => f (.body w)) = (fun w => g (.body w)) then 1 else 0)
         else nativeListMatrix prog (fun w => f (.body w)) (fun w => g (.body w)))
      else 0 := by
  induction prog generalizing f g with
  | nil =>
    simp only [controlledNativeList, List.flatMap_nil, nativeListMatrix, List.map_nil,
      placedWordMatrix, Matrix.one_apply]
    by_cases hctrl : (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
        f .enable = g .enable ∧ f .ctAnc = 0
    · rw [if_pos hctrl]
      have hiff : (f = g) ↔ ((fun w => f (.body w)) = (fun w => g (.body w))) := by
        constructor
        · intro h; subst h; rfl
        · intro hb; funext x; cases x with
          | hdr i => exact hctrl.1 i
          | ladder i => exact hctrl.2.1 i
          | enable => exact hctrl.2.2.1
          | ctAnc => exact hctrl.2.2.2.trans hct.symm
          | body w => exact congrFun hb w
      by_cases hbody : (fun w => f (.body w)) = (fun w => g (.body w))
      · rw [if_pos (hiff.mpr hbody)]; split_ifs <;> simp
      · rw [if_neg (fun h => hbody (hiff.mp h))]; split_ifs <;> simp
    · rw [if_neg hctrl, if_neg]
      intro h; subst h; exact hctrl ⟨fun _ => rfl, fun _ => rfl, rfl, hct⟩
  | cons gate tl ih =>
    have hcons : controlledNativeList k_hdr (gate :: tl) =
        controlledNativeGate k_hdr gate ++ controlledNativeList k_hdr tl := by
      simp [controlledNativeList]
    rw [hcons, native_list_append, Matrix.mul_apply]
    have hgate_f (k : Basis (HeaderMuxWire W k_hdr)) :
        nativeListMatrix (controlledNativeGate k_hdr gate) k g =
          if (∀ i, k (.hdr i) = g (.hdr i)) ∧ (∀ i, k (.ladder i) = g (.ladder i)) ∧
              k .enable = g .enable ∧ k .ctAnc = 0 then
            (if g .enable = 0 then (if (fun w => k (.body w)) = (fun w => g (.body w)) then 1 else 0)
             else gate.matrix (fun w => k (.body w)) (fun w => g (.body w)))
          else 0 := controlledNativeGate_exact_action k_hdr gate k g hct
    let liftBody (b : Basis W) : Basis (HeaderMuxWire W k_hdr)
      | .hdr i => g (.hdr i)
      | .ladder i => g (.ladder i)
      | .enable => g .enable
      | .ctAnc => 0
      | .body w => b w
    have hsum_red :
        (∑ k : Basis (HeaderMuxWire W k_hdr),
          nativeListMatrix (controlledNativeList k_hdr tl) f k *
            nativeListMatrix (controlledNativeGate k_hdr gate) k g) =
        ∑ b : Basis W,
          nativeListMatrix (controlledNativeList k_hdr tl) f (liftBody b) *
            (if g .enable = 0 then (if b = (fun w => g (.body w)) then 1 else 0)
             else gate.matrix b (fun w => g (.body w))) := by
      have hinj : Function.Injective liftBody := fun b1 b2 h => funext fun w => congrFun h (.body w)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftBody))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hgate_f (liftBody b)]
        simp [liftBody]
      · intro k _ hk
        rw [hgate_f k]
        by_cases hkc : (∀ i, k (.hdr i) = g (.hdr i)) ∧ (∀ i, k (.ladder i) = g (.ladder i)) ∧
            k .enable = g .enable ∧ k .ctAnc = 0
        · exfalso; apply hk
          refine Finset.mem_image.mpr ⟨fun w => k (.body w), Finset.mem_univ _, ?_⟩
          funext x; cases x with
          | hdr i => exact (hkc.1 i).symm
          | ladder i => exact (hkc.2.1 i).symm
          | enable => exact hkc.2.2.1.symm
          | ctAnc => exact hkc.2.2.2.symm
          | body w => rfl
        · rw [if_neg hkc, mul_zero]
    rw [hsum_red]
    have htl_eval (b : Basis W) :
        nativeListMatrix (controlledNativeList k_hdr tl) f (liftBody b) =
          if (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
              f .enable = g .enable ∧ f .ctAnc = 0 then
            (if g .enable = 0 then (if (fun w => f (.body w)) = b then 1 else 0)
             else nativeListMatrix tl (fun w => f (.body w)) b)
          else 0 := by
      simpa [liftBody] using ih f (liftBody b) rfl
    simp_rw [htl_eval]
    by_cases hctrl : (∀ i, f (.hdr i) = g (.hdr i)) ∧ (∀ i, f (.ladder i) = g (.ladder i)) ∧
        f .enable = g .enable ∧ f .ctAnc = 0
    · rw [if_pos hctrl]
      simp only [if_pos hctrl]
      by_cases he : g .enable = 0
      · simp only [if_pos he]
        rw [Finset.sum_eq_single (fun w => g (.body w))]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · simp only [if_neg he]
        change (∑ b : Basis W, nativeListMatrix tl (fun w => f (.body w)) b *
            gate.matrix b (fun w => g (.body w))) =
          (nativeListMatrix tl * gate.matrix) (fun w => f (.body w)) (fun w => g (.body w))
        rw [Matrix.mul_apply]
    · rw [if_neg hctrl]
      simp [hctrl]

-- Basis permutation helper for classical reversible circuits (X, CX, CCX)
private theorem perm_word_mul {α : Type*} [Fintype α] [DecidableEq α]
    (A B : CMatrix α α) (σ τ : α → α)
    (hA : ∀ f g, A f g = if f = σ g then 1 else 0)
    (hB : ∀ f g, B f g = if f = τ g then 1 else 0) (f g : α) :
    (A * B) f g = if f = σ (τ g) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ g)]
  · rw [hB, if_pos rfl, mul_one, hA]
  · intro k _ hk; rw [hB, if_neg hk, mul_zero]
  · simp

private theorem headerFlipWord_perm {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (b : Fin k_hdr → Bool) :
    let σ (g : Basis (HeaderMuxWire W k_hdr)) : Basis (HeaderMuxWire W k_hdr) :=
      fun x => match x with
        | .hdr i => if b i then g (.hdr i) else g (.hdr i) + 1
        | x => g x
    (headerFlipWord (W := W) k_hdr b).length ≤ 4 * k_hdr ∧
    (∀ f g, nativeListMatrix (headerFlipWord (W := W) k_hdr b) f g = if f = σ g then 1 else 0) ∧
    (∀ g, σ (σ g) = g) := by
  intro σ
  have hlen : (headerFlipWord (W := W) k_hdr b).length ≤ 4 * k_hdr := by
    unfold headerFlipWord
    have h := flatMap_length_le (List.finRange k_hdr)
      (fun i => if b i then [] else nativeXWord (W := HeaderMuxWire W k_hdr) (.hdr i)) 4
      (fun i _ => by cases hbi : b i <;> simp [hbi, nativeXWord, placedGateToNative])
    rw [List.length_finRange] at h; omega
  have hinvol : ∀ g, σ (σ g) = g := by
    intro g; funext x; cases x with
    | hdr i =>
      dsimp only [σ]; split_ifs
      · rfl
      · generalize g (.hdr i) = v; fin_cases v <;> rfl
    | _ => rfl
  -- Generalize over any sublist of Fin k_hdr without duplicates
  have hgen : ∀ (l : List (Fin k_hdr)), l.Nodup →
      let τ (g : Basis (HeaderMuxWire W k_hdr)) : Basis (HeaderMuxWire W k_hdr) :=
        fun x => match x with
          | .hdr i => if i ∈ l ∧ b i = false then g (.hdr i) + 1 else g (.hdr i)
          | x => g x
      ∀ f g, nativeListMatrix (l.flatMap fun i => if b i then [] else nativeXWord (.hdr i)) f g =
        if f = τ g then 1 else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ τ f g
      simp only [List.flatMap_nil, nativeListMatrix, List.map_nil, placedWordMatrix, Matrix.one_apply]
      have hτ : τ g = g := by funext x; cases x <;> simp [τ]
      rw [hτ]
    | cons i tl ih =>
      intro hnd τ f g
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, native_list_append]
      have htl := ih hnd.2
      by_cases hbi : b i = true
      · have hnil : nativeListMatrix ([] : List (NativeLetter (HeaderMuxWire W k_hdr))) = 1 := by
          simp [nativeListMatrix, placedWordMatrix]
        rw [if_pos hbi, hnil, Matrix.mul_one]
        rw [htl f g]
        congr 1; congr 1; funext x; cases x with
        | hdr j =>
          dsimp only [τ]
          by_cases hji : j = i
          · subst hji; simp [hbi, hnd.1]
          · simp [hji]
        | _ => rfl
      · have hbiF : b i = false := Bool.eq_false_iff.mpr hbi
        simp only [hbiF, Bool.false_eq_true, ↓reduceIte]
        rw [perm_word_mul _ _ _ (fun u => Function.update u (.hdr i) (u (.hdr i) + 1))
          htl (fun u v => (native_x_word_matrix (.hdr i) u v).2)]
        congr 1; congr 1; funext x; cases x with
        | hdr j =>
          dsimp only [τ]
          by_cases hji : j = i
          · subst hji; simp [hbiF, hnd.1]
          · have hne : HeaderMuxWire.hdr (W := W) j ≠ HeaderMuxWire.hdr i :=
              fun h => hji (HeaderMuxWire.hdr.inj h)
            simp [hji, hne]
        | _ => simp [τ]
  have hfull := hgen (List.finRange k_hdr) (List.nodup_finRange k_hdr)
  refine ⟨hlen, fun f g => ?_, hinvol⟩
  rw [show headerFlipWord k_hdr b = (List.finRange k_hdr).flatMap fun i =>
    if b i then [] else nativeXWord (.hdr i) from rfl, hfull f g]
  congr 1; congr 1; funext x; cases x with
  | hdr i =>
    dsimp only [σ]; cases hbi : b i <;> simp
  | _ => rfl

private theorem andLadder_compute_uncompute {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) :
    (andLadderCompute (W := W) k_hdr).length ≤ 28 * k_hdr + 4 ∧
    (andLadderUncompute (W := W) k_hdr).length ≤ 28 * k_hdr + 4 ∧
    (∀ g : Basis (HeaderMuxWire W k_hdr), headerAncillasClean g →
      ∃ m : Basis (HeaderMuxWire W k_hdr),
        (∀ i, m (.hdr i) = g (.hdr i)) ∧
        m .ctAnc = 0 ∧
        (∀ w, m (.body w) = g (.body w)) ∧
        (m .enable = if ∀ i, g (.hdr i) = 1 then 1 else 0) ∧
        (∀ f, nativeListMatrix (andLadderCompute k_hdr) f g = if f = m then 1 else 0) ∧
        (∀ f, nativeListMatrix (andLadderUncompute k_hdr) f m = if f = g then 1 else 0)) := by
  cases k_hdr with
  | zero =>
    refine ⟨by simp [andLadderCompute, nativeXWord, placedGateToNative],
      by simp [andLadderUncompute, nativeXWord, placedGateToNative], fun g hclean => ?_⟩
    refine ⟨Function.update g .enable (g .enable + 1),
      fun i => Fin.elim0 i, by simp [hclean.2.2], fun w => by simp, ?_,
      fun f => by simpa [andLadderCompute] using (native_x_word_matrix .enable f g).2, fun f => ?_⟩
    · simp [hclean.2.1]
    · simp only [andLadderUncompute]
      rw [(native_x_word_matrix .enable f _).2]
      have hinv : Function.update (Function.update g .enable (g .enable + 1)) .enable
          (Function.update g .enable (g .enable + 1) .enable + 1) = g := by
        funext x; cases x with
        | enable => simp [hclean.2.1]
        | _ => simp
      rw [hinv]
  | succ m =>
    have hlen_c : (andLadderCompute (W := W) (m + 1)).length ≤ 28 * (m + 1) + 4 := by
      unfold andLadderCompute
      simp only [List.length_append, List.length_singleton]
      have hf := flatMap_length_le (List.finRange m)
        (fun j => nativeToffoliWord (W := HeaderMuxWire W (m + 1))
          (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
          (by simp) (ladder_castSucc_ne_succ j) (by simp))
        28 (fun j _ => le_of_eq (native_toffoli_word_matrix (W := HeaderMuxWire W (m + 1))
          (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
          (by simp) (ladder_castSucc_ne_succ j) (by simp) (fun _ => 0) (fun _ => 0)).1)
      rw [List.length_finRange] at hf; omega
    have hlen_u : (andLadderUncompute (W := W) (m + 1)).length ≤ 28 * (m + 1) + 4 := by
      unfold andLadderUncompute
      simp only [List.length_append, List.length_singleton]
      have hf := flatMap_length_le (List.finRange m).reverse
        (fun j => nativeToffoliWord (W := HeaderMuxWire W (m + 1))
          (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
          (by simp) (ladder_castSucc_ne_succ j) (by simp))
        28 (fun j _ => le_of_eq (native_toffoli_word_matrix (W := HeaderMuxWire W (m + 1))
          (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
          (by simp) (ladder_castSucc_ne_succ j) (by simp) (fun _ => 0) (fun _ => 0)).1)
      rw [List.length_reverse, List.length_finRange] at hf; omega
    refine ⟨hlen_c, hlen_u, fun g hclean => ?_⟩
    -- Define prefix-AND state after step r (0 ≤ r ≤ m)
    let pref (r : ℕ) (g0 : Basis (HeaderMuxWire W (m + 1))) : Qubit :=
      if ∀ i : Fin (m + 1), i.val ≤ r → g0 (.hdr i) = 1 then 1 else 0
    let stateAt (r : ℕ) (g0 : Basis (HeaderMuxWire W (m + 1))) : Basis (HeaderMuxWire W (m + 1))
      | .ladder i => if i.val ≤ r then pref i.val g0 else g0 (.ladder i)
      | x => g0 x
    have hstep_fwd (j : Fin m) (g0 : Basis (HeaderMuxWire W (m + 1))) (hc : ∀ i, g0 (.ladder i) = 0) :
        Function.update (stateAt j.val g0) (.ladder j.succ)
          (stateAt j.val g0 (.ladder j.succ) +
            stateAt j.val g0 (.ladder j.castSucc) * stateAt j.val g0 (.hdr j.succ)) =
        stateAt (j.val + 1) g0 := by
      funext x; cases x with
      | ladder i =>
        by_cases hi : i = j.succ
        · subst hi
          have hnot : ¬ (j.val + 1 ≤ j.val) := by omega
          simp only [Function.update_self, stateAt, Fin.val_succ, Fin.val_castSucc, le_refl,
            ↓reduceIte, hnot, hc, zero_add]
          dsimp only [pref]
          by_cases hprev : ∀ l : Fin (m + 1), l.val ≤ j.val → g0 (.hdr l) = 1
          · rw [if_pos hprev, one_mul]
            by_cases hcur : g0 (.hdr j.succ) = 1
            · rw [hcur, if_pos]
              intro l hl
              rcases Nat.lt_or_eq_of_le hl with hlt | heq
              · exact hprev l (by omega)
              · have : l = j.succ := Fin.ext heq; rw [this]; exact hcur
            · have h0 : g0 (.hdr j.succ) = 0 := by generalize g0 (.hdr j.succ) = v at hcur ⊢; fin_cases v <;> simp_all
              rw [h0, if_neg (fun h => hcur (h j.succ le_rfl))]
          · rw [if_neg hprev, zero_mul, if_neg (fun h => hprev fun l hl => h l (by omega))]
        · have hne : HeaderMuxWire.ladder (W := W) i ≠ HeaderMuxWire.ladder j.succ :=
            fun h => hi (HeaderMuxWire.ladder.inj h)
          rw [Function.update_of_ne hne]
          have hval_ne : i.val ≠ j.val + 1 := fun hv => hi (Fin.ext hv)
          dsimp only [stateAt]
          by_cases hle : i.val ≤ j.val
          · have hle1 : i.val ≤ j.val + 1 := by omega
            simp [hle, hle1]
          · have hgt1 : ¬ i.val ≤ j.val + 1 := by omega
            simp [hle, hgt1]
      | _ => simp [stateAt]
    have hstep_bwd (j : Fin m) (g0 : Basis (HeaderMuxWire W (m + 1))) (hc : ∀ i, g0 (.ladder i) = 0) :
        Function.update (stateAt (j.val + 1) g0) (.ladder j.succ)
          (stateAt (j.val + 1) g0 (.ladder j.succ) +
            stateAt (j.val + 1) g0 (.ladder j.castSucc) * stateAt (j.val + 1) g0 (.hdr j.succ)) =
        stateAt j.val g0 := by
      have hf := hstep_fwd j g0 hc
      rw [← hf]
      funext x; by_cases hx : x = .ladder j.succ
      · subst hx
        simp only [Function.update_self, Function.update_of_ne (ladder_castSucc_ne_succ j),
          Function.update_of_ne (by simp : HeaderMuxWire.hdr j.succ ≠ .ladder j.succ)]
        generalize stateAt j.val g0 (.ladder j.succ) = a
        generalize stateAt j.val g0 (.ladder j.castSucc) * stateAt j.val g0 (.hdr j.succ) = b
        fin_cases a <;> fin_cases b <;> rfl
      · simp [Function.update_of_ne hx]
    -- Induction on prefix of finRange m
    have htof_fwd : ∀ (r : ℕ) (hr : r ≤ m),
        let seg := ((List.finRange m).take r).flatMap fun j =>
          nativeToffoliWord (W := HeaderMuxWire W (m + 1))
            (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
            (by simp) (ladder_castSucc_ne_succ j) (by simp)
        ∀ f, nativeListMatrix seg f (stateAt 0 g) = if f = stateAt r g then 1 else 0 := by
      intro r
      induction r with
      | zero =>
        intro _ seg f
        simp [seg, nativeListMatrix, placedWordMatrix, Matrix.one_apply]
      | succ r ih =>
        intro hr seg f
        have htake : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, by omega⟩] := by
          rw [List.take_add_one]
          have hget : (List.finRange m)[r]? = some ⟨r, by omega⟩ := by
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
            rfl
          rw [hget]; simp
        dsimp only [seg]
        rw [htake, List.flatMap_append, List.flatMap_singleton, native_list_append]
        rw [Matrix.mul_apply, Finset.sum_eq_single (stateAt r g)]
        · rw [ih (by omega), if_pos rfl, mul_one,
            (native_toffoli_word_matrix _ _ _ _ _ _ f (stateAt r g)).2]
          exact congrArg (fun u => if f = u then (1 : ℂ) else 0) (hstep_fwd ⟨r, by omega⟩ g hclean.1)
        · intro k _ hk; rw [ih (by omega), if_neg hk, mul_zero]
        · simp
    have htof_bwd : ∀ (r : ℕ) (hr : r ≤ m),
        let seg := (((List.finRange m).take r).reverse).flatMap fun j =>
          nativeToffoliWord (W := HeaderMuxWire W (m + 1))
            (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
            (by simp) (ladder_castSucc_ne_succ j) (by simp)
        ∀ f, nativeListMatrix seg f (stateAt r g) = if f = stateAt 0 g then 1 else 0 := by
      intro r
      induction r with
      | zero =>
        intro _ seg f
        simp [seg, nativeListMatrix, placedWordMatrix, Matrix.one_apply]
      | succ r ih =>
        intro hr seg f
        have htake : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, by omega⟩] := by
          rw [List.take_add_one]
          have hget : (List.finRange m)[r]? = some ⟨r, by omega⟩ := by
            rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
            rfl
          rw [hget]; simp
        dsimp only [seg]
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, native_list_append]
        rw [Matrix.mul_apply, Finset.sum_eq_single (stateAt r g)]
        · rw [(native_toffoli_word_matrix _ _ _ _ _ _ (stateAt r g) (stateAt (r + 1) g)).2,
            hstep_bwd ⟨r, by omega⟩ g hclean.1, if_pos rfl, mul_one, ih (by omega)]
        · intro k _ hk
          rw [(native_toffoli_word_matrix _ _ _ _ _ _ k (stateAt (r + 1) g)).2,
            hstep_bwd ⟨r, by omega⟩ g hclean.1, if_neg hk, mul_zero]
        · simp
    have hcx0_g : Function.update g (.ladder 0) (g (.ladder 0) + g (.hdr 0)) = stateAt 0 g := by
      funext x; cases x with
      | ladder i =>
        by_cases hi : i = 0
        · subst hi; simp only [Function.update_self, stateAt, Fin.val_zero, le_refl, ↓reduceIte,
            hclean.1, zero_add, pref]
          by_cases h0 : g (.hdr 0) = 1
          · rw [h0, if_pos]; intro l hl; have : l = 0 := Fin.ext (Nat.le_zero.mp hl); rw [this]; exact h0
          · have h0' : g (.hdr 0) = 0 := by generalize g (.hdr 0) = v at h0 ⊢; fin_cases v <;> simp_all
            rw [h0', if_neg (fun h => h0 (h 0 le_rfl))]
        · have hne : HeaderMuxWire.ladder (W := W) i ≠ HeaderMuxWire.ladder 0 :=
            fun h => hi (HeaderMuxWire.ladder.inj h)
          rw [Function.update_of_ne hne]
          have hgt : ¬ i.val ≤ 0 := fun h => hi (Fin.ext (Nat.le_zero.mp h))
          simp [stateAt, hgt]
      | _ => simp [stateAt]
    have hcx0_inv : Function.update (stateAt 0 g) (.ladder 0) (stateAt 0 g (.ladder 0) + stateAt 0 g (.hdr 0)) = g := by
      rw [← hcx0_g]; funext x; by_cases hx : x = .ladder 0
      · subst hx
        simp only [Function.update_self, Function.update_of_ne (by simp : HeaderMuxWire.hdr 0 ≠ .ladder 0)]
        generalize g (.ladder 0) = a; generalize g (.hdr 0) = b; fin_cases a <;> fin_cases b <;> rfl
      · simp [Function.update_of_ne hx]
    let m_fin : Basis (HeaderMuxWire W (m + 1)) :=
      Function.update (stateAt m g) .enable (stateAt m g .enable + stateAt m g (.ladder (Fin.last m)))
    have hcx_en_inv :
        Function.update m_fin .enable (m_fin .enable + m_fin (.ladder (Fin.last m))) = stateAt m g := by
      funext x; by_cases hx : x = .enable
      · subst hx
        simp only [m_fin, Function.update_self,
          Function.update_of_ne (by simp : HeaderMuxWire.ladder (Fin.last m) ≠ .enable)]
        generalize stateAt m g .enable = a; generalize stateAt m g (.ladder (Fin.last m)) = b
        fin_cases a <;> fin_cases b <;> rfl
      · simp [m_fin, Function.update_of_ne hx]
    have htake_full : (List.finRange m).take m = List.finRange m := by
      rw [List.take_of_length_le]; simp
    refine ⟨m_fin, fun i => by simp [m_fin, stateAt], by simp [m_fin, stateAt, hclean.2.2],
      fun w => by simp [m_fin, stateAt], ?_, ?_, ?_⟩
    · simp only [m_fin, Function.update_self, stateAt, hclean.2.1, zero_add, Fin.val_last, le_refl,
        ↓reduceIte, pref]
      have hall : (∀ i : Fin (m + 1), i.val ≤ m → g (.hdr i) = 1) ↔ (∀ i : Fin (m + 1), g (.hdr i) = 1) :=
        ⟨fun h i => h i (Nat.lt_succ_iff.mp i.isLt), fun h i _ => h i⟩
      by_cases h : ∀ i : Fin (m + 1), g (.hdr i) = 1
      · rw [if_pos (hall.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hall.mp h')), if_neg h]
    · intro f
      unfold andLadderCompute
      rw [native_list_append, native_list_append]
      have hcx1 : ∀ (u v : Basis (HeaderMuxWire W (m + 1))),
          nativeListMatrix [.cx ⟨(HeaderMuxWire.hdr (W := W) (0 : Fin (m + 1)), HeaderMuxWire.ladder (0 : Fin (m + 1))), by simp⟩] u v =
            if u = Function.update v (.ladder 0) (v (.ladder 0) + v (.hdr 0)) then 1 else 0 := by
        intro u v
        have h : nativeListMatrix [.cx ⟨(HeaderMuxWire.hdr (W := W) (0 : Fin (m + 1)), HeaderMuxWire.ladder (0 : Fin (m + 1))), by simp⟩] =
            (NativeLetter.cx ⟨(HeaderMuxWire.hdr (W := W) (0 : Fin (m + 1)), HeaderMuxWire.ladder (0 : Fin (m + 1))), by simp⟩).matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
        rw [h]; exact cx_eval_local _ _ _ u v
      have hcx2 : ∀ (u v : Basis (HeaderMuxWire W (m + 1))),
          nativeListMatrix [.cx ⟨(HeaderMuxWire.ladder (W := W) (Fin.last m), HeaderMuxWire.enable), by simp⟩] u v =
            if u = Function.update v .enable (v .enable + v (.ladder (Fin.last m))) then 1 else 0 := by
        intro u v
        have h : nativeListMatrix [.cx ⟨(HeaderMuxWire.ladder (W := W) (Fin.last m), HeaderMuxWire.enable), by simp⟩] =
            (NativeLetter.cx ⟨(HeaderMuxWire.ladder (W := W) (Fin.last m), HeaderMuxWire.enable), by simp⟩).matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
        rw [h]; exact cx_eval_local _ _ _ u v
      rw [Matrix.mul_apply, Finset.sum_eq_single (stateAt m g)]
      · rw [hcx2 f (stateAt m g), Matrix.mul_apply, Finset.sum_eq_single (stateAt 0 g)]
        · rw [hcx1 (stateAt 0 g) g, hcx0_g, if_pos rfl, mul_one]
          have hf := htof_fwd m le_rfl (stateAt m g)
          rw [htake_full] at hf
          rw [hf, if_pos rfl, mul_one]
        · intro k _ hk; rw [hcx1 k g, hcx0_g, if_neg hk, mul_zero]
        · simp
      · intro k _ hk
        rw [Matrix.mul_apply, Finset.sum_eq_single (stateAt 0 g)]
        · rw [hcx1 (stateAt 0 g) g, hcx0_g, if_pos rfl, mul_one]
          have hf := htof_fwd m le_rfl k
          rw [htake_full] at hf
          rw [hf, if_neg hk, mul_zero]
        · intro l _ hl; rw [hcx1 l g, hcx0_g, if_neg hl, mul_zero]
        · simp
      · simp
    · intro f
      unfold andLadderUncompute
      rw [native_list_append, native_list_append]
      have hcx1 : ∀ (u v : Basis (HeaderMuxWire W (m + 1))),
          nativeListMatrix [.cx ⟨(HeaderMuxWire.hdr (W := W) (0 : Fin (m + 1)), HeaderMuxWire.ladder (0 : Fin (m + 1))), by simp⟩] u v =
            if u = Function.update v (.ladder 0) (v (.ladder 0) + v (.hdr 0)) then 1 else 0 := by
        intro u v
        have h : nativeListMatrix [.cx ⟨(HeaderMuxWire.hdr (W := W) (0 : Fin (m + 1)), HeaderMuxWire.ladder (0 : Fin (m + 1))), by simp⟩] =
            (NativeLetter.cx ⟨(HeaderMuxWire.hdr (W := W) (0 : Fin (m + 1)), HeaderMuxWire.ladder (0 : Fin (m + 1))), by simp⟩).matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
        rw [h]; exact cx_eval_local _ _ _ u v
      have hcx2 : ∀ (u v : Basis (HeaderMuxWire W (m + 1))),
          nativeListMatrix [.cx ⟨(HeaderMuxWire.ladder (W := W) (Fin.last m), HeaderMuxWire.enable), by simp⟩] u v =
            if u = Function.update v .enable (v .enable + v (.ladder (Fin.last m))) then 1 else 0 := by
        intro u v
        have h : nativeListMatrix [.cx ⟨(HeaderMuxWire.ladder (W := W) (Fin.last m), HeaderMuxWire.enable), by simp⟩] =
            (NativeLetter.cx ⟨(HeaderMuxWire.ladder (W := W) (Fin.last m), HeaderMuxWire.enable), by simp⟩).matrix := by
          simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
        rw [h]; exact cx_eval_local _ _ _ u v
      rw [Matrix.mul_apply, Finset.sum_eq_single (stateAt 0 g)]
      · rw [hcx1 f (stateAt 0 g), hcx0_inv, Matrix.mul_apply, Finset.sum_eq_single (stateAt m g)]
        · rw [hcx2 (stateAt m g) m_fin, hcx_en_inv, if_pos rfl, mul_one]
          have hb := htof_bwd m le_rfl (stateAt 0 g)
          rw [htake_full] at hb
          rw [hb, if_pos rfl, mul_one]
        · intro k _ hk; rw [hcx2 k m_fin, hcx_en_inv, if_neg hk, mul_zero]
        · simp
      · intro k _ hk
        rw [Matrix.mul_apply, Finset.sum_eq_single (stateAt m g)]
        · rw [hcx2 (stateAt m g) m_fin, hcx_en_inv, if_pos rfl, mul_one]
          have hb := htof_bwd m le_rfl k
          rw [htake_full] at hb
          rw [hb, if_neg hk, mul_zero]
        · intro l _ hl; rw [hcx2 l m_fin, hcx_en_inv, if_neg hl, mul_zero]
        · simp
      · simp

private def wireNoBody {W : Type} {k_hdr : ℕ} : HeaderMuxWire W k_hdr → Prop
  | .body _ => False
  | _ => True

private def letterNoBody {W : Type} {k_hdr : ℕ} : NativeLetter (HeaderMuxWire W k_hdr) → Prop
  | .single _ q => wireNoBody q
  | .cx p => wireNoBody p.val.1 ∧ wireNoBody p.val.2

private theorem placedGateToNative_no_body {W : Type} {k_hdr : ℕ}
    (pg : PlacedGate (HeaderMuxWire W k_hdr))
    (hpg : match pg with
      | .single _ q => wireNoBody q
      | .cx p => wireNoBody p.val.1 ∧ wireNoBody p.val.2) :
    ∀ gl ∈ placedGateToNative pg, letterNoBody gl := by
  cases pg with
  | cx p =>
    intro gl hgl
    simp only [placedGateToNative, List.mem_singleton] at hgl
    subst hgl; exact hpg
  | single g q =>
    cases g <;> intro gl hgl <;>
      simp only [placedGateToNative, List.mem_cons, List.not_mem_nil, or_false] at hgl <;>
      (rcases hgl with rfl | rfl | rfl | rfl <;> exact hpg)

private theorem nativeToffoliWord_no_body {W : Type} {k_hdr : ℕ}
    (c₁ c₂ t : HeaderMuxWire W k_hdr) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (hc1 : wireNoBody c₁) (hc2 : wireNoBody c₂) (ht : wireNoBody t) :
    ∀ gl ∈ nativeToffoliWord c₁ c₂ t h12 h1t h2t, letterNoBody gl := by
  intro gl hgl
  unfold nativeToffoliWord bohrToffoliWord at hgl
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hgl
  obtain ⟨pg, hpg, hmem⟩ := hgl
  refine placedGateToNative_no_body pg ?_ gl hmem
  rcases hpg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hc1 | exact hc2 | exact ht | exact ⟨hc1, hc2⟩ | exact ⟨hc1, ht⟩ | exact ⟨hc2, ht⟩

private theorem andLadderCompute_no_body {W : Type} (k_hdr : ℕ) :
    ∀ gl ∈ andLadderCompute (W := W) k_hdr, letterNoBody gl := by
  cases k_hdr with
  | zero =>
    exact placedGateToNative_no_body (.single .x .enable) trivial
  | succ r =>
    intro gl hgl
    simp only [andLadderCompute, List.mem_append, List.mem_singleton, List.mem_flatMap] at hgl
    rcases hgl with (rfl | ⟨j, _, hj⟩) | rfl
    · exact ⟨trivial, trivial⟩
    · exact nativeToffoliWord_no_body
        (.ladder j.castSucc) (.hdr j.succ) (.ladder j.succ)
        (by simp) (ladder_castSucc_ne_succ j) (by simp) trivial trivial trivial gl hj
    · exact ⟨trivial, trivial⟩

private theorem nativeList_body_indep {W : Type} [Fintype W] [DecidableEq W] {k_hdr : ℕ}
    (l : List (NativeLetter (HeaderMuxWire W k_hdr)))
    (hnob : ∀ gl ∈ l, letterNoBody gl) :
    ∀ (u v u' v' : Basis (HeaderMuxWire W k_hdr)),
      (∀ i, u (.hdr i) = u' (.hdr i)) → (∀ i, u (.ladder i) = u' (.ladder i)) →
      u .enable = u' .enable → u .ctAnc = u' .ctAnc →
      (∀ i, v (.hdr i) = v' (.hdr i)) → (∀ i, v (.ladder i) = v' (.ladder i)) →
      v .enable = v' .enable → v .ctAnc = v' .ctAnc →
      (∀ w, u (.body w) = v (.body w)) → (∀ w, u' (.body w) = v' (.body w)) →
      nativeListMatrix l u v = nativeListMatrix l u' v' := by
  induction l with
  | nil =>
    intro u v u' v' uh ul ue uc vh vl ve vc hbu hbu'
    simp only [nativeListMatrix, List.map_nil, placedWordMatrix, Matrix.one_apply]
    have hiff : (u = v) ↔ (u' = v') := by
      constructor <;> intro h <;> funext x <;> cases x with
      | hdr i => first | (rw [← uh, ← vh]; exact congrFun h _) | (rw [uh, vh]; exact congrFun h _)
      | ladder i => first | (rw [← ul, ← vl]; exact congrFun h _) | (rw [ul, vl]; exact congrFun h _)
      | enable => first | (rw [← ue, ← ve]; exact congrFun h _) | (rw [ue, ve]; exact congrFun h _)
      | ctAnc => first | (rw [← uc, ← vc]; exact congrFun h _) | (rw [uc, vc]; exact congrFun h _)
      | body w => first | exact hbu' w | exact hbu w
    by_cases huv : u = v
    · rw [if_pos huv, if_pos (hiff.mp huv)]
    · rw [if_neg huv, if_neg (fun h => huv (hiff.mpr h))]
  | cons gl tl ih_l =>
    intro u v u' v' uh ul ue uc vh vl ve vc hbu hbu'
    have hgl : letterNoBody gl := hnob gl (List.mem_cons_self ..)
    have htl_nob : ∀ x ∈ tl, letterNoBody x := fun x hx => hnob x (List.mem_cons_of_mem gl hx)
    have hstep_single (w1 : HeaderMuxWire W k_hdr) (hw1 : wireNoBody w1)
        (U : CMatrix Qubit Qubit) (a b a' b' : Basis (HeaderMuxWire W k_hdr))
        (ah : ∀ i, a (.hdr i) = a' (.hdr i)) (al : ∀ i, a (.ladder i) = a' (.ladder i))
        (ae : a .enable = a' .enable) (ac : a .ctAnc = a' .ctAnc)
        (bh : ∀ i, b (.hdr i) = b' (.hdr i)) (bl : ∀ i, b (.ladder i) = b' (.ladder i))
        (be : b .enable = b' .enable) (bc : b .ctAnc = b' .ctAnc)
        (hab : ∀ w, a (.body w) = b (.body w)) (hab' : ∀ w, a' (.body w) = b' (.body w)) :
        singleLift w1 U a b = singleLift w1 U a' b' := by
      rw [singleLift_eval_local, singleLift_eval_local]
      have hiff : (∀ x, x ≠ w1 → a x = b x) ↔ (∀ x, x ≠ w1 → a' x = b' x) := by
        constructor <;> intro h x hx <;> cases x with
        | hdr i => first | (rw [← ah, ← bh]; exact h _ hx) | (rw [ah, bh]; exact h _ hx)
        | ladder i => first | (rw [← al, ← bl]; exact h _ hx) | (rw [al, bl]; exact h _ hx)
        | enable => first | (rw [← ae, ← be]; exact h _ hx) | (rw [ae, be]; exact h _ hx)
        | ctAnc => first | (rw [← ac, ← bc]; exact h _ hx) | (rw [ac, bc]; exact h _ hx)
        | body w => first | exact hab' w | exact hab w
      have hval : a w1 = a' w1 ∧ b w1 = b' w1 := by
        cases w1 with
        | hdr i => exact ⟨ah i, bh i⟩
        | ladder i => exact ⟨al i, bl i⟩
        | enable => exact ⟨ae, be⟩
        | ctAnc => exact ⟨ac, bc⟩
        | body _ => exact hw1.elim
      by_cases h1 : ∀ x, x ≠ w1 → a x = b x
      · rw [if_pos h1, if_pos (hiff.mp h1), hval.1, hval.2]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
    have hstep_body_inv (a b : Basis (HeaderMuxWire W k_hdr))
        (hnb : ¬ ∀ w, a (.body w) = b (.body w)) :
        gl.matrix a b = 0 := by
      cases gl with
      | single sg q =>
        cases q with
        | body _ => exact hgl.elim
        | _ =>
          change singleLift _ sg.toOne.matrix a b = 0
          rw [singleLift_eval_local, if_neg (fun h => hnb fun w => h (.body w) (by simp))]
      | cx p =>
        rcases p with ⟨⟨c, t⟩, hct⟩
        have ht_nb : ∀ w, t ≠ .body w := fun w ht => by subst ht; exact hgl.2.elim
        rw [cx_eval_local, if_neg]
        intro h; apply hnb; intro w
        have hw := congrFun h (.body w)
        rw [Function.update_of_ne (fun he => ht_nb w he.symm)] at hw
        exact hw
    rw [show gl :: tl = [gl] ++ tl from rfl, native_list_append, Matrix.mul_apply, Matrix.mul_apply]
    have hgl_eq : nativeListMatrix [gl] = gl.matrix := by
      simp [nativeListMatrix, placedWordMatrix, NativeLetter.matrix]
    rw [hgl_eq]
    let e : Basis (HeaderMuxWire W k_hdr) ≃ Basis (HeaderMuxWire W k_hdr) :=
      { toFun := fun k => fun x => match x with
          | .body w => k (.body w) + v (.body w) + v' (.body w)
          | x => k x
        invFun := fun k => fun x => match x with
          | .body w => k (.body w) + v (.body w) + v' (.body w)
          | x => k x
        left_inv := fun k => funext fun x => by
          cases x with
          | body w =>
            dsimp only
            generalize k (.body w) = a; generalize v (.body w) = b1; generalize v' (.body w) = b2
            fin_cases a <;> fin_cases b1 <;> fin_cases b2 <;> rfl
          | _ => rfl
        right_inv := fun k => funext fun x => by
          cases x with
          | body w =>
            dsimp only
            generalize k (.body w) = a; generalize v (.body w) = b1; generalize v' (.body w) = b2
            fin_cases a <;> fin_cases b1 <;> fin_cases b2 <;> rfl
          | _ => rfl }
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkb : ∀ w, k (.body w) = v (.body w)
    · have hkb' : ∀ w, e k (.body w) = v' (.body w) := fun w => by
        simp only [e, Equiv.coe_fn_mk, hkb w]
        generalize v (.body w) = a; generalize v' (.body w) = b2
        fin_cases a <;> fin_cases b2 <;> rfl
      have htl_eq := ih_l htl_nob u k u' (e k) uh ul ue uc
        (fun _ => rfl) (fun _ => rfl) rfl rfl
        (fun w => (hbu w).trans (hkb w).symm) (fun w => (hbu' w).trans (hkb' w).symm)
      have hgl_entry : gl.matrix k v = gl.matrix (e k) v' := by
        cases gl with
        | single sg q =>
          exact hstep_single q hgl sg.toOne.matrix k v (e k) v'
            (fun _ => rfl) (fun _ => rfl) rfl rfl vh vl ve vc hkb hkb'
        | cx p =>
          rcases p with ⟨⟨c, t⟩, hct⟩
          have hc_nb : ∀ w, c ≠ .body w := fun w hc => by subst hc; exact hgl.1.elim
          have ht_nb : ∀ w, t ≠ .body w := fun w ht => by subst ht; exact hgl.2.elim
          rw [cx_eval_local, cx_eval_local]
          have hvc : v c = v' c := by
            cases c with
            | hdr i => exact vh i
            | ladder i => exact vl i
            | enable => exact ve
            | ctAnc => exact vc
            | body w => exact (hc_nb w rfl).elim
          have hvt : v t = v' t := by
            cases t with
            | hdr i => exact vh i
            | ladder i => exact vl i
            | enable => exact ve
            | ctAnc => exact vc
            | body w => exact (ht_nb w rfl).elim
          have he_nb : ∀ x, (∀ w, x ≠ .body w) → e k x = k x := fun x hx => by
            cases x with
            | body w => exact (hx w rfl).elim
            | _ => rfl
          have hiff : (k = Function.update v t (v t + v c)) ↔
              (e k = Function.update v' t (v' t + v' c)) := by
            constructor <;> intro h <;> funext x
            · by_cases hxt : x = t
              · subst x
                have hx := congrFun h t
                simp only [Function.update_self] at hx ⊢
                rw [he_nb t ht_nb, hx, hvt, hvc]
              · rw [Function.update_of_ne hxt]
                cases x with
                | body w => exact hkb' w
                | hdr i =>
                  have hx := congrFun h (.hdr i); rw [Function.update_of_ne hxt] at hx
                  exact hx.trans (vh i)
                | ladder i =>
                  have hx := congrFun h (.ladder i); rw [Function.update_of_ne hxt] at hx
                  exact hx.trans (vl i)
                | enable =>
                  have hx := congrFun h .enable; rw [Function.update_of_ne hxt] at hx
                  exact hx.trans ve
                | ctAnc =>
                  have hx := congrFun h .ctAnc; rw [Function.update_of_ne hxt] at hx
                  exact hx.trans vc
            · by_cases hxt : x = t
              · subst x
                have hx := congrFun h t
                simp only [Function.update_self] at hx ⊢
                rw [← he_nb t ht_nb, hx, hvt, hvc]
              · rw [Function.update_of_ne hxt]
                cases x with
                | body w => exact hkb w
                | hdr i =>
                  have hx := congrFun h (.hdr i); rw [Function.update_of_ne hxt] at hx
                  exact hx.trans (vh i).symm
                | ladder i =>
                  have hx := congrFun h (.ladder i); rw [Function.update_of_ne hxt] at hx
                  exact hx.trans (vl i).symm
                | enable =>
                  have hx := congrFun h .enable; rw [Function.update_of_ne hxt] at hx
                  exact hx.trans ve.symm
                | ctAnc =>
                  have hx := congrFun h .ctAnc; rw [Function.update_of_ne hxt] at hx
                  exact hx.trans vc.symm
          by_cases hc1 : k = Function.update v t (v t + v c)
          · rw [if_pos hc1, if_pos (hiff.mp hc1)]
          · rw [if_neg hc1, if_neg (fun h => hc1 (hiff.mpr h))]
      rw [htl_eq, hgl_entry]
    · have hkb' : ¬ ∀ w, e k (.body w) = v' (.body w) := fun h => hkb fun w => by
        have hw := h w; simp only [e, Equiv.coe_fn_mk] at hw
        have h3 : ∀ a b1 b2 : Qubit, a + b1 + b2 = b2 → a = b1 := by decide
        exact h3 _ _ _ hw
      rw [hstep_body_inv k v hkb, hstep_body_inv (e k) v' hkb', mul_zero, mul_zero]

/-- Exact matrix action and gate-count bound for a single compiled branch `compileHeaderBranch`. -/
theorem compileHeaderBranch_exact_action {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (b : Fin k_hdr → Bool) (prog : List (NativeLetter W))
    (f g : Basis (HeaderMuxWire W k_hdr)) (hclean : headerAncillasClean g) :
    (compileHeaderBranch k_hdr b prog).length ≤ 57 * prog.length + 64 * k_hdr + 8 ∧
    nativeListMatrix (compileHeaderBranch k_hdr b prog) f g =
      if (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f then
        (if headerReadBits g = b then
          nativeListMatrix prog (fun w => f (.body w)) (fun w => g (.body w))
         else if (fun w => f (.body w)) = (fun w => g (.body w)) then 1 else 0)
      else 0 := by
  obtain ⟨hflen, hflip, hfinv⟩ := headerFlipWord_perm (W := W) k_hdr b
  obtain ⟨hlc, hlu, hlad⟩ := andLadder_compute_uncompute (W := W) k_hdr
  have hclen := controlledNativeList_length_le k_hdr prog
  have hlen : (compileHeaderBranch k_hdr b prog).length ≤ 57 * prog.length + 64 * k_hdr + 8 := by
    unfold compileHeaderBranch
    simp only [List.length_append]
    omega
  refine ⟨hlen, ?_⟩
  let σ (u : Basis (HeaderMuxWire W k_hdr)) : Basis (HeaderMuxWire W k_hdr) :=
    fun x => match x with
      | .hdr i => if b i then u (.hdr i) else u (.hdr i) + 1
      | x => u x
  have hclean_σ : headerAncillasClean (σ g) := hclean
  obtain ⟨m, hm_hdr, hm_ct, hm_body, hm_en, hm_c, hm_u⟩ := hlad (σ g) hclean_σ
  have hm_en_iff : (∀ i, σ g (.hdr i) = 1) ↔ headerReadBits g = b := by
    constructor
    · intro h; funext i
      have hi := h i; dsimp only [σ] at hi; unfold headerReadBits
      cases hbi : b i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hi
        have h0 : g (.hdr i) = 0 := by generalize g (.hdr i) = v at hi ⊢; fin_cases v <;> simp_all
        simp [h0]
      · simp only [hbi, ↓reduceIte] at hi; simp [hi]
    · intro h i; dsimp only [σ]
      have hi := congrFun h i; unfold headerReadBits at hi
      cases hbi : b i
      · simp only [hbi, decide_eq_false_iff_not] at hi
        have h0 : g (.hdr i) = 0 := by generalize g (.hdr i) = v at hi ⊢; fin_cases v <;> simp_all
        simp [h0]
      · simp only [hbi, decide_eq_true_eq] at hi; simp [hi]
  -- Evaluate the 5-stage product: flip * uncompute * controlledProg * compute * flip
  unfold compileHeaderBranch
  rw [native_list_append, native_list_append, native_list_append, native_list_append]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ g)]
  · rw [hflip (σ g) g, if_pos rfl, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single m]
    · rw [hm_c m, if_pos rfl, mul_one]
      -- Now evaluate (flip * uncompute * controlledProg) f m
      rw [Matrix.mul_apply]
      -- In (flip * uncompute) f k, only k = m_with_body_f contributes!
      let m_of (bf : Basis W) : Basis (HeaderMuxWire W k_hdr)
        | .hdr i => m (.hdr i)
        | .ladder i => m (.ladder i)
        | .enable => m .enable
        | .ctAnc => 0
        | .body w => bf w
      have hprog_eval (k : Basis (HeaderMuxWire W k_hdr)) :
          nativeListMatrix (controlledNativeList k_hdr prog) k m =
            if (∀ i, k (.hdr i) = m (.hdr i)) ∧ (∀ i, k (.ladder i) = m (.ladder i)) ∧
                k .enable = m .enable ∧ k .ctAnc = 0 then
              (if m .enable = 0 then (if (fun w => k (.body w)) = (fun w => m (.body w)) then 1 else 0)
               else nativeListMatrix prog (fun w => k (.body w)) (fun w => m (.body w)))
            else 0 := controlledNativeList_exact_action k_hdr prog k m hm_ct
      -- Sum over k reduces to k = m_of bf
      have hsum_k :
          (∑ k : Basis (HeaderMuxWire W k_hdr),
            (nativeListMatrix (headerFlipWord (W := W) k_hdr b) * nativeListMatrix (andLadderUncompute (W := W) k_hdr)) f k *
              nativeListMatrix (controlledNativeList k_hdr prog) k m) =
          ∑ bf : Basis W,
            (nativeListMatrix (headerFlipWord (W := W) k_hdr b) * nativeListMatrix (andLadderUncompute (W := W) k_hdr)) f (m_of bf) *
              (if m .enable = 0 then (if bf = (fun w => g (.body w)) then 1 else 0)
               else nativeListMatrix prog bf (fun w => g (.body w))) := by
        have hinj : Function.Injective m_of := fun b1 b2 h => funext fun w => congrFun h (.body w)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image m_of))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_congr rfl fun bf _ => ?_
          rw [hprog_eval (m_of bf)]
          have hmb : (fun w => m (.body w)) = (fun w => g (.body w)) := funext hm_body
          simp [m_of, hmb]
        · intro k _ hk
          rw [hprog_eval k]
          by_cases hkc : (∀ i, k (.hdr i) = m (.hdr i)) ∧ (∀ i, k (.ladder i) = m (.ladder i)) ∧
              k .enable = m .enable ∧ k .ctAnc = 0
          · exfalso; apply hk
            refine Finset.mem_image.mpr ⟨fun w => k (.body w), Finset.mem_univ _, ?_⟩
            funext x; cases x with
            | hdr i => exact (hkc.1 i).symm
            | ladder i => exact (hkc.2.1 i).symm
            | enable => exact hkc.2.2.1.symm
            | ctAnc => exact hkc.2.2.2.symm
            | body w => rfl
          · rw [if_neg hkc, mul_zero]
      rw [hsum_k]
      -- Evaluate (flip * uncompute) f (m_of bf) via andLadder_compute_uncompute on g_of bf!
      let g_of (bf : Basis W) : Basis (HeaderMuxWire W k_hdr)
        | .hdr i => g (.hdr i)
        | .ladder _ => 0
        | .enable => 0
        | .ctAnc => 0
        | .body w => bf w
      have hfu_eval (bf : Basis W) :
          (nativeListMatrix (headerFlipWord (W := W) k_hdr b) * nativeListMatrix (andLadderUncompute (W := W) k_hdr)) f (m_of bf) =
            if f = g_of bf then 1 else 0 := by
        have hclean_bf : headerAncillasClean (σ (g_of bf)) := ⟨fun _ => rfl, rfl, rfl⟩
        obtain ⟨m', hm'_hdr, hm'_ct, hm'_body, hm'_en, hm'_c, hm'_u⟩ := hlad (σ (g_of bf)) hclean_bf
        -- Show m' = m_of bf because andLadderCompute never reads or alters .body wires
        have hm'_eq : m' = m_of bf := by
          have heq1 := nativeList_body_indep (andLadderCompute (W := W) k_hdr)
            (andLadderCompute_no_body k_hdr) m (σ g) (m_of bf) (σ (g_of bf))
            (fun _ => rfl) (fun _ => rfl) rfl hm_ct
            (fun _ => rfl) hclean.1 hclean.2.1 hclean.2.2 hm_body (fun _ => rfl)
          rw [hm_c m, if_pos rfl, hm'_c (m_of bf)] at heq1
          by_contra hne
          rw [if_neg (Ne.symm hne)] at heq1
          exact one_ne_zero heq1
        rw [← hm'_eq, Matrix.mul_apply, Finset.sum_eq_single (σ (g_of bf))]
        · rw [hm'_u, if_pos rfl, mul_one, hflip f (σ (g_of bf)), hfinv]
        · intro k _ hk; rw [hm'_u k, if_neg hk, mul_zero]
        · simp
      simp_rw [hfu_eval]
      by_cases hfc : (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f
      · rw [if_pos hfc, Finset.sum_eq_single (fun w => f (.body w))]
        · have hfeq : f = g_of (fun w => f (.body w)) := by
            funext x; cases x with
            | hdr i => exact hfc.1 i
            | ladder i => exact hfc.2.1 i
            | enable => exact hfc.2.2.1
            | ctAnc => exact hfc.2.2.2
            | body w => rfl
          rw [if_pos hfeq, one_mul, hm_en]
          by_cases hmatch : headerReadBits g = b
          · rw [if_pos hmatch, if_pos (hm_en_iff.mpr hmatch), if_neg (by decide : (1 : Qubit) ≠ 0)]
          · rw [if_neg hmatch, if_neg (fun h => hmatch (hm_en_iff.mp h)), if_pos rfl]
        · intro bf _ hbf
          have hne : f ≠ g_of bf := fun h => hbf (funext fun w => (congrFun h (.body w)).symm)
          rw [if_neg hne, zero_mul]
        · simp
      · rw [if_neg hfc]
        refine Finset.sum_eq_zero fun bf _ => ?_
        have hne : f ≠ g_of bf := fun h => hfc (by
          rw [h]; exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩)
        rw [if_neg hne, zero_mul]
    · intro k _ hk; rw [hm_c k, if_neg hk, mul_zero]
    · simp
  · intro k _ hk; rw [hflip k g, if_neg hk, mul_zero]
  · simp

/-- **CQ Classical-Header Multiplexer Compiler Theorem (`prop:instance` (iii)):**
For ANY header bit count `k_hdr`, ANY finite workspace `W` with per-branch gate cap `G_0` and
ancilla count `a_0`, and ANY table of `2^{k_hdr}` native `{H, S, T, CX}` programs
`prog : (Fin k_hdr → Bool) → List (NativeLetter W)` of length `≤ G_0`:
1. The compiled multiplexed circuit `compileHeaderMux k_hdr prog` is a literal strict `{H, S, T, CX}`
   native word on `HeaderMuxWire W k_hdr` with length AND `T`-count at most
   `2^{k_hdr} * (57 * G_0 + 64 * k_hdr + 8) ≤ fixedProgramGateCap G_0 k_hdr`;
2. Total fresh ancilla count `a_0 + k_hdr + 2 ≤ fixedProgramAncillaCap h k_hdr` whenever
   `a_0 ≤ 3 * h + k_hdr + 30`;
3. **Exact unitary multiplexer semantics:** on EVERY basis state `g` with clean ancillas
   (`headerAncillasClean g`), `nativeListMatrix (compileHeaderMux k_hdr prog)` preserves the
   classical header bits and all clean ancillas identically and applies `nativeListMatrix (prog (headerReadBits g))`
   to the target wires `W` with ZERO compilation error! -/
theorem cq_header_multiplexer_compiler_exact
    {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr G_0 h a_0 : ℕ) (ha0 : a_0 ≤ 3 * h + k_hdr + 30)
    (prog : (Fin k_hdr → Bool) → List (NativeLetter W))
    (hprog_len : ∀ b, (prog b).length ≤ G_0) :
    (compileHeaderMux k_hdr prog).length ≤ 2 ^ k_hdr * (57 * G_0 + 64 * k_hdr + 8) ∧
    (compileHeaderMux k_hdr prog).length ≤ fixedProgramGateCap G_0 k_hdr ∧
    bohrNativeTCount (compileHeaderMux k_hdr prog) ≤ fixedProgramGateCap G_0 k_hdr ∧
    a_0 + k_hdr + 2 ≤ fixedProgramAncillaCap h k_hdr ∧
    (∀ f g : Basis (HeaderMuxWire W k_hdr), headerAncillasClean g →
      nativeListMatrix (compileHeaderMux k_hdr prog) f g =
        if (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f then
          nativeListMatrix (prog (headerReadBits g)) (fun w => f (.body w)) (fun w => g (.body w))
        else 0) := by
  have hcard_list : ((Finset.univ : Finset (Fin k_hdr → Bool)).toList).length = 2 ^ k_hdr := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hlen1 : (compileHeaderMux k_hdr prog).length ≤ 2 ^ k_hdr * (57 * G_0 + 64 * k_hdr + 8) := by
    unfold compileHeaderMux
    have hf := flatMap_length_le (Finset.univ : Finset (Fin k_hdr → Bool)).toList
      (fun b => compileHeaderBranch k_hdr b (prog b)) (57 * G_0 + 64 * k_hdr + 8)
      (fun b _ => by
        dsimp only
        have hb := (compileHeaderBranch_exact_action k_hdr b (prog b) (fun _ => 0) (fun _ => 0)
          ⟨fun _ => rfl, rfl, rfl⟩).1
        have hpg := hprog_len b
        omega)
    rwa [hcard_list] at hf
  have hlen2 : (compileHeaderMux k_hdr prog).length ≤ fixedProgramGateCap G_0 k_hdr := by
    unfold fixedProgramGateCap
    exact hlen1.trans (Nat.mul_le_mul_left _ (by omega))
  have hT : bohrNativeTCount (compileHeaderMux k_hdr prog) ≤ fixedProgramGateCap G_0 k_hdr :=
    (List.countP_le_length).trans hlen2
  have hanc : a_0 + k_hdr + 2 ≤ fixedProgramAncillaCap h k_hdr := by
    unfold fixedProgramAncillaCap; omega
  -- Prove exact unitary action by induction on any Nodup list of header branches
  have hgen : ∀ (l : List (Fin k_hdr → Bool)), l.Nodup →
      ∀ f g : Basis (HeaderMuxWire W k_hdr), headerAncillasClean g →
        nativeListMatrix (l.flatMap fun b => compileHeaderBranch k_hdr b (prog b)) f g =
          if (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f then
            (if headerReadBits g ∈ l then
              nativeListMatrix (prog (headerReadBits g)) (fun w => f (.body w)) (fun w => g (.body w))
             else if (fun w => f (.body w)) = (fun w => g (.body w)) then 1 else 0)
          else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ f g hclean
      simp only [List.flatMap_nil, nativeListMatrix, List.map_nil, placedWordMatrix,
        Matrix.one_apply, List.not_mem_nil, ↓reduceIte]
      by_cases hfc : (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f
      · rw [if_pos hfc]
        have hiff : (f = g) ↔ ((fun w => f (.body w)) = (fun w => g (.body w))) := by
          constructor
          · intro h; subst h; rfl
          · intro hb; funext x; cases x with
            | hdr i => exact hfc.1 i
            | ladder i => exact hfc.2.1 i |>.trans (hclean.1 i).symm
            | enable => exact hfc.2.2.1.trans hclean.2.1.symm
            | ctAnc => exact hfc.2.2.2.trans hclean.2.2.symm
            | body w => exact congrFun hb w
        by_cases hb : (fun w => f (.body w)) = (fun w => g (.body w))
        · rw [if_pos hb, if_pos (hiff.mpr hb)]
        · rw [if_neg hb, if_neg (fun h => hb (hiff.mp h))]
      · rw [if_neg hfc, if_neg]
        intro h; subst h; exact hfc ⟨fun _ => rfl, hclean⟩
    | cons b tl ih =>
      intro hnd f g hclean
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, native_list_append, Matrix.mul_apply]
      let g_of (bk : Basis W) : Basis (HeaderMuxWire W k_hdr)
        | .hdr i => g (.hdr i)
        | .ladder _ => 0
        | .enable => 0
        | .ctAnc => 0
        | .body w => bk w
      have hsum_red :
          (∑ k : Basis (HeaderMuxWire W k_hdr),
            nativeListMatrix (tl.flatMap fun b' => compileHeaderBranch k_hdr b' (prog b')) f k *
              nativeListMatrix (compileHeaderBranch k_hdr b (prog b)) k g) =
          ∑ bk : Basis W,
            nativeListMatrix (tl.flatMap fun b' => compileHeaderBranch k_hdr b' (prog b')) f (g_of bk) *
              (if headerReadBits g = b then
                nativeListMatrix (prog b) bk (fun w => g (.body w))
               else if bk = (fun w => g (.body w)) then 1 else 0) := by
        have hinj : Function.Injective g_of := fun b1 b2 h => funext fun w => congrFun h (.body w)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g_of))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_congr rfl fun bk _ => ?_
          rw [(compileHeaderBranch_exact_action k_hdr b (prog b) (g_of bk) g hclean).2]
          simp [g_of, headerAncillasClean]
        · intro k _ hk
          rw [(compileHeaderBranch_exact_action k_hdr b (prog b) k g hclean).2]
          by_cases hkc : (∀ i, k (.hdr i) = g (.hdr i)) ∧ headerAncillasClean k
          · exfalso; apply hk
            refine Finset.mem_image.mpr ⟨fun w => k (.body w), Finset.mem_univ _, ?_⟩
            funext x; cases x with
            | hdr i => exact (hkc.1 i).symm
            | ladder i => exact (hkc.2.1 i).symm
            | enable => exact hkc.2.2.1.symm
            | ctAnc => exact hkc.2.2.2.symm
            | body w => rfl
          · rw [if_neg hkc, mul_zero]
      rw [hsum_red]
      have htl_eval (bk : Basis W) :
          nativeListMatrix (tl.flatMap fun b' => compileHeaderBranch k_hdr b' (prog b')) f (g_of bk) =
            if (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f then
              (if headerReadBits g ∈ tl then
                nativeListMatrix (prog (headerReadBits g)) (fun w => f (.body w)) bk
               else if (fun w => f (.body w)) = bk then 1 else 0)
            else 0 := by
        have hrb : headerReadBits (g_of bk) = headerReadBits g := rfl
        simpa [g_of, hrb] using ih hnd.2 f (g_of bk) ⟨fun _ => rfl, rfl, rfl⟩
      simp_rw [htl_eval]
      by_cases hfc : (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f
      · rw [if_pos hfc]; simp only [if_pos hfc]
        by_cases hgb : headerReadBits g = b
        · have hnot_tl : headerReadBits g ∉ tl := by rw [hgb]; exact hnd.1
          rw [if_pos (List.mem_cons.mpr (Or.inl hgb))]
          simp only [if_pos hgb, if_neg hnot_tl]
          rw [Finset.sum_eq_single (fun w => f (.body w))]
          · simp [hgb]
          · intro bk _ hbk; simp [Ne.symm hbk]
          · simp
        · simp only [if_neg hgb]
          have hmem_iff : (headerReadBits g ∈ b :: tl) ↔ (headerReadBits g ∈ tl) := by
            simp [hgb]
          rw [if_congr hmem_iff rfl rfl]
          rw [Finset.sum_eq_single (fun w => g (.body w))]
          · simp
          · intro bk _ hbk; simp [hbk]
          · simp
      · rw [if_neg hfc]; simp [hfc]
  refine ⟨hlen1, hlen2, hT, hanc, fun f g hclean => ?_⟩
  have hfull := hgen (Finset.univ : Finset (Fin k_hdr → Bool)).toList (Finset.nodup_toList _) f g hclean
  have hmem : headerReadBits g ∈ (Finset.univ : Finset (Fin k_hdr → Bool)).toList := by simp
  simpa [compileHeaderMux, hmem] using hfull

/-- Scratch wires of `HeaderMuxWire W k_hdr`: classical header bits (`k_hdr`), AND-ladder (`k_hdr`),
enable (`false`), and controlled-T ancilla (`true`). Total cardinality: `2 * k_hdr + 2`. -/
abbrev HeaderMuxScratch (k_hdr : ℕ) := Fin k_hdr ⊕ Fin k_hdr ⊕ Bool

/-- Combine a scratch basis configuration and a body basis configuration into a basis state of
`HeaderMuxWire W k_hdr`. -/
def muxCombine {W : Type} {k_hdr : ℕ} (s : Basis (HeaderMuxScratch k_hdr)) (u : Basis W) :
    Basis (HeaderMuxWire W k_hdr)
  | .hdr i => s (Sum.inl i)
  | .ladder i => s (Sum.inr (Sum.inl i))
  | .enable => s (Sum.inr (Sum.inr false))
  | .ctAnc => s (Sum.inr (Sum.inr true))
  | .body w => u w

/-- Extract the scratch-wire basis configuration from a basis state of `HeaderMuxWire W k_hdr`. -/
def muxSplitScratch {W : Type} {k_hdr : ℕ} (g : Basis (HeaderMuxWire W k_hdr)) :
    Basis (HeaderMuxScratch k_hdr)
  | Sum.inl i => g (.hdr i)
  | Sum.inr (Sum.inl i) => g (.ladder i)
  | Sum.inr (Sum.inr false) => g .enable
  | Sum.inr (Sum.inr true) => g .ctAnc

private lemma muxCombine_split {W : Type} {k_hdr : ℕ} (g : Basis (HeaderMuxWire W k_hdr)) :
    muxCombine (muxSplitScratch g) (fun w => g (.body w)) = g := by
  funext x; cases x <;> rfl

private lemma muxSplitScratch_combine {W : Type} {k_hdr : ℕ}
    (s : Basis (HeaderMuxScratch k_hdr)) (u : Basis W) :
    muxSplitScratch (muxCombine s u) = s := by
  funext x
  rcases x with i | (i | b)
  · rfl
  · rfl
  · cases b <;> rfl

private lemma muxCombine_injective {W : Type} {k_hdr : ℕ}
    {s₁ s₂ : Basis (HeaderMuxScratch k_hdr)} {u₁ u₂ : Basis W}
    (h : muxCombine s₁ u₁ = muxCombine s₂ u₂) : s₁ = s₂ ∧ u₁ = u₂ := by
  constructor
  · rw [← muxSplitScratch_combine s₁ u₁, ← muxSplitScratch_combine s₂ u₂, h]
  · funext w; exact congrFun h (.body w)

/-- Classical header basis state `|b⟩` on `.hdr` and clean `|0⟩` on all `k_hdr + 2` multiplexer
ancillas (`.ladder`, `.enable`, `.ctAnc`). -/
def muxHeaderCleanScratch (k_hdr : ℕ) (b : Fin k_hdr → Bool) : Basis (HeaderMuxScratch k_hdr)
  | Sum.inl i => if b i then 1 else 0
  | Sum.inr _ => 0

private lemma muxHeaderCleanScratch_clean {W : Type} {k_hdr : ℕ} (b : Fin k_hdr → Bool) (u : Basis W) :
    headerAncillasClean (muxCombine (muxHeaderCleanScratch k_hdr b) u) :=
  ⟨fun _ => rfl, rfl, rfl⟩

private lemma muxHeaderCleanScratch_readBits {W : Type} {k_hdr : ℕ} (b : Fin k_hdr → Bool) (u : Basis W) :
    headerReadBits (muxCombine (muxHeaderCleanScratch k_hdr b) u) = b := by
  funext i
  unfold headerReadBits muxCombine muxHeaderCleanScratch
  cases hbi : b i <;> simp [hbi]

/-- Preparation isometry appending the classical header `|b⟩` and `k_hdr + 2` clean `|0⟩`
multiplexer ancillas onto a body register `W`. -/
def muxPrepMatrix {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (b : Fin k_hdr → Bool) :
    CMatrix (Basis (HeaderMuxWire W k_hdr)) (Basis W) :=
  fun g u => if g = muxCombine (muxHeaderCleanScratch k_hdr b) u then 1 else 0

private lemma muxPrepMatrix_isometry {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (b : Fin k_hdr → Bool) :
    (muxPrepMatrix (W := W) k_hdr b)ᴴ * muxPrepMatrix (W := W) k_hdr b = 1 := by
  ext u₁ u₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (muxCombine (muxHeaderCleanScratch k_hdr b) u₂)]
  · simp only [muxPrepMatrix, Matrix.conjTranspose_apply, if_true, mul_one]
    by_cases h : u₁ = u₂
    · subst h; simp
    · rw [if_neg h, if_neg (fun heq => h (muxCombine_injective heq).2.symm), star_zero]
  · intro g _ hg
    simp only [muxPrepMatrix, if_neg hg, mul_zero]
  · simp

/-- Partial-trace Kraus family discarding all `2 * k_hdr + 2` header and multiplexer-ancilla wires
from `HeaderMuxWire W k_hdr` back to the body register `W`. -/
def muxDiscardKraus {W : Type} [Fintype W] [DecidableEq W] (k_hdr : ℕ) :
    KrausFamily (Basis (HeaderMuxWire W k_hdr)) (Basis W) (Basis (HeaderMuxScratch k_hdr)) where
  op s := fun f g => if g = muxCombine s f then 1 else 0
  complete := by
    ext g₁ g₂
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm (s : Basis (HeaderMuxScratch k_hdr)) :
        let A : CMatrix (Basis W) (Basis (HeaderMuxWire W k_hdr)) :=
          fun f g => if g = muxCombine s f then 1 else 0
        (Aᴴ * A) g₁ g₂ =
        if g₁ = g₂ ∧ muxSplitScratch g₂ = s then 1 else 0 := by
      intro A
      rw [Matrix.mul_apply, Finset.sum_eq_single (fun w => g₂ (.body w))]
      · simp only [A, Matrix.conjTranspose_apply]
        by_cases h2 : g₂ = muxCombine s (fun w => g₂ (.body w))
        · have hs : muxSplitScratch g₂ = s := by
            rw [h2, muxSplitScratch_combine]
          rw [if_pos h2, mul_one]
          by_cases h12 : g₁ = g₂
          · subst h12; rw [if_pos h2, if_pos ⟨rfl, hs⟩, star_one]
          · have h1ne : g₁ ≠ muxCombine s (fun w => g₂ (.body w)) := by rwa [← h2]
            rw [if_neg h1ne, if_neg (fun h => h12 h.1), star_zero]
        · have hsne : muxSplitScratch g₂ ≠ s := fun hs =>
            h2 (by rw [← hs, muxCombine_split])
          rw [if_neg h2, mul_zero, if_neg (fun h => hsne h.2)]
      · intro f _ hf
        have hne : g₂ ≠ muxCombine s f := fun h =>
          hf (funext fun w => (congrFun h (.body w)).symm)
        simp only [A, if_neg hne, mul_zero]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single (muxSplitScratch g₂)]
    · by_cases h12 : g₁ = g₂
      · rw [if_pos h12, if_pos ⟨h12, rfl⟩]
      · rw [if_neg h12, if_neg (fun h => h12 h.1)]
    · intro s _ hs; rw [if_neg (fun h => hs h.2.symm)]
    · simp

open Classical in
/-- Exact Kraus-operator reduction of the compiled classical-header multiplexer `compileHeaderMux`:
discarding the `2 * k_hdr + 2` header+ancilla wires produces `nativeListMatrix (prog b)` on the
unique matching scratch outcome `s = muxHeaderCleanScratch k_hdr b`, and `0` on every other
scratch outcome `s ≠ muxHeaderCleanScratch k_hdr b`. -/
theorem muxDiscard_compileHeaderMux_muxPrep
    {W : Type} [Fintype W] [DecidableEq W]
    (k_hdr : ℕ) (b : Fin k_hdr → Bool)
    (prog : (Fin k_hdr → Bool) → List (NativeLetter W))
    (s : Basis (HeaderMuxScratch k_hdr)) :
    (muxDiscardKraus (W := W) k_hdr).op s *
      nativeListMatrix (compileHeaderMux k_hdr prog) *
      muxPrepMatrix (W := W) k_hdr b =
    if s = muxHeaderCleanScratch k_hdr b then nativeListMatrix (prog b) else 0 := by
  have hact := (cq_header_multiplexer_compiler_exact k_hdr
    (Finset.univ.sup fun b' => (prog b').length) 0 0 (by omega) prog
    (fun b' => Finset.le_sup (f := fun b' => (prog b').length) (Finset.mem_univ b'))).2.2.2.2
  ext f u
  rw [Matrix.mul_apply, Finset.sum_eq_single (muxCombine (muxHeaderCleanScratch k_hdr b) u)]
  · simp only [muxPrepMatrix, if_true, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (muxCombine s f)]
    · simp only [muxDiscardKraus, if_true, one_mul]
      rw [hact (muxCombine s f) (muxCombine (muxHeaderCleanScratch k_hdr b) u)
        (muxHeaderCleanScratch_clean b u)]
      rw [muxHeaderCleanScratch_readBits]
      have hcond : ((∀ i, muxCombine s f (.hdr i) =
          muxCombine (muxHeaderCleanScratch k_hdr b) u (.hdr i)) ∧
          headerAncillasClean (muxCombine s f)) ↔ s = muxHeaderCleanScratch k_hdr b := by
        constructor
        · rintro ⟨hhdr, hlad, hen, hct⟩
          funext x
          rcases x with i | (i | bl)
          · exact hhdr i
          · exact hlad i
          · cases bl
            · exact hen
            · exact hct
        · intro hs; subst hs
          exact ⟨fun _ => rfl, muxHeaderCleanScratch_clean b f⟩
      by_cases hs : s = muxHeaderCleanScratch k_hdr b
      · rw [if_pos (hcond.mpr hs), if_pos hs]; rfl
      · rw [if_neg (fun h => hs (hcond.mp h)), if_neg hs]; rfl
    · intro k _ hk; simp only [muxDiscardKraus, if_neg hk, zero_mul]
    · simp
  · intro g _ hg; simp only [muxPrepMatrix, if_neg hg, mul_zero]
  · simp

/-- Trace-preserving Kraus channel on the 126 `Inside` wires implemented by running a compiled
classical-header multiplexer word `mux` on `HeaderMuxWire (ReceiverWorkSpace 126) k_hdr`
(preparing header `|b⟩`, `k_hdr + 2` clean multiplexer ancillas, and `130` clean receiver work
wires, applying `nativeListMatrix mux`, and discarding all `2 * k_hdr + 2 + 130` header/ancilla/work
wires). -/
def compiledMuxReceiverKraus (k_hdr : ℕ) (b : Fin k_hdr → Bool)
    (mux : List (NativeLetter (HeaderMuxWire (ReceiverWorkSpace 126) k_hdr))) :
    KrausFamily Inside Inside (Basis (HeaderMuxScratch k_hdr) × Basis (Fin 130)) where
  op sw := ((receiverWorkDiscardKraus 126).op sw.2 *
    ((muxDiscardKraus (W := ReceiverWorkSpace 126) k_hdr).op sw.1 *
      nativeListMatrix mux *
      muxPrepMatrix (W := ReceiverWorkSpace 126) k_hdr b) *
    receiverCleanPrepMatrix 126).submatrix insideBasisEquiv insideBasisEquiv
  complete := by
    let P_w := receiverCleanPrepMatrix 126
    let P_m := muxPrepMatrix (W := ReceiverWorkSpace 126) k_hdr b
    let U := nativeListMatrix mux
    let D_w (w : Basis (Fin 130)) := (receiverWorkDiscardKraus 126).op w
    let D_m (s : Basis (HeaderMuxScratch k_hdr)) :=
      (muxDiscardKraus (W := ReceiverWorkSpace 126) k_hdr).op s
    have hPw : P_wᴴ * P_w = 1 := receiverCleanPrep_isometry 126
    have hPm : P_mᴴ * P_m = 1 := muxPrepMatrix_isometry k_hdr b
    have hU : Uᴴ * U = 1 := native_list_isometry mux
    have hDw : (∑ w : Basis (Fin 130), (D_w w)ᴴ * D_w w) = 1 := (receiverWorkDiscardKraus 126).complete
    have hDm : (∑ s : Basis (HeaderMuxScratch k_hdr), (D_m s)ᴴ * D_m s) = 1 :=
      (muxDiscardKraus (W := ReceiverWorkSpace 126) k_hdr).complete
    have hsum : (∑ sw : Basis (HeaderMuxScratch k_hdr) × Basis (Fin 130),
        (D_w sw.2 * (D_m sw.1 * U * P_m) * P_w)ᴴ *
        (D_w sw.2 * (D_m sw.1 * U * P_m) * P_w)) = 1 := by
      rw [Fintype.sum_prod_type]
      have hinner (s : Basis (HeaderMuxScratch k_hdr)) :
          (∑ w : Basis (Fin 130),
            (D_w w * (D_m s * U * P_m) * P_w)ᴴ *
            (D_w w * (D_m s * U * P_m) * P_w)) =
          P_wᴴ * (P_mᴴ * (Uᴴ * ((D_m s)ᴴ * D_m s) * U) * P_m) * P_w := by
        have hterm (w : Basis (Fin 130)) :
            (D_w w * (D_m s * U * P_m) * P_w)ᴴ *
            (D_w w * (D_m s * U * P_m) * P_w) =
            P_wᴴ * (P_mᴴ * (Uᴴ * ((D_m s)ᴴ * ((D_w w)ᴴ * D_w w) * D_m s) * U) * P_m) * P_w := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
          ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
        rw [hDw, Matrix.mul_one]
      simp_rw [hinner, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
        ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hDm, Matrix.mul_one, hU, Matrix.mul_one, hPm, Matrix.mul_one, hPw]
    have hmat : (∑ sw : Basis (HeaderMuxScratch k_hdr) × Basis (Fin 130),
        ((D_w sw.2 * (D_m sw.1 * U * P_m) * P_w).submatrix
          insideBasisEquiv insideBasisEquiv)ᴴ *
        ((D_w sw.2 * (D_m sw.1 * U * P_m) * P_w).submatrix
          insideBasisEquiv insideBasisEquiv)) =
        (1 : CMatrix (Basis (Fin 126)) (Basis (Fin 126))).submatrix
          insideBasisEquiv insideBasisEquiv := by
      ext a c
      rw [Matrix.sum_apply, Matrix.submatrix_apply, ← hsum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun sw _ => ?_
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ insideBasisEquiv,
        Matrix.submatrix_apply]
    exact hmat.trans (Matrix.submatrix_one_equiv insideBasisEquiv)

local instance : DecidableEq (FirstCell × Inside) :=
  @instDecidableEqProd FirstCell Inside Fintype.decidablePiFintype Fintype.decidablePiFintype

/-- End-to-end output density matrix after the 127-qubit `sourceIsometry x` followed by the
compiled classical-header multiplexer `mux` on header `b` (preparing header `|b⟩`, `k_hdr + 2`
clean multiplexer ancillas, and `130` clean receiver work wires, applying `nativeListMatrix mux`,
and tracing out all `2 * k_hdr + 2 + 130` header/ancilla/work wires), tensored with identity on an
arbitrary finite external reference `R`. -/
def compiledMuxReceiverOutput {L : ℕ} (k_hdr : ℕ) (b : Fin k_hdr → Bool)
    (x : History emissionOrder L)
    (mux : List (NativeLetter (HeaderMuxWire (ReceiverWorkSpace 126) k_hdr)))
    {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)) :
    CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
  let S := sourceIsometry x ⊗ₖ (1 : CMatrix R R)
  let K : Basis (HeaderMuxScratch k_hdr) × Basis (Fin 130) →
      CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R) :=
    fun sw => ((1 : CMatrix FirstCell FirstCell) ⊗ₖ
      (compiledMuxReceiverKraus k_hdr b mux).op sw) ⊗ₖ (1 : CMatrix R R)
  krausMap K (S * X * Sᴴ)

open Classical in
/-- **Exact Compiled-Multiplexer-to-Branch Output Identity (`prop:instance` (iii)):**
On EVERY classical header `b`, EVERY history `x`, EVERY finite external reference `R`, and EVERY
diary-reference operator `X`, running the single compiled classical-header multiplexer
`compileHeaderMux k_hdr prog` and discarding all `2 * k_hdr + 2 + 130` header/ancilla/work wires
produces the EXACT SAME output density matrix as running the branch receiver
`receiver256Output x (prog b) X`. -/
theorem compiledMuxReceiverOutput_eq_receiver256Output
    {L : ℕ} (k_hdr : ℕ) (b : Fin k_hdr → Bool)
    (x : History emissionOrder L)
    (prog : (Fin k_hdr → Bool) → List (NativeLetter (ReceiverWorkSpace 126)))
    {R : Type} [Fintype R] [DecidableEq R] (X : CMatrix (Diary × R) (Diary × R)) :
    compiledMuxReceiverOutput k_hdr b x (compileHeaderMux k_hdr prog) X =
      receiver256Output x (prog b) X := by
  unfold compiledMuxReceiverOutput receiver256Output krausMap
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (muxHeaderCleanScratch k_hdr b)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    have hop : (compiledMuxReceiverKraus k_hdr b (compileHeaderMux k_hdr prog)).op
        (muxHeaderCleanScratch k_hdr b, w) = (receiver256Kraus (prog b)).op w := by
      simp only [compiledMuxReceiverKraus, receiver256Kraus]
      rw [muxDiscard_compileHeaderMux_muxPrep, if_pos rfl]
    rw [hop]
  · intro s _ hs
    refine Finset.sum_eq_zero fun w _ => ?_
    dsimp only
    have hop : (compiledMuxReceiverKraus k_hdr b (compileHeaderMux k_hdr prog)).op (s, w) = 0 := by
      simp only [compiledMuxReceiverKraus]
      rw [muxDiscard_compileHeaderMux_muxPrep, if_neg hs, Matrix.mul_zero, Matrix.zero_mul]
      ext a c; rfl
    rw [hop, Matrix.kroneckerMap_zero_right _ (fun _ => mul_zero _),
      Matrix.kroneckerMap_zero_left _ (fun _ => zero_mul _),
      Matrix.zero_mul, Matrix.zero_mul]
  · simp

/-- **End-to-End `prop:instance` (iii) 127-Qubit CQ Classical-Header Compiler & Physical-Operation
Budget Return:**
Given ANY `k_hdr`-bit classical header indexing a finite table of `2^{k_hdr}` 127-qubit histories
`x_b : History emissionOrder (L b)`, composes `ReceiverNumericCap.calibrated_receiver_explicit_cap_127`
with `cq_header_multiplexer_compiler_exact` and `compiledMuxReceiverOutput_eq_receiver256Output` to prove:
1. Every branch compiles into a strict `{H, S, T, CX}` word on `256` wires (`126` data + `130` work
   ancillas) of length `≤ G_126(1/1024)`;
2. The single multiplexed CQ header circuit `mux = compileHeaderMux k_hdr prog` on
   `HeaderMuxWire (ReceiverWorkSpace 126) k_hdr` satisfies the exact written caps
   `fixedProgramGateCap (receiverGateCap 126 (1/1024)) k_hdr` and `fixedProgramAncillaCap 126 k_hdr`,
   realizes `nativeListMatrix (prog b)` on branch `b` with ZERO compilation error on clean ancillas,
   and satisfies `compiledMuxReceiverOutput k_hdr b (x b) mux ρ.matrix = receiver256Output (x b) (prog b) ρ.matrix`;
3. On every passing branch (`entranceDefect (x b) ≤ 1/64`), the ACTUAL compiled-multiplexer output
   state `compiledMuxReceiverOutput k_hdr b (x b) mux ρ.matrix` achieves Bell YES probability
   `≥ 767 / 1024`, and under ANY separate `≤ 1/1024` physical Bell-YES error allowance achieves
   Bell YES probability `≥ 383 / 512 > 7 / 10` for EVERY finite external reference `R` and EVERY
   diary-reference state `ρ`. -/
theorem cq_header_compiler_receiver_127_return
    (k_hdr : ℕ) (L : (Fin k_hdr → Bool) → ℕ)
    (x : ∀ b : Fin k_hdr → Bool, History emissionOrder (L b)) :
    ∃ (prog : (Fin k_hdr → Bool) → List (NativeLetter (ReceiverWorkSpace 126))),
      let G0 := receiverGateCap 126 (1 / 1024)
      let mux := compileHeaderMux k_hdr prog
      (∀ b, (prog b).length ≤ G0) ∧
      mux.length ≤ fixedProgramGateCap G0 k_hdr ∧
      bohrNativeTCount mux ≤ fixedProgramGateCap G0 k_hdr ∧
      130 + k_hdr + 2 ≤ fixedProgramAncillaCap 126 k_hdr ∧
      (∀ f g : Basis (HeaderMuxWire (ReceiverWorkSpace 126) k_hdr), headerAncillasClean g →
        nativeListMatrix mux f g =
          if (∀ i, f (.hdr i) = g (.hdr i)) ∧ headerAncillasClean f then
            nativeListMatrix (prog (headerReadBits g)) (fun w => f (.body w)) (fun w => g (.body w))
          else 0) ∧
      (∀ b, entranceDefect (x b) ≤ 1 / 64 →
        ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Diary × R)),
          compiledMuxReceiverOutput k_hdr b (x b) mux ρ.matrix =
            receiver256Output (x b) (prog b) ρ.matrix ∧
          (767 / 1024 : ℝ) ≤
            (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
              compiledMuxReceiverOutput k_hdr b (x b) mux ρ.matrix)).re ∧
          ∀ (σ : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R)),
            |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re -
              (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                compiledMuxReceiverOutput k_hdr b (x b) mux ρ.matrix)).re| ≤ (1 / 1024 : ℝ) →
            (383 / 512 : ℝ) ≤ (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re ∧
              (7 / 10 : ℝ) < (383 / 512 : ℝ)) := by
  have hex : ∀ b : Fin k_hdr → Bool,
      ∃ out : List (NativeLetter (ReceiverWorkSpace 126)),
        out.length ≤ receiverGateCap 126 (1 / 1024) ∧
        (entranceDefect (x b) ≤ 1 / 64 →
          ∀ {R : Type} [Fintype R] [DecidableEq R] (ρ : Density (Diary × R)),
            (767 / 1024 : ℝ) ≤
              (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                receiver256Output (x b) out ρ.matrix)).re ∧
            ∀ (σ : CMatrix ((FirstCell × Inside) × R) ((FirstCell × Inside) × R)),
              |(Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re -
                (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) *
                  receiver256Output (x b) out ρ.matrix)).re| ≤ (1 / 1024 : ℝ) →
              (383 / 512 : ℝ) ≤ (Matrix.trace ((bellYesEffect ⊗ₖ (1 : CMatrix R R)) * σ)).re ∧
                (7 / 10 : ℝ) < (383 / 512 : ℝ)) := by
    intro b
    obtain ⟨out, hlen, _, _, _, hbell⟩ := calibrated_receiver_explicit_cap_127.2.2 (x b)
    exact ⟨out, hlen, fun hx {R} _ _ ρ => hbell hx ρ⟩
  choose prog hlen hbell using hex
  have hmux := cq_header_multiplexer_compiler_exact k_hdr (receiverGateCap 126 (1 / 1024)) 126 130
    (by omega) prog hlen
  refine ⟨prog, hlen, hmux.2.1, hmux.2.2.1, hmux.2.2.2.1, hmux.2.2.2.2, ?_⟩
  intro b hdef R _ _ ρ
  have heq := compiledMuxReceiverOutput_eq_receiver256Output k_hdr b (x b) prog ρ.matrix
  obtain ⟨h767, h383⟩ := hbell b hdef ρ
  rw [← heq] at h767
  refine ⟨heq, h767, fun σ hσ => h383 σ (by simpa [heq] using hσ)⟩

end CQHeaderCompilerReturn

/-! ============================================================================
    SECTION 5: `prop:stationary` (ii) KERR CONFINED-GEODESIC INTERIOR ENDPOINT
    AND EVENT-HORIZON RADIAL GRÖNWALL BARRIER
    ============================================================================ -/

section StationaryKerrEndpointAndGronwall

open SixBirdsQGGR.Continuum
open SixBirdsQGGR.Continuum.C2GlobalSphere
open SixBirdsQGGR.Continuum.C2KerrCornerAttachment
open SixBirdsQGGR.Continuum.C2KerrAllChartLocalConnection
open SixBirdsQGGR.Continuum.C2KerrNativeMusicalChristoffel
open SixBirdsQGGR.Continuum.C2KerrAttachedMetric
open SixBirdsQGGR.Continuum.C2KerrAttachedAnalyticAtlas
open SixBirdsQGGR.Continuum.C2KerrRingCurvature
open SixBirdsQGGR.Continuum.C2KerrNativeEulerCoordinates
open scoped Manifold ContDiff

private abbrev KerrE4 := SixBirdsQGGR.Continuum.C2KerrRingCurvature.Coord

private lemma local_mat4Inv_mul {M : Fin 4 → Fin 4 → ℝ} (hdet : (Matrix.of M).det ≠ 0) (i j : Fin 4) :
    ∑ k, mat4Inv M i k * M k j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of M) (isUnit_iff_ne_zero.mpr hdet)) i) j
  simpa [mat4Inv, Matrix.mul_apply, Matrix.one_apply] using h

private lemma local_entry_det_ne_zero (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    (u : KerrE4) (hu : u ∈ (allChart P a p).target) : (Matrix.of (entry P a p u)).det ≠ 0 := by
  obtain ⟨L, hL⟩ := lowering_isInvertible P a p u hu
  intro h0
  obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hLv : lowering P a p u v = 0 := by
    ext i; rw [lowering_apply]
    simpa [Matrix.mulVec, dotProduct] using congrFun hmv i
  have hLv' : L v = 0 := by change (L : KerrE4 →L[ℝ] KerrE4) v = 0; rw [hL]; exact hLv
  exact hv0 (L.injective (hLv'.trans (map_zero L).symm))

private lemma local_mat4_det_contDiffAt {M : KerrE4 → Fin 4 → Fin 4 → ℝ} {x : KerrE4}
    {n : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x) :
    ContDiffAt ℝ n (fun y => (Matrix.of (M y)).det) x := by
  have hdet_eq : (fun y => (Matrix.of (M y)).det) =
      fun y => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (M y (σ 0) 0 * M y (σ 1) 1 * M y (σ 2) 2 * M y (σ 3) 3) := by
    funext y; rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
    simp only [Matrix.of_apply]
  rw [hdet_eq]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

private lemma local_mat4Inv_contDiffAt {M : KerrE4 → Fin 4 → Fin 4 → ℝ} {x : KerrE4}
    {n : WithTop ℕ∞} (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x)
    (hdet : (Matrix.of (M x)).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun y => mat4Inv (M y) i j) x := by
  have hdetC := local_mat4_det_contDiffAt hM
  have hadjC : ContDiffAt ℝ n (fun y => (Matrix.of (M y)).adjugate i j) x := by
    have heq : (fun y => (Matrix.of (M y)).adjugate i j) =
        fun y => (Matrix.of (fun r c => if r = j then (if c = i then (1 : ℝ) else 0) else M y r c)).det := by
      funext y
      rw [Matrix.adjugate_apply]
      congr 1; ext r c
      by_cases hr : r = j
      · subst hr; simp [Matrix.updateRow_self, Pi.single_apply]
      · simp [hr]
    rw [heq]
    apply local_mat4_det_contDiffAt
    intro r c
    by_cases hr : r = j
    · subst hr; simp only [if_true]; exact contDiffAt_const
    · simp only [hr, if_false]; exact hM r c
  have hev : (fun y => mat4Inv (M y) i j) =ᶠ[𝓝 x]
      fun y => ((Matrix.of (M y)).det)⁻¹ * (Matrix.of (M y)).adjugate i j := by
    filter_upwards [(hdetC.continuousAt).eventually (isOpen_ne.mem_nhds hdet)] with y hy
    unfold mat4Inv
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((hdetC.inv hdet).mul hadjC).congr_of_eventuallyEq hev

private lemma local_coordinateD_contDiffAt_of_contDiffAt {f : KerrE4 → ℝ} {x : KerrE4} {k : ℕ}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f x) (μ : Fin 4) :
    ContDiffAt ℝ (k : ℕ) (fun y => coordinateD f y μ) x := by
  have hopen : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    obtain ⟨U, hU, hC⟩ := hf.contDiffOn (m := (k + 1 : ℕ)) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, hxV⟩
    filter_upwards [hVo.mem_nhds hxV] with y hy
    exact ((hC.mono hVU).contDiffAt (hVo.mem_nhds hy)).differentiableAt (by simp)
  have hev : (fun y => coordinateD f y μ) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y (coordinateVector μ) := by
    filter_upwards [hopen] with y hy
    exact C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv f y hy μ
  have hfd : ContDiffAt ℝ (k : ℕ) (fderiv ℝ f) x :=
    hf.fderiv_right (m := (k : ℕ)) (by norm_cast)
  exact (hfd.clm_apply contDiffAt_const).congr_of_eventuallyEq hev

/-- **Confined Single-Chart Cauchy Endpoint Theorem (`prop:stationary` (ii)):**
For ANY curve `γ : ℝ → KerrE4` (`KerrE4 = Fin 4 → ℝ`) on `[t₀, t_*)` (`t₀ < t_*`) that is continuous on
`[t₀, t_*)`, differentiable on `(t₀, t_*)` with uniformly bounded derivative `‖deriv γ t‖ ≤ L`
(`L ≥ 0`), and remains inside a compact subset `K ⊆ U` of a chart domain `U`:
1. `γ` is globally `L`-Lipschitz on `[t₀, t_*)`: `‖γ t - γ s‖ ≤ L * |t - s|`;
2. `lim_{t → t_*⁻} γ(t)` EXISTS in `KerrE4` (`Metric.tendsto_nhds` / Cauchy completeness) and lies
   in `K ⊆ U`! -/
theorem confined_curve_lipschitz_and_cauchy_endpoint
    {t₀ t_star L : ℝ} (ht : t₀ < t_star) (hL : 0 ≤ L)
    {K U : Set KerrE4} (hK : IsCompact K) (hKU : K ⊆ U)
    (γ : ℝ → KerrE4)
    (hcont : ContinuousOn γ (Ico t₀ t_star))
    (hdiff : ∀ t ∈ Ioo t₀ t_star, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ L)
    (hinK : ∀ t ∈ Ico t₀ t_star, γ t ∈ K) :
    (∀ s ∈ Ico t₀ t_star, ∀ t ∈ Ico t₀ t_star, ‖γ t - γ s‖ ≤ L * |t - s|) ∧
    (∃ z : KerrE4, z ∈ K ∧ z ∈ U ∧ Tendsto γ (𝓝[<] t_star) (𝓝 z)) := by
  have hlip : ∀ s ∈ Ico t₀ t_star, ∀ t ∈ Ico t₀ t_star, ‖γ t - γ s‖ ≤ L * |t - s| := by
    intro s hs t ht'
    let a := min s t
    let b := max s t
    have hab : a ≤ b := min_le_max
    have hsub_cc : Icc a b ⊆ Ico t₀ t_star := fun x hx =>
      ⟨(le_min hs.1 ht'.1).trans hx.1, hx.2.trans_lt (max_lt hs.2 ht'.2)⟩
    have hsub_oo : Ioo a b ⊆ Ioo t₀ t_star := fun x hx =>
      ⟨(le_min hs.1 ht'.1).trans_lt hx.1, hx.2.trans (max_lt hs.2 ht'.2)⟩
    -- Prove coordinatewise via radial_lipschitz_of_deriv_bound (E4 carries the pi sup norm)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL (abs_nonneg _))]
    intro i
    have hcoord_cont : ContinuousOn (fun x => γ x i) (Icc a b) :=
      ((continuous_apply i).comp_continuousOn hcont).mono hsub_cc
    have hcoord_diff : ∀ x ∈ Ioo a b,
        DifferentiableAt ℝ (fun y => γ y i) x ∧ |deriv (fun y => γ y i) x| ≤ L := by
      intro x hx
      obtain ⟨hd, hbd⟩ := hdiff x (hsub_oo hx)
      have hdi : DifferentiableAt ℝ (fun y => γ y i) x := (differentiableAt_pi.mp hd) i
      have hderiv_eq : deriv (fun y => γ y i) x = deriv γ x i := by
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt)
        exact h1.deriv
      refine ⟨hdi, ?_⟩
      rw [hderiv_eq]
      exact (norm_le_pi_norm (deriv γ x) i).trans hbd
    have hrl := radial_lipschitz_of_deriv_bound (fun y => γ y i) a b L hcoord_cont hcoord_diff
      s ⟨min_le_left s t, le_max_left s t⟩ t ⟨min_le_right s t, le_max_right s t⟩
    simpa [Real.norm_eq_abs] using hrl
  -- Prove Filter.map γ (𝓝[<] t_star) is Cauchy in complete space E4
  have hcauchy : Cauchy (Filter.map γ (𝓝[<] t_star)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let δ : ℝ := min ((t_star - t₀) / 2) (ε / (L + 1))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε (by linarith))
    refine ⟨γ '' Ioo (t_star - δ) t_star, ?_, ?_⟩
    · rw [Filter.mem_map]
      have hmem : Ioo (t_star - δ) t_star ∈ 𝓝[<] t_star :=
        Ioo_mem_nhdsLT (by linarith)
      exact Filter.mem_of_superset hmem (Set.subset_preimage_image γ _)
    · rintro x ⟨s, hs, rfl⟩ y ⟨t, ht', rfl⟩
      have hs_ico : s ∈ Ico t₀ t_star := ⟨by linarith [hs.1, min_le_left ((t_star - t₀) / 2) (ε / (L + 1))], hs.2⟩
      have ht_ico : t ∈ Ico t₀ t_star := ⟨by linarith [ht'.1, min_le_left ((t_star - t₀) / 2) (ε / (L + 1))], ht'.2⟩
      have hdist_st : |t - s| < δ := by
        rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht'.1, ht'.2]
      have hdist_ε : L * |t - s| < ε := by
        have h1 : L * |t - s| ≤ L * δ := mul_le_mul_of_nonneg_left hdist_st.le hL
        have h2 : δ ≤ ε / (L + 1) := min_le_right _ _
        have h3 : L * (ε / (L + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < L + 1)]
          nlinarith
        linarith [mul_le_mul_of_nonneg_left h2 hL]
      rw [dist_eq_norm, norm_sub_rev]
      exact (hlip s hs_ico t ht_ico).trans_lt hdist_ε
  obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
  have hzK : z ∈ K := by
    apply hK.isClosed.mem_of_tendsto hz
    filter_upwards [Ico_mem_nhdsLT ht] with t ht'
    exact hinK t ht'
  exact ⟨hlip, z, hzK, hKU hzK, hz⟩

/-- **Kerr Geodesic Single-Chart Position AND Velocity Limit Theorem (`prop:stationary` (ii)):**
For ANY genuine 4D Kerr geodesic `IsKerrGeodesic P γ τ₀ T` (`τ₀ < T`) whose tail `[τ₁, T)`
(`τ₁ ∈ (τ₀, T)`) stays in a compact subset `K ⊆ (allChart P a p).target` of a single chart
(covering every regular EF chart, both poles, and all outer/inner Kruskal corner spheres) with
uniformly bounded coordinate velocity `‖deriv u t‖ ≤ L` on `(τ₁, T)`:
1. The coordinate position `u(t) = allChart P a p (γ t)` converges to an interior limit
   `u_* ∈ K ⊆ (allChart P a p).target`, so `γ` has the interior endpoint
   `z_* = allParameter P a p u_* ∈ Attached P` (`Tendsto γ (𝓝[<] T) (𝓝 z_*)`);
2. Via continuity of `allChristoffel P a p` on compact `K` and the exact Kerr geodesic ODE
   `u''^λ = -∑_{b,d} Γ^λ_{bd}(u) u'^b u'^d`, the coordinate acceleration `u''` is uniformly
   bounded on `(τ₁, T)`, so the coordinate velocity `u'(t)` ALSO has a finite limit `v_* : E4`
   as `t → T⁻`! -/
theorem kerr_confined_geodesic_position_and_velocity_endpoint
    (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
    {γ : ℝ → Attached P} {τ₀ τ₁ T L : ℝ} (hτ₁ : τ₁ ∈ Ioo τ₀ T) (hL : 0 ≤ L)
    (hgeo : IsKerrGeodesic P γ τ₀ T)
    {K : Set KerrE4} (hK : IsCompact K) (hKU : K ⊆ (allChart P a p).target)
    (hsrc : ∀ t ∈ Ico τ₁ T, γ t ∈ (allChart P a p).source)
    (hinK : ∀ t ∈ Ico τ₁ T, allChart P a p (γ t) ∈ K)
    (hvel : ∀ t ∈ Ioo τ₁ T, ‖deriv (fun s => allChart P a p (γ s)) t‖ ≤ L) :
    let u : ℝ → KerrE4 := fun s => allChart P a p (γ s)
    (∃ u_star : KerrE4, u_star ∈ K ∧ u_star ∈ (allChart P a p).target ∧
      Tendsto u (𝓝[<] T) (𝓝 u_star) ∧
      Tendsto γ (𝓝[<] T) (𝓝 (allParameter P a p u_star))) ∧
    (∃ v_star : KerrE4, Tendsto (deriv u) (𝓝[<] T) (𝓝 v_star)) := by
  intro u
  have hτ₁_lt : τ₁ < T := hτ₁.2
  have hsub_ico : Ico τ₁ T ⊆ Ico τ₀ T := fun t ht => ⟨hτ₁.1.le.trans ht.1, ht.2⟩
  have hsub_oo : Ioo τ₁ T ⊆ Ioo τ₀ T := fun t ht => ⟨hτ₁.1.trans ht.1, ht.2⟩
  -- u is continuous on [τ₁, T) and C² on (τ₁, T)
  have hu_cont : ContinuousOn u (Ico τ₁ T) :=
    (allChart P a p).continuousOn.comp (hgeo.1.mono hsub_ico) (fun s hs => hsrc s hs)
  have hu_c2 : ContDiffOn ℝ 2 u (Ioo τ₁ T) := by
    intro t ht
    have hγc2 : ContMDiffAt 𝓘(ℝ, ℝ) ProductModel 2 γ t :=
      hgeo.2.1.contMDiffAt (isOpen_Ioo.mem_nhds (hsub_oo ht))
    have hch_c2 : ContMDiffAt ProductModel 𝓘(ℝ, KerrE4) 2 (allChart P a p) (γ t) := by
      have hmem := hsrc t ⟨ht.1.le, ht.2⟩
      exact ((allChart_analyticAt P a p (γ t) hmem).of_le (by simp : (2 : WithTop ℕ∞) ≤ ω))
    exact ((hch_c2.comp t hγc2).contDiffAt).contDiffWithinAt
  have hu_diff : ∀ t ∈ Ioo τ₁ T, DifferentiableAt ℝ u t := fun t ht =>
    (hu_c2.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by norm_num)
  -- 1. Position limit in K ⊆ (allChart P a p).target and manifold limit in Attached P
  obtain ⟨_, u_star, hu_K, hu_tgt, hu_lim⟩ := confined_curve_lipschitz_and_cauchy_endpoint
    hτ₁_lt hL hK hKU u hu_cont (fun t ht => ⟨hu_diff t ht, hvel t ht⟩) hinK
  have hγ_lim : Tendsto γ (𝓝[<] T) (𝓝 (allParameter P a p u_star)) := by
    have hpar_cont : ContinuousAt (allParameter P a p) u_star :=
      ((allChart P a p).symm.continuousOn.continuousAt
        ((allChart P a p).open_target.mem_nhds hu_tgt))
    have hcomp := hpar_cont.tendsto.comp hu_lim
    refine hcomp.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hτ₁_lt] with t ht
    exact (allChart P a p).left_inv (hsrc t ht)
  -- 2. Uniform bound on allChristoffel P a p on compact K
  have hchr_cont : ∀ lam b d : Fin 4, ContinuousOn (fun v => allChristoffel P a p v lam b d) K := by
    intro lam b d v hv
    have hv_tgt : v ∈ (allChart P a p).target := hKU hv
    have hg : ∀ i j, ContDiffAt ℝ 2 (fun w => entry P a p w i j) v :=
      fun i j => ((entry_analyticAt P a p v hv_tgt i j).contDiffAt (n := ω)).of_le (by simp)
    have hcat : ContinuousAt (fun w => allChristoffel P a p w lam b d) v := by
      unfold allChristoffel coordChristoffelOf
      have hcd : ContDiffAt ℝ 1 (fun w => ∑ σ : Fin 4, mat4Inv (entry P a p w) lam σ *
          ((coordinateD (fun z => entry P a p z σ d) w b +
            coordinateD (fun z => entry P a p z σ b) w d -
            coordinateD (fun z => entry P a p z b d) w σ) / 2)) v :=
        ContDiffAt.sum fun σ _ =>
          ((local_mat4Inv_contDiffAt hg (local_entry_det_ne_zero P a p v hv_tgt) lam σ).of_le (by norm_num)).mul
            ((((local_coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg σ d) b).add
              (local_coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg σ b) d)).sub
              (local_coordinateD_contDiffAt_of_contDiffAt (k := 1) (hg b d) σ)).div_const 2)
      exact hcd.continuousAt
    exact hcat.continuousWithinAt
  have hchr_bdd : ∃ M_Γ : ℝ, 0 ≤ M_Γ ∧ ∀ v ∈ K, ∀ lam b d : Fin 4,
      |allChristoffel P a p v lam b d| ≤ M_Γ := by
    have hcomp_one (lam b d : Fin 4) : ∃ C : ℝ, ∀ v ∈ K, |allChristoffel P a p v lam b d| ≤ C := by
      by_cases hKne : K.Nonempty
      · obtain ⟨v0, _, hv0⟩ := hK.exists_isMaxOn hKne ((hchr_cont lam b d).abs)
        exact ⟨|allChristoffel P a p v0 lam b d|, fun v hv => hv0 hv⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨0, fun v hv => by simp [hKne] at hv⟩
    choose C_f hC_f using fun (idx : Fin 4 × Fin 4 × Fin 4) => hcomp_one idx.1 idx.2.1 idx.2.2
    let M_Γ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun idx => max (C_f idx) 0)
    refine ⟨M_Γ, ?_, ?_⟩
    · exact (le_max_right (C_f (0, 0, 0)) 0).trans (Finset.le_sup' (f := fun idx => max (C_f idx) 0)
        (Finset.mem_univ (0, 0, 0)))
    · intro v hv lam b d
      exact (hC_f (lam, b, d) v hv).trans ((le_max_left _ 0).trans
        (Finset.le_sup' (f := fun idx => max (C_f idx) 0) (Finset.mem_univ (lam, b, d))))
  obtain ⟨M_Γ, hM_nn, hM_bd⟩ := hchr_bdd
  -- Extract exact Kerr geodesic ODE u''^lam = -∑ b d, allChristoffel(u) u'^b u'^d on (τ₁, T)
  have hode_acc : ∀ t ∈ Ioo τ₁ T, ‖deriv (deriv u) t‖ ≤ 16 * M_Γ * L ^ 2 := by
    intro t ht
    have hmem : γ t ∈ (allChart P a p).source := hsrc t ⟨ht.1.le, ht.2⟩
    have hgt : u t ∈ (allChart P a p).target := (allChart P a p).map_source hmem
    have hdet : (Matrix.of (entry P a p (u t))).det ≠ 0 := local_entry_det_ne_zero P a p (u t) hgt
    have hode := hgeo.2.2 t (hsub_oo ht) a p hmem
    have hgeo_first : ∀ σ : Fin 4,
        ∑ j, entry P a p (u t) σ j * deriv (deriv u) t j +
          ∑ b, ∑ d, firstKind P a p (u t) σ b d * deriv u t b * deriv u t d = 0 := by
      intro σ
      have hpair0 := congrArg
        (fun V => metric P (allParameter P a p (u t)) V (allDerivativeEquiv P a p (u t) hgt (coordinateVector σ))) hode
      change metricBilin P _ (_ + _) _ = metricBilin P _ 0 _ at hpair0
      simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply] at hpair0
      change metric P _ _ _ + metric P _ _ _ = 0 at hpair0
      have ht1 : metric P (allParameter P a p (u t))
          (allDerivativeEquiv P a p (u t) hgt (deriv (deriv u) t))
          (allDerivativeEquiv P a p (u t) hgt (coordinateVector σ)) =
          ∑ j, entry P a p (u t) σ j * deriv (deriv u) t j := by
        rw [actual_metric_return P a p (u t) hgt]
        simp only [coordinateVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        apply Finset.sum_congr rfl; intro j _; rw [entry_symmetric P a p _ j σ]
      have ht2 : metric P (allParameter P a p (u t))
          (correction P a p (u t) hgt (deriv u t) (deriv u t))
          (allDerivativeEquiv P a p (u t) hgt (coordinateVector σ)) =
          ∑ b, ∑ d, firstKind P a p (u t) σ b d * deriv u t b * deriv u t d := by
        unfold correction
        have hbil : ∀ (z : Attached P) (s : Finset (Fin 4)) (f : Fin 4 → GlobalNative P z)
            (Z : GlobalNative P z), metric P z (∑ k ∈ s, f k) Z = ∑ k ∈ s, metric P z (f k) Z := by
          intro z s f Z; change metricBilin P z (∑ k ∈ s, f k) Z = _; simp [map_sum, LinearMap.sum_apply]
        rw [hbil]; apply Finset.sum_congr rfl; intro b _
        rw [hbil]; apply Finset.sum_congr rfl; intro d _
        have hsm : metric P _ ((deriv u t b * deriv u t d) • nativeCoefficient P a p (u t) hgt b d)
              (allDerivativeEquiv P a p (u t) hgt (coordinateVector σ)) =
            (deriv u t b * deriv u t d) *
            metric P _ (nativeCoefficient P a p (u t) hgt b d)
              (allDerivativeEquiv P a p (u t) hgt (coordinateVector σ)) := by
          change metricBilin P _ (_ • _) _ = _; simp [smul_eq_mul]
        rw [hsm, nativeCoefficient_pairing]
        simp only [coordinateVector, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
      rw [ht1, ht2] at hpair0; exact hpair0
    have hchr_eq : ∀ lam : Fin 4,
        deriv (deriv u) t lam = -(∑ b, ∑ d, allChristoffel P a p (u t) lam b d * deriv u t b * deriv u t d) := by
      intro lam
      have hfk : ∀ σ b d, firstKind P a p (u t) σ b d =
          (coordinateD (fun v => entry P a p v σ d) (u t) b +
           coordinateD (fun v => entry P a p v σ b) (u t) d -
           coordinateD (fun v => entry P a p v b d) (u t) σ) / 2 := by
        intro σ b d; unfold firstKind
        have hd := fun i j k => C2KerrNativeFieldMetricCompatibility.coordinateD_fderiv
          (fun v => entry P a p v i j) (u t) (entry_analyticAt P a p (u t) hgt i j).differentiableAt k
        rw [hd σ d b, hd σ b d, hd b d σ]
      have hsum0 := Finset.sum_eq_zero fun σ (_ : σ ∈ Finset.univ) =>
        show mat4Inv (entry P a p (u t)) lam σ *
          (∑ j, entry P a p (u t) σ j * deriv (deriv u) t j +
           ∑ b, ∑ d, firstKind P a p (u t) σ b d * deriv u t b * deriv u t d) = 0 by rw [hgeo_first σ, mul_zero]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hsum0
      have h1 : (∑ σ, ∑ j, mat4Inv (entry P a p (u t)) lam σ * (entry P a p (u t) σ j * deriv (deriv u) t j)) =
          deriv (deriv u) t lam := by
        rw [Finset.sum_comm]
        have hs : ∀ j, (∑ σ, mat4Inv (entry P a p (u t)) lam σ * (entry P a p (u t) σ j * deriv (deriv u) t j)) =
            (if lam = j then 1 else 0) * deriv (deriv u) t j := by
          intro j; rw [← local_mat4Inv_mul hdet lam j, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro σ _; ring
        simp_rw [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have h2 : (∑ σ, ∑ b, ∑ d, mat4Inv (entry P a p (u t)) lam σ * (firstKind P a p (u t) σ b d * deriv u t b * deriv u t d)) =
          ∑ b, ∑ d, allChristoffel P a p (u t) lam b d * deriv u t b * deriv u t d := by
        unfold allChristoffel coordChristoffelOf
        simp_rw [← hfk]
        calc
          ∑ σ, ∑ b, ∑ d, mat4Inv (entry P a p (u t)) lam σ * (firstKind P a p (u t) σ b d * deriv u t b * deriv u t d)
            = ∑ b, ∑ σ, ∑ d, _ := Finset.sum_comm
          _ = ∑ b, ∑ d, ∑ σ, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro d _
              rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro σ _; ring
      rw [h1, h2] at hsum0; linarith
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro lam
    rw [Real.norm_eq_abs, hchr_eq lam, abs_neg]
    have hv_bd (i : Fin 4) : |deriv u t i| ≤ L :=
      (norm_le_pi_norm (deriv u t) i).trans (hvel t ht)
    calc |∑ b : Fin 4, ∑ d : Fin 4, allChristoffel P a p (u t) lam b d * deriv u t b * deriv u t d|
        ≤ ∑ b : Fin 4, ∑ d : Fin 4, |allChristoffel P a p (u t) lam b d * deriv u t b * deriv u t d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _b : Fin 4, ∑ _d : Fin 4, M_Γ * L * L := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hM_bd (u t) (hinK t ⟨ht.1.le, ht.2⟩) lam b d)
            (hv_bd b) (abs_nonneg _) hM_nn) (hv_bd d) (abs_nonneg _) (mul_nonneg hM_nn hL)
      _ = 16 * M_Γ * L ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Apply confined_curve_lipschitz_and_cauchy_endpoint to `deriv u` on `Ico ((τ₁ + T)/2) T`
  let τ₂ : ℝ := (τ₁ + T) / 2
  have hτ₂_lt : τ₂ < T := by dsimp [τ₂]; linarith
  have hτ₁_lt_τ₂ : τ₁ < τ₂ := by dsimp [τ₂]; linarith
  have hdu_c1 : ContDiffOn ℝ 1 (deriv u) (Ioo τ₁ T) := by
    have h := hu_c2.deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h
  have hdu_cont : ContinuousOn (deriv u) (Ico τ₂ T) :=
    hdu_c1.continuousOn.mono (fun t ht => ⟨hτ₁_lt_τ₂.trans_le ht.1, ht.2⟩)
  have hdu_diff : ∀ t ∈ Ioo τ₂ T, DifferentiableAt ℝ (deriv u) t ∧ ‖deriv (deriv u) t‖ ≤ 16 * M_Γ * L ^ 2 := by
    intro t ht
    have ht1 : t ∈ Ioo τ₁ T := ⟨hτ₁_lt_τ₂.trans ht.1, ht.2⟩
    exact ⟨(hdu_c1.contDiffAt (isOpen_Ioo.mem_nhds ht1)).differentiableAt (by norm_num), hode_acc t ht1⟩
  have hdu_K : ∀ t ∈ Ico τ₂ T, deriv u t ∈ Metric.closedBall (0 : KerrE4) L := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hvel t ⟨hτ₁_lt_τ₂.trans_le ht.1, ht.2⟩
  obtain ⟨_, v_star, _, _, hv_lim⟩ := confined_curve_lipschitz_and_cauchy_endpoint
    hτ₂_lt (by positivity) (isCompact_closedBall (0 : KerrE4) L) (Set.subset_univ _)
    (deriv u) hdu_cont hdu_diff hdu_K
  exact ⟨⟨u_star, hu_K, hu_tgt, hu_lim, hγ_lim⟩, ⟨v_star, hv_lim⟩⟩

/-- Non-vacuity and sharpness controls for `confined_curve_lipschitz_and_cauchy_endpoint`:
1. Unbounded trajectory `t ↦ (1 / (1 - t), 0, 0, 0)` on `[0, 1)` admits no limit in `KerrE4` as `t → 1⁻`;
2. Compactly confined but non-Lipschitz oscillatory trajectory `t ↦ (sin(1/(1-t)), 0, 0, 0)` stays
   inside the compact box `[-1, 1] × {0}³` on `[0, 1)` yet admits no limit as `t → 1⁻`. -/
theorem kerr_confined_endpoint_negative_controls :
    (¬ ∃ z : KerrE4, Tendsto (fun t : ℝ => fun i : Fin 4 => if i = 0 then (1 - t)⁻¹ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 z)) ∧
    ((∀ t ∈ Ico (0 : ℝ) 1,
        (fun i : Fin 4 => if i = 0 then Real.sin ((1 - t)⁻¹) else 0) ∈ Metric.closedBall (0 : KerrE4) 1) ∧
      ¬ ∃ z : KerrE4, Tendsto (fun t : ℝ => fun i : Fin 4 => if i = 0 then Real.sin ((1 - t)⁻¹) else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 z)) := by
  constructor
  · rintro ⟨z, hz⟩
    have h0 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 (z 0)) := by
      simpa using (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp hz
    have htop : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
      have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by
          have h1 : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
            (continuous_const.sub continuous_id).tendsto 1
          rw [sub_self] at h1
          exact h1.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (Set.mem_Iio.mp ht)
      exact tendsto_inv_nhdsGT_zero.comp hsub
    have hev1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), (1 - t)⁻¹ < z 0 + 1 := h0.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), z 0 + 1 < (1 - t)⁻¹ := htop.eventually (Filter.eventually_gt_atTop (z 0 + 1))
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    linarith
  · refine ⟨fun t _ => ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; split_ifs
      · simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _
      · simp
    · rintro ⟨z, hz⟩
      have h0 : Tendsto (fun t : ℝ => Real.sin ((1 - t)⁻¹)) (𝓝[<] (1 : ℝ)) (𝓝 (z 0)) := by
        simpa using (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp hz
      -- Two sequences converging to 1⁻ with sin = 1 and sin = -1
      let a (n : ℕ) : ℝ := 1 - (2 * Real.pi * (n : ℝ) + Real.pi / 2)⁻¹
      let b (n : ℕ) : ℝ := 1 - (2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2)⁻¹
      have ha_lim : Tendsto a atTop (𝓝[<] (1 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hpos (n : ℕ) : 0 < 2 * Real.pi * (n : ℝ) + Real.pi / 2 := by positivity
        have hinv : Tendsto (fun n : ℕ => (2 * Real.pi * (n : ℝ) + Real.pi / 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add tendsto_const_nhds))
        refine ⟨by simpa using tendsto_const_nhds.sub hinv, Filter.Eventually.of_forall fun n => ?_⟩
        rw [Set.mem_Iio]; dsimp [a]; linarith [inv_pos.mpr (hpos n)]
      have hb_lim : Tendsto b atTop (𝓝[<] (1 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hpos (n : ℕ) : 0 < 2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2 := by positivity
        have hinv : Tendsto (fun n : ℕ => (2 * Real.pi * (n : ℝ) + 3 * Real.pi / 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).atTop_add tendsto_const_nhds))
        refine ⟨by simpa using tendsto_const_nhds.sub hinv, Filter.Eventually.of_forall fun n => ?_⟩
        rw [Set.mem_Iio]; dsimp [b]; linarith [inv_pos.mpr (hpos n)]
      have hsa (n : ℕ) : Real.sin ((1 - a n)⁻¹) = 1 := by
        dsimp [a]; rw [sub_sub_cancel, inv_inv, add_comm,
          show Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + (n : ℕ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      have hsb (n : ℕ) : Real.sin ((1 - b n)⁻¹) = -1 := by
        dsimp [b]; rw [sub_sub_cancel, inv_inv, add_comm,
          show 3 * Real.pi / 2 + 2 * Real.pi * (n : ℝ) = Real.pi / 2 + Real.pi + (n : ℕ) * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
      have h1_lim : Tendsto (fun n : ℕ => Real.sin ((1 - a n)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
        simp_rw [hsa]; exact tendsto_const_nhds
      have hm1_lim : Tendsto (fun n : ℕ => Real.sin ((1 - b n)⁻¹)) atTop (𝓝 (-1 : ℝ)) := by
        simp_rw [hsb]; exact tendsto_const_nhds
      have hz1 : z 0 = 1 := tendsto_nhds_unique (h0.comp ha_lim) h1_lim
      have hz2 : z 0 = -1 := tendsto_nhds_unique (h0.comp hb_lim) hm1_lim
      linarith

/-- **Event-Horizon Radial Grönwall Barrier (`prop:stationary` (ii), `app_i.tex:143-144`):**
For ANY horizon radius `r_plus : ℝ`, constant `C_g : ℝ`, and `C¹` radial trajectory `r : ℝ → ℝ`:
1. (Finite interval `[0, T]`, `T ≥ 0`) If `ContinuousOn r (Icc 0 T)`, `∀ λ ∈ Ioo 0 T, HasDerivAt r (r' λ) λ ∧ r' λ ≤ C_g * (r λ - r_plus)`,
   and `r 0 ≤ r_plus`, then `r λ ≤ r_plus` for EVERY `λ ∈ Icc 0 T` (via the integrating factor
   `φ(λ) = exp(-C_g λ) * (r λ - r_plus)` having `φ' ≤ 0`);
2. (Global future non-escape `[0, ∞)`) If the same Grönwall inequality holds on `(0, ∞)` with
   `ContinuousOn r (Ici 0)` and `r 0 ≤ r_plus`, then `r λ ≤ r_plus` for EVERY `λ ≥ 0`, ruling out
   future escape to infinity (`¬ Tendsto r atTop atTop`). -/
theorem kerr_event_horizon_radial_gronwall_barrier
    (r_plus C_g : ℝ) (r r' : ℝ → ℝ) :
    (∀ T : ℝ, 0 ≤ T →
      ContinuousOn r (Icc 0 T) →
      (∀ lam ∈ Ioo 0 T, HasDerivAt r (r' lam) lam ∧ r' lam ≤ C_g * (r lam - r_plus)) →
      r 0 ≤ r_plus →
      ∀ lam ∈ Icc 0 T, r lam ≤ r_plus) ∧
    (ContinuousOn r (Ici 0) →
      (∀ lam : ℝ, 0 < lam → HasDerivAt r (r' lam) lam ∧ r' lam ≤ C_g * (r lam - r_plus)) →
      r 0 ≤ r_plus →
      (∀ lam : ℝ, 0 ≤ lam → r lam ≤ r_plus) ∧ ¬ Tendsto r atTop atTop) := by
  have hfin : ∀ T : ℝ, 0 ≤ T →
      ContinuousOn r (Icc 0 T) →
      (∀ lam ∈ Ioo 0 T, HasDerivAt r (r' lam) lam ∧ r' lam ≤ C_g * (r lam - r_plus)) →
      r 0 ≤ r_plus →
      ∀ lam ∈ Icc 0 T, r lam ≤ r_plus := by
    intro T hT hcont hderiv hr0 lam hlam
    let φ (t : ℝ) : ℝ := Real.exp (-C_g * t) * (r t - r_plus)
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hcont.sub continuousOn_const)
    have hφ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt φ (Real.exp (-C_g * t) * (r' t - C_g * (r t - r_plus))) t := by
      intro t ht
      have hexp : HasDerivAt (fun s => Real.exp (-C_g * s)) (Real.exp (-C_g * t) * (-C_g)) t := by
        have hlin : HasDerivAt (fun s => -C_g * s) (-C_g * 1) t := (hasDerivAt_id t).const_mul (-C_g)
        simpa [mul_one] using hlin.exp
      have hsub : HasDerivAt (fun s => r s - r_plus) (r' t) t := (hderiv t ht).1.sub_const r_plus
      convert hexp.mul hsub using 1
      ring
    have hφ_anti : AntitoneOn φ (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
        (fun t ht => (hφ_deriv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht' : t ∈ Ioo 0 T := by simpa [interior_Icc] using ht
      rw [(hφ_deriv t ht').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hderiv t ht').2)
    have hle : φ lam ≤ φ 0 := hφ_anti ⟨le_rfl, hT⟩ hlam hlam.1
    have hφ0 : φ 0 ≤ 0 := by
      dsimp [φ]; rw [mul_zero, Real.exp_zero, one_mul]; linarith
    have hφlam : Real.exp (-C_g * lam) * (r lam - r_plus) ≤ 0 := hle.trans hφ0
    have hsub_le : r lam - r_plus ≤ 0 :=
      nonpos_of_mul_nonpos_right hφlam (Real.exp_pos _)
    linarith
  refine ⟨hfin, fun hcont hderiv hr0 => ?_⟩
  have hglob : ∀ lam : ℝ, 0 ≤ lam → r lam ≤ r_plus := fun lam hlam =>
    hfin lam hlam (hcont.mono (fun t ht => ht.1)) (fun t ht => hderiv t ht.1) hr0 lam ⟨hlam, le_rfl⟩
  refine ⟨hglob, fun hesc => ?_⟩
  have hev1 : ∀ᶠ lam : ℝ in atTop, 0 ≤ lam := Filter.eventually_ge_atTop 0
  have hev2 : ∀ᶠ lam : ℝ in atTop, r_plus + 1 < r lam := hesc.eventually (Filter.eventually_gt_atTop (r_plus + 1))
  obtain ⟨lam, h0, hgt⟩ := (hev1.and hev2).exists
  linarith [hglob lam h0]

/-- **Sharp Escape Control for the Event-Horizon Grönwall Barrier:**
For EVERY `r_0 > r_plus` and `C_g > 0`, `r(λ) = r_plus + (r_0 - r_plus) * exp(C_g * λ)` satisfies
the EXACT same differential equation `r'(λ) = C_g * (r(λ) - r_plus)` with `r(0) = r_0 > r_plus`
and escapes strictly to `+∞` (`Tendsto r atTop atTop`), proving that the `r(0) ≤ r_plus`
horizon barrier is sharp! -/
theorem kerr_event_horizon_gronwall_sharp_escape_control
    (r_plus r_0 C_g : ℝ) (hr : r_plus < r_0) (hCg : 0 < C_g) :
    let r (lam : ℝ) : ℝ := r_plus + (r_0 - r_plus) * Real.exp (C_g * lam)
    r 0 = r_0 ∧
    (∀ lam : ℝ, HasDerivAt r (C_g * (r lam - r_plus)) lam) ∧
    Tendsto r atTop atTop := by
  intro r
  refine ⟨by simp [r], fun lam => ?_, ?_⟩
  · have hexp : HasDerivAt (fun s => Real.exp (C_g * s)) (Real.exp (C_g * lam) * C_g) lam := by
      have hlin : HasDerivAt (fun s => C_g * s) (C_g * 1) lam := (hasDerivAt_id lam).const_mul C_g
      simpa [mul_one] using hlin.exp
    have h1 := (hexp.const_mul (r_0 - r_plus)).const_add r_plus
    convert h1 using 1
    dsimp [r]; ring
  · have hexp : Tendsto (fun lam : ℝ => Real.exp (C_g * lam)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hCg)
    have hmul : Tendsto (fun lam : ℝ => (r_0 - r_plus) * Real.exp (C_g * lam)) atTop atTop :=
      hexp.const_mul_atTop (sub_pos.mpr hr)
    exact tendsto_const_nhds.add_atTop hmul

/-- **Exact Ingoing Kerr EF Quadratic-Form Decomposition (`prop:stationary` (ii)):**
On `fullMetric 1 M a x` (`r = x 1`, `θ = x 2`, `Σ = r² + a² cos²θ`, `Δ = r² - 2 M r + a²`,
`w = u₀ - a sin²θ u₃`):
`g_{EF}(u, u) = -(Δ / Σ) w² + 2 w u₁ + Σ u₂² + (sin²θ / Σ)((r² + a²) u₃ - a u₀)²`. -/
theorem kerr_ingoing_ef_causal_cone_identity
    (M a : ℝ) (x u : KerrE4)
    (hS : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2) :
    let r := x 1
    let S := r ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2
    let Q := (Real.sin (x 2)) ^ 2
    let Δ := r ^ 2 - 2 * M * r + a ^ 2
    let w := u 0 - a * Q * u 3
    (∑ i : Fin 4, ∑ j : Fin 4, fullMetric 1 M a x i j * u i * u j) =
      -(Δ / S) * w ^ 2 + 2 * w * u 1 + S * (u 2) ^ 2 +
        (Q / S) * ((r ^ 2 + a ^ 2) * u 3 - a * u 0) ^ 2 := by
  dsimp only
  rw [fullMetric_pairing 1 M a x u u]
  unfold C2KerrRingCurvature.coordinatePairing
  set r := x 1
  set Q := (Real.sin (x 2)) ^ 2
  set C := (Real.cos (x 2)) ^ 2
  set S := r ^ 2 + a ^ 2 * C
  have hS_ne : S ≠ 0 := hS.ne'
  have hQC : Q + C = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hC : C = 1 - Q := by linarith
  set u0 := u 0; set u1 := u 1; set u2 := u 2; set u3 := u 3
  field_simp [hS_ne]
  have hS_eq : S = r ^ 2 + a ^ 2 * (1 - Q) := by dsimp [S]; rw [hC]
  rw [hS_eq]
  ring

/-- **Kerr Ingoing-EF Causal-Cone-to-Radial-Inequality Lemma (`prop:stationary` (ii)):**
For subextremal Kerr parameters `|a| < M` (`r_+ = M + √(M² - a²)`, `r_- = M - √(M² - a²)`),
along ANY future-directed causal tangent vector `u` in the ingoing Kerr EF chart
(`fullMetric 1 M a x`, `g_{EF}(u, u) ≤ 0`, `0 < w := u₀ - a sin²θ u₃`) with `r = x 1 > 0`:
1. `Δ(r) = (r - r_+)(r - r_-)`;
2. `u₁ ≤ ((r - r_+)(r - r_-) / (2 Σ)) * w`;
3. For `r ≥ r_+` and `w ≤ B_w`: `u₁ ≤ (B_w / (2 r_+)) * (r - r_+)`;
4. Inside the horizon region `r_- ≤ r ≤ r_+`: `u₁ ≤ 0`. -/
theorem kerr_ef_causal_cone_radial_bound
    (M a : ℝ) (ha : |a| < M) (x u : KerrE4)
    (hr_pos : 0 < x 1)
    (hcausal : (∑ i : Fin 4, ∑ j : Fin 4, fullMetric 1 M a x i j * u i * u j) ≤ 0)
    (hw_pos : 0 < u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) :
    let r_p := M + Real.sqrt (M ^ 2 - a ^ 2)
    let r_m := M - Real.sqrt (M ^ 2 - a ^ 2)
    let S := (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2
    let w := u 0 - a * (Real.sin (x 2)) ^ 2 * u 3
    (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 = (x 1 - r_p) * (x 1 - r_m) ∧
    u 1 ≤ ((x 1 - r_p) * (x 1 - r_m) / (2 * S)) * w ∧
    (r_p ≤ x 1 → ∀ B_w : ℝ, w ≤ B_w → u 1 ≤ (B_w / (2 * r_p)) * (x 1 - r_p)) ∧
    (r_m ≤ x 1 → x 1 ≤ r_p → u 1 ≤ 0) := by
  dsimp only
  have hM_pos : 0 < M := lt_of_le_of_lt (abs_nonneg a) ha
  have hdisc : 0 < M ^ 2 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  have hS_pos : 0 < (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := by positivity
  have hfac : (x 1) ^ 2 - 2 * M * (x 1) + a ^ 2 =
      (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) := by
    have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc.le
    nlinarith
  have hid := kerr_ingoing_ef_causal_cone_identity M a x u hS_pos
  have hnonneg : 0 ≤ ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2) * (u 2) ^ 2 +
      ((Real.sin (x 2)) ^ 2 / ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) *
        (((x 1) ^ 2 + a ^ 2) * u 3 - a * u 0) ^ 2 := by positivity
  have hquad : 2 * (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) * u 1 ≤
      (((x 1) ^ 2 - 2 * M * (x 1) + a ^ 2) / ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) *
        (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) ^ 2 := by linarith
  have hu1 : u 1 ≤
      ((x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) /
        (2 * ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2))) *
        (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) := by
    rw [hfac] at hquad
    have h2w : 0 < 2 * (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) := by linarith
    have hdiv := (le_div_iff₀ h2w).mpr (by linarith :
      u 1 * (2 * (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3)) ≤
      ((x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) /
        ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) * (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) ^ 2)
    refine hdiv.trans_eq ?_
    field_simp [hw_pos.ne', hS_pos.ne']
  refine ⟨hfac, hu1, ?_, ?_⟩
  · intro hrp B_w hBw
    have hrp_pos : 0 < M + Real.sqrt (M ^ 2 - a ^ 2) := by positivity
    have hrm_nn : 0 ≤ M - Real.sqrt (M ^ 2 - a ^ 2) := by
      have : Real.sqrt (M ^ 2 - a ^ 2) ≤ M := by
        rw [Real.sqrt_le_left hM_pos.le]; nlinarith
      linarith
    have hratio : (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) /
        (2 * ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) ≤ 1 / (2 * (M + Real.sqrt (M ^ 2 - a ^ 2))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hS_ge : (x 1) ^ 2 ≤ (x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2 := by nlinarith [sq_nonneg (a * Real.cos (x 2))]
      nlinarith
    have hnum_nn : 0 ≤ x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2)) := sub_nonneg.mpr hrp
    have hprod : ((x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) /
        (2 * ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2))) * (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) ≤
        (B_w / (2 * (M + Real.sqrt (M ^ 2 - a ^ 2)))) * (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) := by
      have h1 : (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) /
          (2 * ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2)) ≤
          (1 / (2 * (M + Real.sqrt (M ^ 2 - a ^ 2)))) * (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) := by
        rw [mul_div_assoc, mul_comm (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2)))]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hratio hnum_nn
      calc ((x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) /
              (2 * ((x 1) ^ 2 + a ^ 2 * (Real.cos (x 2)) ^ 2))) * (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3)
          ≤ ((1 / (2 * (M + Real.sqrt (M ^ 2 - a ^ 2)))) * (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2)))) *
              (u 0 - a * (Real.sin (x 2)) ^ 2 * u 3) :=
            mul_le_mul_of_nonneg_right h1 hw_pos.le
        _ ≤ ((1 / (2 * (M + Real.sqrt (M ^ 2 - a ^ 2)))) * (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2)))) * B_w :=
            mul_le_mul_of_nonneg_left hBw (by positivity)
        _ = (B_w / (2 * (M + Real.sqrt (M ^ 2 - a ^ 2)))) * (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) := by ring
    exact hu1.trans hprod
  · intro hrm hrp
    have hnum_np : (x 1 - (M + Real.sqrt (M ^ 2 - a ^ 2))) * (x 1 - (M - Real.sqrt (M ^ 2 - a ^ 2))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hrp) (sub_nonneg.mpr hrm)
    exact hu1.trans (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)) hw_pos.le)

/-- **Kerr Ingoing-EF Causal Curve Horizon Non-Escape Theorem (`prop:stationary` (ii)):**
Wires the literal Kerr ingoing-EF metric `fullMetric 1 M a` (`kerr_ef_causal_cone_radial_bound`)
directly into `kerr_event_horizon_radial_gronwall_barrier`:
for ANY subextremal Kerr parameters `|a| < M` (`r_+ = M + √(M² - a²)`) and ANY `C¹` future-directed
causal curve `γ : ℝ → KerrE4` in the ingoing EF chart (`g_{EF}(γ', γ') ≤ 0`, `0 < w(t) ≤ B_w` where
`w(t) = γ'(t)₀ - a sin²(θ(t)) γ'(t)₃`) starting inside or on the event horizon (`γ(0)₁ ≤ r_+`):
1. On every finite interval `[0, T]` (`T ≥ 0`), `γ(t)₁ ≤ r_+` for ALL `t ∈ [0, T]`;
2. On `[0, ∞)`, `γ(t)₁ ≤ r_+` for ALL `t ≥ 0`, and `γ(t)₁` NEVER escapes to `+∞`
   (`¬ Tendsto (fun t => γ t 1) atTop atTop`). -/
theorem kerr_ef_causal_curve_horizon_non_escape
    (M a B_w : ℝ) (ha : |a| < M)
    (γ γ' : ℝ → KerrE4) :
    let r_p := M + Real.sqrt (M ^ 2 - a ^ 2)
    (∀ T : ℝ, 0 ≤ T →
      ContinuousOn (fun t => γ t 1) (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s => γ s 1) (γ' t 1) t ∧
        (∑ i : Fin 4, ∑ j : Fin 4, fullMetric 1 M a (γ t) i j * γ' t i * γ' t j) ≤ 0 ∧
        0 < γ' t 0 - a * (Real.sin (γ t 2)) ^ 2 * γ' t 3 ∧
        γ' t 0 - a * (Real.sin (γ t 2)) ^ 2 * γ' t 3 ≤ B_w) →
      γ 0 1 ≤ r_p →
      ∀ t ∈ Icc 0 T, γ t 1 ≤ r_p) ∧
    (ContinuousOn (fun t => γ t 1) (Ici 0) →
      (∀ t : ℝ, 0 < t → HasDerivAt (fun s => γ s 1) (γ' t 1) t ∧
        (∑ i : Fin 4, ∑ j : Fin 4, fullMetric 1 M a (γ t) i j * γ' t i * γ' t j) ≤ 0 ∧
        0 < γ' t 0 - a * (Real.sin (γ t 2)) ^ 2 * γ' t 3 ∧
        γ' t 0 - a * (Real.sin (γ t 2)) ^ 2 * γ' t 3 ≤ B_w) →
      γ 0 1 ≤ r_p →
      (∀ t : ℝ, 0 ≤ t → γ t 1 ≤ r_p) ∧ ¬ Tendsto (fun t => γ t 1) atTop atTop) := by
  dsimp only
  set r_p : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)
  have hM_pos : 0 < M := lt_of_le_of_lt (abs_nonneg a) ha
  have hrp_pos : 0 < r_p := by dsimp [r_p]; positivity
  have hfin : ∀ T : ℝ, 0 ≤ T →
      ContinuousOn (fun t => γ t 1) (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, HasDerivAt (fun s => γ s 1) (γ' t 1) t ∧
        (∑ i : Fin 4, ∑ j : Fin 4, fullMetric 1 M a (γ t) i j * γ' t i * γ' t j) ≤ 0 ∧
        0 < γ' t 0 - a * (Real.sin (γ t 2)) ^ 2 * γ' t 3 ∧
        γ' t 0 - a * (Real.sin (γ t 2)) ^ 2 * γ' t 3 ≤ B_w) →
      γ 0 1 ≤ r_p →
      ∀ t ∈ Icc 0 T, γ t 1 ≤ r_p := by
    intro T hT hcont hhyp hr0 t₁ ht₁
    by_contra hgt
    push_neg at hgt
    let S : Set ℝ := {t ∈ Icc 0 t₁ | γ t 1 ≤ r_p}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, hr0⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun t ht => ht.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd h0S
    have ht₀_le : t₀ ≤ t₁ := csSup_le ⟨0, h0S⟩ (fun t ht => ht.1.2)
    have hS_closed : IsClosed S := by
      have hcont1 : ContinuousOn (fun t => γ t 1) (Icc 0 t₁) :=
        hcont.mono (fun t ht => ⟨ht.1, ht.2.trans ht₁.2⟩)
      have hpre := hcont1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := r_p))
      simpa [S, Set.preimage, Set.mem_inter_iff] using hpre
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have hr_t₀ : γ t₀ 1 ≤ r_p := ht₀_mem.2
    have hshift := (kerr_event_horizon_radial_gronwall_barrier r_p (B_w / (2 * r_p))
      (fun s => γ (t₀ + s) 1) (fun s => γ' (t₀ + s) 1)).1 (t₁ - t₀) (sub_nonneg.mpr ht₀_le)
      (by
        have hcomp : ContinuousOn (fun s => t₀ + s) (Icc 0 (t₁ - t₀)) :=
          continuousOn_const.add continuousOn_id
        refine hcont.comp hcomp (fun s hs => ?_)
        exact ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩)
      (fun s hs => by
        have ht_in : t₀ + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2, ht₁.2]⟩
        obtain ⟨hd, hc, hw_pos, hw_le⟩ := hhyp (t₀ + s) ht_in
        have hr_gt : r_p < γ (t₀ + s) 1 := by
          by_contra hle
          push_neg at hle
          have hmem : t₀ + s ∈ S := ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hle⟩
          have hle_sup : t₀ + s ≤ t₀ := le_csSup hS_bdd hmem
          linarith [hs.1]
        have hr_pos : 0 < γ (t₀ + s) 1 := hrp_pos.trans hr_gt
        have hcone := (kerr_ef_causal_cone_radial_bound M a ha (γ (t₀ + s)) (γ' (t₀ + s))
          hr_pos hc hw_pos).2.2.1 hr_gt.le B_w hw_le
        have hhd : HasDerivAt (fun u => γ (t₀ + u) 1) (γ' (t₀ + s) 1) s := by
          have hadd : HasDerivAt (fun u => t₀ + u) 1 s := by
            simpa using (hasDerivAt_id s).const_add t₀
          simpa [mul_one] using hd.comp s hadd
        exact ⟨hhd, hcone⟩)
      (by simpa [add_zero] using hr_t₀)
      (t₁ - t₀) ⟨sub_nonneg.mpr ht₀_le, le_rfl⟩
    simp only [add_sub_cancel] at hshift
    linarith
  refine ⟨hfin, fun hcont hhyp hr0 => ?_⟩
  have hglob : ∀ t : ℝ, 0 ≤ t → γ t 1 ≤ r_p := fun t ht =>
    hfin t ht (hcont.mono (fun s hs => hs.1)) (fun s hs => hhyp s hs.1) hr0 t ⟨ht, le_rfl⟩
  refine ⟨hglob, fun hesc => ?_⟩
  have hev1 : ∀ᶠ t : ℝ in atTop, 0 ≤ t := Filter.eventually_ge_atTop 0
  have hev2 : ∀ᶠ t : ℝ in atTop, r_p + 1 < γ t 1 := hesc.eventually (Filter.eventually_gt_atTop (r_p + 1))
  obtain ⟨t, h0, hgt⟩ := (hev1.and hev2).exists
  linarith [hglob t h0]

end StationaryKerrEndpointAndGronwall

/-! ### Axiom Verification on All Exported Theorems -/

/-- Unit-width specialization of the clipping return. -/
theorem bohr_hard_clip_published_rmt_fidelity_return
    {lam c_ext C_en : ℝ} (hlam : 0 < lam) (hc_ext : 0 < c_ext) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (pkg : PublishedRMTEdgePackage lam c_ext D hD)
    (A L B₀ B₁ : ℕ → ℝ) (φ φ' : ℕ → ℝ → ℝ) (hL : ∀ m, 0 ≤ L m)
    (hMeas : ∀ m, Measurable (φ m))
    (hφ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + 1)) (b + 1) → HasDerivAt (φ m) (φ' m z) z)
    (h₀ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + 1)) (b + 1) → |φ m z| ≤ B₀ m)
    (h₁ :
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      ∀ m z, z ∈ Ioo (-(b + 1)) (b + 1) → |φ' m z| ≤ B₁ m)
    (hs₀ : Summable (fun m => |A m| * (m + 1 : ℝ) ^ 2 * L m * B₀ m))
    (hs₁ : Summable (fun m => |A m| * (m + 1 : ℝ) ^ 2 * L m * B₁ m))
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) A L φ s))
        (clock n s)) Qubit (K n s)) :
    letI := pkg.instMeasB
    letI := pkg.instProbB
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let μwallP (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨μwall n, (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    let ν_Airy : ProbabilityMeasure ℝ :=
      ⟨pkg.μ_B.map pkg.Λ₂, Measure.isProbabilityMeasure_map pkg.hΛ₂_meas.aemeasurable⟩
    let ν_Bohr : ProbabilityMeasure ℝ :=
      ν_Airy.map (continuous_const.mul continuous_id : Continuous (fun t : ℝ => Real.pi ^ (-(2 / 3 : ℝ)) * t)).aemeasurable
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam) A L φ
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, Integrable (F n) (μwall n)) →
    ContDiff ℝ 4 (bohrC4GlobalPotential q c_ext) ∧
    (0 < bohrRawQEdgeScale lam ∧ ∃ R : ℝ → ℝ,
      (fun ell => R ell - 1) =O[𝓝 (0 : ℝ)] (fun ell => ell) ∧
      ∀ ell ∈ Set.Icc 0 (2 * bohrRawRadius lam * (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)),
        bohrRawQDensity lam (bohrRawRadius lam - ell / (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam)) /
          (Real.pi ^ (2 / 3 : ℝ) * bohrRawQEdgeScale lam) =
        (1 / Real.pi) * Real.sqrt ell * R (ell / Real.pi ^ (2 / 3 : ℝ))) ∧
    (Tendsto (fun n => (μwallP n).map
        ((measurable_const.mul (measurable_const.sub
          (measurable_pi_apply (bohrTopDiary (hD n) 0)))).aemeasurable :
          AEMeasurable (bohrRawSecondEdge lam 1 (hD n)) (μwallP n : Measure (Fin (D n) → ℝ))))
        atTop (𝓝 ν_Bohr) ∧
      (ν_Bohr : Measure ℝ) (Set.Iio (0 : ℝ)) = (ν_Airy : Measure ℝ) (Set.Iio (0 : ℝ)) ∧
      ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Bohr : Measure ℝ) (Set.Iio (-Real.pi ^ (-(2 / 3 : ℝ)))) ∧
      ENNReal.ofReal (Real.exp (-430) / 9) ≤ (ν_Bohr : Measure ℝ) (Set.Iio (0 : ℝ))) ∧
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 := by
  exact bohr_hard_clip_on_wall_neighborhood (margin := 1) (by norm_num) hlam hc_ext hC_en
    D hD hDlim pkg A L B₀ B₁ φ φ' hL hMeas hφ h₀ h₁ hs₀ hs₁ O g Ω δ hδ clock decoder

#print axioms fejer_kernel_nonneg_and_tail_bound
#print axioms pos_semidef_energy_form_interference_bound
#print axioms thermal_perturbative_seed_floor
#print axioms thermal_perturbative_seed_floor_and_conserved_cooling
#print axioms thermal_perturbative_cooling_nonvacuous_and_control
#print axioms thermal_heat_aligned_decay_rate_one_bit_and_bell_return
#print axioms thermal_heat_aligned_decay_nonvacuous
#print axioms thermal_herald_unscaled_eq_row_stack
#print axioms thermal_ohmic_span_truncation_heralded_return
#print axioms thermal_ohmic_span_truncation_nonvacuous
#print axioms emission_schrodinger_to_markov_cascade_purity_and_diamond_return
#print axioms emission_schrodinger_to_markov_budget_sharp
#print axioms emission_cavity_to_lead_two_step_channel_transfer
#print axioms bohr_raw_potential_contDiff_four
#print axioms bohr_raw_radius_lt_wall
#print axioms bohr_c4_global_potential_properties
#print axioms bohr_raw_edge_rrv_to_qedge_scaling_conversion
#print axioms bohr_hard_clip_published_rmt_fidelity_return
#print axioms bohr_hard_clip_edge_nonvacuous_and_control
#print axioms bohr_fixed_q_to_scaled_edge_kernel_bridge
#print axioms canonical_q_edge_density_integral_eq_one
#print axioms bohr_raw_q_probability_measure_isProb
#print axioms bohr_raw_q_probability_measure_integral
#print axioms bohr_stage2_to_stage3_generator_and_semigroup_intertwining
#print axioms bohr_cooling_published_rmt_draw_return
#print axioms bohr_dark_plus_published_rmt_draw_return
#print axioms bohr_rmt_draw_packages_nonvacuous
#print axioms native_x_word_matrix
#print axioms native_toffoli_word_matrix
#print axioms controlled_h_word_matrix
#print axioms controlled_s_word_matrix
#print axioms controlled_t_word_matrix
#print axioms headerMuxWire_card
#print axioms compileHeaderBranch_exact_action
#print axioms cq_header_multiplexer_compiler_exact
#print axioms muxDiscard_compileHeaderMux_muxPrep
#print axioms compiledMuxReceiverOutput_eq_receiver256Output
#print axioms cq_header_compiler_receiver_127_return
#print axioms confined_curve_lipschitz_and_cauchy_endpoint
#print axioms kerr_confined_geodesic_position_and_velocity_endpoint
#print axioms kerr_confined_endpoint_negative_controls
#print axioms kerr_event_horizon_radial_gronwall_barrier
#print axioms kerr_event_horizon_gronwall_sharp_escape_control
#print axioms kerr_ingoing_ef_causal_cone_identity
#print axioms kerr_ef_causal_cone_radial_bound
#print axioms kerr_ef_causal_curve_horizon_non_escape

end SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn
