import SixBirdsBH.Replica.Gravitational.SourceReturn
import SixBirdsBH.Evaporation.JTFiniteJunctionCost
import SixBirdsBH.Replica.Scrambling.NativeGramReturn
import SixBirdsBH.Closure.SourceIndependence.DesignFailure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical JT/EOW Source Return for `prop:replica` (iv)

This module mechanizes the four controlled-model replica requirements of `prop:replica` (iv)
in one public Lean file, composing cleanly with the existing public infrastructure in
`JTFiniteJunctionCost`, `FullGram`, `GaussianFrames`, `MomentChannels`, `NativeGramReturn`,
`DesignFailure`, `SourceReturn`, and `Crowding`:

1. **Continuum JT/EOW (`REPLICA_CONTINUUM_JT_EINSTEIN`):**
   - Eighth-moment Markov exclusion for the spectral box `E_box = {r ∈ [1/2, 3/2]^ι}`:
     `μ(E_boxᶜ) ≤ 256 · M_8 · κ^{-8}`.
   - OWN-normalized quotient reweighting stability under restricting to `E_box`:
     `Z_* ≥ d_N / 2` and `|E[N·1_box]/E[D·1_box] - E[N]/E[D]| ≤ 4 · μ(E_boxᶜ) / d_N`.
   - Preservation of the `O(κ^{-4})` first-Euler continuum return (matching
     `JtEowEulerQuotient.jt_eow_uniform_large_kappa_family_return`) under spectral-box
     reweighting (error shift `O(κ^{-8})` absorbed into `κ^{-4}`).

2. **Physical Emission Clock (`REPLICA_PHYSICAL_EVAPORATION_CLOCK`):**
   - General `C¹` ramp lower bound `W_join ≥ N π / (8 δ)` via Cauchy–Schwarz on `[-δ, 0]`,
     compared sharply against `JTFiniteJunctionCost.controllerWork N δ = 5 N π / (28 δ)`
     (exact ratio `10/7 > 1`).
   - Exact sourced JT Ward/anomaly energy-work conservation ledger
     `E(0) - E(-δ) + ∫ k sin²(θ) E = ∫ (N/(4π)) (θ')²` and integrating-factor positivity
     `E(u) ≥ E_0 exp(-∫_{-δ}^u k sin² θ) > 0` (for all `k : ℝ`).
   - General finite-dimensional body-trace cancellation of any ambient body unitary `U_free`,
     plus the explicit 16-dim body × 2-dim bath × 2-dim ref noncommuting packet-body clock
     (`[H, P] ≠ 0`, `P U_free F = 0`, Hermitian unitary physical packet-SWAP `S`, tracked
     release giving exact bath density `diag(7/8, 1/8)` and reference `I_2 / 2`, versus the
     false untracked route giving pure bath `diag(1, 0)`).

3. **Comparison of Finite and Island Rows (`REPLICA_FINITE_AND_ISLAND_ROW_COMPARISON`):**
   - Explicit `8 × 2` canonical isometry `Q_0` (`Q_0ᴴ Q_0 = I_2`) yielding reduced 1-qubit
     radiation density `diag(7/8, 1/8)` and purity `25/32`.
   - Exact middle-bin purity stability interval: every `p ∈ [93/128, 107/128]` (containing
     `[47/64, 53/64]` and `25/32`) satisfies `1/8 < p^4 < 1/2` (`1/4 < -log₂ p < 3/4`,
     strictly inside the `j = 2` middle bin `1/2`), whereas every Clifford cut purity
     `p ∈ {1, 1/2}` fails `1/8 < p^4 < 1/2`.
   - Positivity of the explicit constant `canonicalMiddleBinPStar = e^{-3} (1/512)^{32} / 16! > 0`,
     and exact TV discrepancy `TV μ ν ≥ p_mid > 0` plus the positive-mass / zero-prediction
     support witness (`0 < μ.mass b_mid ∧ (FiniteLaw.point b_isl).mass b_mid = 0`, from which
     infinite unregularized KL loss follows) for any `FiniteLaw` placing supplied mass
     `≥ p_mid > 0` on `b_mid` against any comparison law placing mass `0` there.
   - Universal qubit Bloch identity (`C2` Fredholm annihilator `χ = (3, -7, 4)`): for EVERY
     2×2 density `ρ`, `3 - 7 Tr(ρ²) + 4 Tr(ρ⁴) = x(x - 1)/2 ≤ 0` (`x = 2 Tr(ρ²) - 1 ∈ [0, 1]`),
     vanishing iff `Tr(ρ²) ∈ {1/2, 1}`, bounded above by `-231/2048` on the narrower purity
     window `[47/64, 53/64]`; hence ensemble C2 value `≤ -(231/4096) p_* < 0` for any
     `FiniteLaw` placing supplied mass `≥ p_*/2` on the narrower purity window `[47/64, 53/64]`
     (strictly stronger than full middle-bin mass, since a qubit with spectrum `(3/4, 1/4)` has
     purity `5/8` inside the full middle bin yet Bloch functional `-3/32 > -231/2048`); plus
     algebraic rational identities for `haarMeanPurity` and exact rational evaluations on the
     stated `D=8, K=2, r=2` reference moment tuples `(4/7, 291/1232)` (Haar), `(4/7, 1/4)`
     (uniform Clifford, residual `-17/308`, fourth-moment gap `17/1232`), and `10/17 ≠ 4/7`
     (unwhitened Gaussian).

4. **Source Selection with Independence (`REPLICA_SOURCE_SELECTION_AND_INDEPENDENCE`):**
   - Spectral-box quadratic/Hilbert–Schmidt norm controls (`‖R^{-1/2}‖ ≤ √2`, `‖F‖ ≤ √(3/2)`,
     `Tr(Bᴴ B), Tr(Cᴴ C) ≤ 2 T_cut`).
   - Full canonical unitary exposure `U_0 = canonicalFullGramUnitary F B = A_B^{-1/2} S_B R^{-1/2} = Q_Bᴴ O`:
     exact unitarity, left physical-carrier gauge invariance `F ↦ V F`, right equivariance
     `B ↦ B V`, measurability on `(F, B)`, and completed-frame unitary `U = Q_Bᴴ (O w_q)`
     recovering literal code injection `U J = Q_Bᴴ Q_C` (composing with
     `GaussianFrames.fullGramUnitary_gaussian_haar`).
   - Bounded-precision strict-slack + noisy-calibration native-word realizer on
     `momentChannelDiamondDistance μ 2 U_0 D_x`: given measurable canonical frame/basis maps
     `(F, B)` defining the literal canonical exposure `U_0 = canonicalFullGramUnitaryGroup F B`,
     a finite native-word net `(L, word)` covering unitary encodings within strict slack
     `0 < ρ < η = 1/(16N)` (`χ = η - ρ > 0`), and a measurable noisy calibration readout `U_hat`
     matching `U_0` within `χ / 4` up to phase on measurable event `G` (`(μ Gᶜ).toReal ≤ p_cal`),
     constructs via `measurable_native_net_selector` a measurable phase-invariant selector
     `choice` whose literally executed native-word unitary
     `D_x = nativeGramWordUnitary L word ∘ choice ∘ U_hat` satisfies
     `momentChannelDiamondDistance μ 2 U_0 D_x ≤ 4 ρ + χ + 2 p_cal` (`< 1/(4N)` for `p_cal = 0`,
     `≤ 1/(4N)` whenever `p_cal ≤ 3 χ / 2`).
   - Canonical-to-material port join `W = ∑_j |v_0⟩⟨V_j| ⊗ |some j⟩⟨none|` on `M × Option N`:
     exact partial-isometry relations `Wᴴ W = P_in`, `W Wᴴ = P_out`, `P_in P_out = 0` (even
     when `v_0` lies inside the span of `V`), Hermitian generator `h = W + Wᴴ` with `h³ = h`,
     exact unitary ODE flow `U_port θ` solving `U_port' = -i h U_port`, exact `θ = π/2`
     logical-to-material transfer `U_port(π/2)(V ψ ⊗ |vac⟩) = -i (v_0 ⊗ J ψ)` with arbitrary
     untouched reference and exact body-trace identity channel, plus smooth pulse area `π/2`.
   - Robust negative scrambling-independence witness (`¬ Γ_scr`): composes with `DesignFailure`
     and `MatrixTraceNorm` to prove that every unitary ensemble within phase-quotient operator-norm
     distance `δ` of a fixed deterministic unitary `U_h` has order-2 Hilbert–Schmidt error
     `≥ (1 - 4 δ) ‖populationTest a b‖` (with `‖populationTest a b‖ = √(2N)` and
     `traceNorm (HS.toMatrix (populationTest a b)) = 2N`), rejecting `HSDesign` at `1/4` AND
     giving the kernel-proved trace-norm lower bound
     `traceNorm Y_norm ≥ (1 - 4 δ) / √(2N) ≥ 1 / N - 4 δ ≥ 3 / (4N) > 1 / (4N)` on the normalized
     trace-norm-1 input `X_norm = (2N)⁻¹ • HS.toMatrix (populationTest a b)` (`traceNorm X_norm = 1`)
     for every `δ ≤ 1 / (16N)`, `N ≥ 2` (thus rejecting diamond error `e_2 ≤ 1 / (4N)`).

### Declared Scope Boundaries (What Remains Open Outside Lean)
Constructing the infinite-dimensional native-wall OP/RH determinantal point process and
deriving its uniform eighth-moment/cumulant rates; deriving the canonical JT/EOW probability
lower bounds `μ(p_2 ∈ [47/64, 53/64]) ≥ p_* / 2` and `μ(middle_bin) ≥ p_*` from the JT/EOW
measure; deriving the exact `D = 8, K = 2, r = 2` Haar, uniform Clifford, and unwhitened
Gaussian moment tuples `(4/7, 291/1232)`, `(4/7, 1/4)`, and `10/17` by integrating over their
respective probability measures (Lean verifies the universal Bloch C2 identity, ensemble
separation from supplied `FiniteLaw` mass `≥ p_*/2` on the narrower window `[47/64, 53/64]`,
the algebraic `haarMeanPurity` identities, and exact rational evaluations on those stated
moment tuples); supplying the physical calibration event `G` and finite native-word cover on
a concrete hardware/source realization; the infinite-dimensional QFT Dirac point-split
scattering law; canonical JT contour sewing with higher-genus/connected-wormhole sums; Borel
measurability of infinite-dimensional Gram completions; and local 4D/coupled stress/hardware
realizations remain in the written mathematical analysis.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped Topology Interval RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set
open SixBirdsQGGR
open SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.JTFiniteJunctionCost
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Singularity.Crowding
open SixBirdsBH.Closure.SourceIndependence.DesignFailure
open SixBirdsBH.Limits.NativeMomentRepresentation
open SixBirdsBH.Limits.NativeMomentPurity
open SixBirdsBH.Limits.NativeWordSource

namespace SixBirdsBH.Replica.Gravitational

local instance canonicalMatrixMeasurable (P Q : Type*) : MeasurableSpace (CMatrix P Q) := borel _
local instance canonicalMatrixBorel (P Q : Type*) : BorelSpace (CMatrix P Q) := ⟨rfl⟩

/-! ## Section 1: Continuum JT/EOW Spectral-Box Formation & OWN Reweighting Stability -/

/-- The spectral box event `E_box = {ω | ∀ i, r ω i ∈ [1/2, 3/2]}`. -/
def spectralBoxEvent {Ω ι : Type*} (r : Ω → ι → ℝ) : Set Ω :=
  {ω | ∀ i : ι, (1 / 2 : ℝ) ≤ r ω i ∧ r ω i ≤ 3 / 2}

/-- Eighth-moment Markov exclusion for the spectral box `r ∈ [1/2, 3/2]^ι`:
whenever `∫ (∑ i, (r ω i - 1)^8) ∂μ ≤ M_8 · κ^{-8}`, the complement has probability at most
`256 · M_8 · κ^{-8}` (and `≤ 1/4` once `1024 · M_8 ≤ κ^8`). -/
theorem jt_spectral_box_markov_exclusion
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ι → ℝ) (κ M_8 : ℝ)
    (hκ : 0 < κ)
    (hr_meas : ∀ i, Measurable (fun ω => r ω i))
    (hr8_int : Integrable (fun ω => ∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) μ)
    (h8 : ∫ ω, (∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) ∂μ ≤ M_8 * κ ^ (-8 : ℤ)) :
    MeasurableSet (spectralBoxEvent r) ∧
    (μ (spectralBoxEvent r)ᶜ).toReal ≤ 256 * M_8 * κ ^ (-8 : ℤ) ∧
    (1024 * M_8 ≤ κ ^ (8 : ℕ) → (μ (spectralBoxEvent r)ᶜ).toReal ≤ 1 / 4) := by
  have hmeas_box : MeasurableSet (spectralBoxEvent r) := by
    have heq : spectralBoxEvent r = ⋂ i : ι, {ω | (1 / 2 : ℝ) ≤ r ω i ∧ r ω i ≤ 3 / 2} := by
      ext ω; simp [spectralBoxEvent]
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_le measurable_const (hr_meas i)).inter
      (measurableSet_le (hr_meas i) measurable_const)
  have hpoint : ∀ ω, (spectralBoxEvent r)ᶜ.indicator (fun _ => (1 : ℝ)) ω ≤
      256 * (∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) := by
    intro ω
    have hsum_nn : 0 ≤ ∑ i : ι, (r ω i - 1) ^ (8 : ℕ) :=
      Finset.sum_nonneg fun i _ => (even_iff_two_dvd.mpr ⟨4, rfl⟩).pow_nonneg _
    by_cases hω : ω ∈ (spectralBoxEvent r)ᶜ
    · rw [Set.indicator_of_mem hω]
      simp only [Set.mem_compl_iff, spectralBoxEvent, Set.mem_setOf_eq, not_forall] at hω
      obtain ⟨i₀, hi₀⟩ := hω
      have habs : (1 / 2 : ℝ) < |r ω i₀ - 1| := by
        rw [lt_abs]
        by_cases h1 : (1 / 2 : ℝ) ≤ r ω i₀
        · have h2 : 3 / 2 < r ω i₀ := lt_of_not_ge (fun h => hi₀ ⟨h1, h⟩)
          left; linarith
        · right; linarith
      have hpow : (1 / 256 : ℝ) ≤ (r ω i₀ - 1) ^ (8 : ℕ) := by
        have hsq : (1 / 2 : ℝ) ^ (8 : ℕ) ≤ |r ω i₀ - 1| ^ (8 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (le_of_lt habs) 8
        have heven : |r ω i₀ - 1| ^ (8 : ℕ) = (r ω i₀ - 1) ^ (8 : ℕ) := by
          rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
        rw [heven] at hsq
        norm_num at hsq
        exact hsq
      have hsingle : (r ω i₀ - 1) ^ (8 : ℕ) ≤ ∑ i : ι, (r ω i - 1) ^ (8 : ℕ) :=
        Finset.single_le_sum (fun i _ => (even_iff_two_dvd.mpr ⟨4, rfl⟩).pow_nonneg (r ω i - 1))
          (Finset.mem_univ i₀)
      linarith
    · rw [Set.indicator_of_notMem hω]
      linarith
  have hind_int : Integrable ((spectralBoxEvent r)ᶜ.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hmeas_box.compl
  have hmarkov : (μ (spectralBoxEvent r)ᶜ).toReal ≤ 256 * M_8 * κ ^ (-8 : ℤ) := by
    have hint_eq : (μ (spectralBoxEvent r)ᶜ).toReal =
        ∫ ω, (spectralBoxEvent r)ᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
      rw [integral_indicator_const (1 : ℝ) hmeas_box.compl]
      simp [smul_eq_mul, Measure.real]
    rw [hint_eq]
    calc
      ∫ ω, (spectralBoxEvent r)ᶜ.indicator (fun _ => (1 : ℝ)) ω ∂μ
          ≤ ∫ ω, 256 * (∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) ∂μ :=
        integral_mono hind_int (hr8_int.const_mul 256) hpoint
      _ = 256 * ∫ ω, (∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) ∂μ := integral_const_mul _ _
      _ ≤ 256 * (M_8 * κ ^ (-8 : ℤ)) := mul_le_mul_of_nonneg_left h8 (by norm_num)
      _ = 256 * M_8 * κ ^ (-8 : ℤ) := by ring
  refine ⟨hmeas_box, hmarkov, fun hthr => ?_⟩
  have hκ8_pos : 0 < κ ^ (8 : ℕ) := pow_pos hκ 8
  have hstep : 256 * M_8 * κ ^ (-8 : ℤ) ≤ 1 / 4 := by
    have hz : κ ^ (-8 : ℤ) = (κ ^ (8 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz, ← div_eq_mul_inv]
    exact (div_le_iff₀ hκ8_pos).mpr (by linarith)
  exact hmarkov.trans hstep

/-- OWN-normalized quotient reweighting stability under spectral-box restriction `E_box`:
for integrable `N, D` with `0 ≤ D ≤ 1`, `|N| ≤ D`, full denominator floor `d_N ≤ ∫ D`, and
excluded box mass `p_exc = (μ E_boxᶜ).toReal ≤ d_N / 2`:
1. The restricted OWN denominator satisfies `d_N / 2 ≤ ∫_{E_box} D`;
2. The OWN quotient shifts by at most `4 · p_exc / d_N`. -/
theorem jt_spectral_box_own_reweighting_stability
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E_box : Set Ω) (hE : MeasurableSet E_box)
    (N D : Ω → ℝ) (d_N : ℝ)
    (hdN : 0 < d_N)
    (hN_int : Integrable N μ) (hD_int : Integrable D μ)
    (hD_nn : ∀ ω, 0 ≤ D ω) (hD_le : ∀ ω, D ω ≤ 1)
    (hN_le_D : ∀ ω, |N ω| ≤ D ω)
    (hD_floor : d_N ≤ ∫ ω, D ω ∂μ)
    (hp_small : (μ E_boxᶜ).toReal ≤ d_N / 2) :
    d_N / 2 ≤ ∫ ω in E_box, D ω ∂μ ∧
    |(∫ ω in E_box, N ω ∂μ) / (∫ ω in E_box, D ω ∂μ) -
        (∫ ω, N ω ∂μ) / (∫ ω, D ω ∂μ)| ≤
      4 * (μ E_boxᶜ).toReal / d_N := by
  set p_exc := (μ E_boxᶜ).toReal
  set I_N := ∫ ω, N ω ∂μ
  set I_D := ∫ ω, D ω ∂μ
  set I_Nb := ∫ ω in E_box, N ω ∂μ
  set I_Db := ∫ ω in E_box, D ω ∂μ
  set dN := ∫ ω in E_boxᶜ, N ω ∂μ
  set dD := ∫ ω in E_boxᶜ, D ω ∂μ
  have hsplit_N : I_Nb + dN = I_N := integral_add_compl hE hN_int
  have hsplit_D : I_Db + dD = I_D := integral_add_compl hE hD_int
  have hdD_nn : 0 ≤ dD := integral_nonneg fun ω => hD_nn ω
  have hdD_le : dD ≤ p_exc := by
    have h1 : dD ≤ ∫ _ in E_boxᶜ, (1 : ℝ) ∂μ :=
      integral_mono hD_int.integrableOn (integrableOn_const (by simp)) fun ω => hD_le ω
    simpa [p_exc] using h1
  have hdN_le : |dN| ≤ dD := by
    calc
      |dN| ≤ ∫ ω in E_boxᶜ, |N ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω in E_boxᶜ, D ω ∂μ :=
        integral_mono hN_int.abs.integrableOn hD_int.integrableOn fun ω => hN_le_D ω
  have hIN_le : |I_N| ≤ I_D := by
    calc
      |I_N| ≤ ∫ ω, |N ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, D ω ∂μ := integral_mono hN_int.abs hD_int hN_le_D
  have hIDb_floor : d_N / 2 ≤ I_Db := by linarith
  have hID_pos : 0 < I_D := lt_of_lt_of_le hdN hD_floor
  have hIDb_pos : 0 < I_Db := lt_of_lt_of_le (by linarith) hIDb_floor
  refine ⟨hIDb_floor, ?_⟩
  have hdiff_eq : I_Nb / I_Db - I_N / I_D = (I_N * dD - dN * I_D) / (I_Db * I_D) := by
    have hNb : I_Nb = I_N - dN := by linarith
    have hDb : I_Db = I_D - dD := by linarith
    rw [hNb]
    field_simp [ne_of_gt hIDb_pos, ne_of_gt hID_pos]
    rw [hDb]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hIDb_pos hID_pos)]
  have hnum : |I_N * dD - dN * I_D| ≤ 2 * p_exc * I_D := by
    calc
      |I_N * dD - dN * I_D| ≤ |I_N * dD| + |dN * I_D| := abs_sub _ _
      _ = |I_N| * |dD| + |dN| * |I_D| := by rw [abs_mul, abs_mul]
      _ = |I_N| * dD + |dN| * I_D := by
        rw [abs_of_nonneg hdD_nn, abs_of_pos hID_pos]
      _ ≤ I_D * dD + dD * I_D := by gcongr
      _ = 2 * dD * I_D := by ring
      _ ≤ 2 * p_exc * I_D := by gcongr
  have hdiv_step : |I_N * dD - dN * I_D| / (I_Db * I_D) ≤ 2 * p_exc / I_Db := by
    rw [div_le_div_iff₀ (mul_pos hIDb_pos hID_pos) hIDb_pos]
    calc
      |I_N * dD - dN * I_D| * I_Db ≤ (2 * p_exc * I_D) * I_Db :=
        mul_le_mul_of_nonneg_right hnum (le_of_lt hIDb_pos)
      _ = 2 * p_exc * (I_Db * I_D) := by ring
  have hden_step : 2 * p_exc / I_Db ≤ 4 * p_exc / d_N := by
    have hp_nn : 0 ≤ p_exc := ENNReal.toReal_nonneg
    rw [div_le_div_iff₀ hIDb_pos hdN]
    nlinarith
  exact hdiv_step.trans hden_step

/-- Composing `jt_spectral_box_markov_exclusion` and `jt_spectral_box_own_reweighting_stability`
with the `O(κ^{-4})` continuum first-Euler OWN return (as supplied by
`JtEowEulerQuotient.jt_eow_uniform_large_kappa_family_return`): restricting to the spectral
box `E_box = {r ∈ [1/2, 3/2]^ι}` preserves the denominator floor `d_N / 2 ≤ Z_*` and the
exact first-Euler coefficient `coeff`, with uniform `O(κ^{-4})` remainder for all `κ ≥ 1`
satisfying the box threshold `512 · M_8 ≤ d_N · κ^8`. -/
theorem jt_continuum_first_euler_box_preserved
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ι → ℝ) (N D : Ω → ℝ)
    (κ M_8 d_N f_0 coeff C_quot : ℝ)
    (hκ1 : 1 ≤ κ) (hM8 : 0 ≤ M_8) (hdN : 0 < d_N)
    (hr_meas : ∀ i, Measurable (fun ω => r ω i))
    (hr8_int : Integrable (fun ω => ∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) μ)
    (h8 : ∫ ω, (∑ i : ι, (r ω i - 1) ^ (8 : ℕ)) ∂μ ≤ M_8 * κ ^ (-8 : ℤ))
    (hN_int : Integrable N μ) (hD_int : Integrable D μ)
    (hD_nn : ∀ ω, 0 ≤ D ω) (hD_le : ∀ ω, D ω ≤ 1)
    (hN_le_D : ∀ ω, |N ω| ≤ D ω)
    (hD_floor : d_N ≤ ∫ ω, D ω ∂μ)
    (hfirst_euler : |(∫ ω, N ω ∂μ) / (∫ ω, D ω ∂μ) - f_0 - κ ^ (-2 : ℤ) * coeff| ≤
      C_quot * κ ^ (-4 : ℤ))
    (hthr : 512 * M_8 ≤ d_N * κ ^ (8 : ℕ)) :
    d_N / 2 ≤ ∫ ω in spectralBoxEvent r, D ω ∂μ ∧
    |(∫ ω in spectralBoxEvent r, N ω ∂μ) / (∫ ω in spectralBoxEvent r, D ω ∂μ) -
        f_0 - κ ^ (-2 : ℤ) * coeff| ≤
      (C_quot + 1024 * M_8 / d_N) * κ ^ (-4 : ℤ) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  obtain ⟨hmeas, hmarkov, _⟩ :=
    jt_spectral_box_markov_exclusion μ r κ M_8 hκ_pos hr_meas hr8_int h8
  have hκ8_pos : 0 < κ ^ (8 : ℕ) := pow_pos hκ_pos 8
  have hp_small : (μ (spectralBoxEvent r)ᶜ).toReal ≤ d_N / 2 := by
    refine hmarkov.trans ?_
    have hz : κ ^ (-8 : ℤ) = (κ ^ (8 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz, ← div_eq_mul_inv]
    exact (div_le_iff₀ hκ8_pos).mpr (by linarith)
  obtain ⟨hfloor_box, hshift⟩ :=
    jt_spectral_box_own_reweighting_stability μ (spectralBoxEvent r) hmeas N D d_N hdN
      hN_int hD_int hD_nn hD_le hN_le_D hD_floor hp_small
  refine ⟨hfloor_box, ?_⟩
  have hκ_pow : κ ^ (-8 : ℤ) ≤ κ ^ (-4 : ℤ) := by
    have h4 : κ ^ (4 : ℕ) ≤ κ ^ (8 : ℕ) := pow_le_pow_right₀ hκ1 (by decide : 4 ≤ 8)
    have hz8 : κ ^ (-8 : ℤ) = (κ ^ (8 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
    have hz4 : κ ^ (-4 : ℤ) = (κ ^ (4 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hz8, hz4]
    exact inv_anti₀ (pow_pos hκ_pos 4) h4
  have hshift_k4 :
      4 * (μ (spectralBoxEvent r)ᶜ).toReal / d_N ≤ (1024 * M_8 / d_N) * κ ^ (-4 : ℤ) := by
    calc
      4 * (μ (spectralBoxEvent r)ᶜ).toReal / d_N
          ≤ 4 * (256 * M_8 * κ ^ (-8 : ℤ)) / d_N := by gcongr
      _ = (1024 * M_8 / d_N) * κ ^ (-8 : ℤ) := by ring
      _ ≤ (1024 * M_8 / d_N) * κ ^ (-4 : ℤ) :=
        mul_le_mul_of_nonneg_left hκ_pow (div_nonneg (by linarith) (le_of_lt hdN))
  set Q_box := (∫ ω in spectralBoxEvent r, N ω ∂μ) / (∫ ω in spectralBoxEvent r, D ω ∂μ)
  set Q_full := (∫ ω, N ω ∂μ) / (∫ ω, D ω ∂μ)
  have htri : |Q_box - f_0 - κ ^ (-2 : ℤ) * coeff| ≤
      |Q_box - Q_full| + |Q_full - f_0 - κ ^ (-2 : ℤ) * coeff| := by
    have heq : Q_box - f_0 - κ ^ (-2 : ℤ) * coeff =
        (Q_box - Q_full) + (Q_full - f_0 - κ ^ (-2 : ℤ) * coeff) := by ring
    rw [heq]
    exact abs_add_le _ _
  calc
    |Q_box - f_0 - κ ^ (-2 : ℤ) * coeff|
        ≤ |Q_box - Q_full| + |Q_full - f_0 - κ ^ (-2 : ℤ) * coeff| := htri
    _ ≤ (1024 * M_8 / d_N) * κ ^ (-4 : ℤ) + C_quot * κ ^ (-4 : ℤ) :=
      add_le_add (hshift.trans hshift_k4) hfirst_euler
    _ = (C_quot + 1024 * M_8 / d_N) * κ ^ (-4 : ℤ) := by ring

/-! ## Section 2: Physical Emission Clock — General `C¹` Lower Bound, Sourced JT Energy ODE & Noncommuting Packet Clock -/

/-- General `C¹` switching-work lower bound on `[-δ, 0]` (`δ > 0`):
for EVERY `C¹` ramp `θ` with `θ (-δ) = 0`, `θ 0 = π / 2` and continuous derivative `θ'`:
1. `∫_{-δ}^0 (θ'(u))² du ≥ π² / (4 δ)` (exact Cauchy–Schwarz lower bound);
2. Two-port work `2 · (N/(4π)) · ∫_{-δ}^0 (θ')² ≥ N π / (8 δ)`;
3. Sharp comparison with `JTFiniteJunctionCost.controllerWork N δ = 5 N π / (28 δ)`:
   exact ratio `10/7 > 1`. -/
theorem jt_junction_general_h1_work_lower_bound
    (θ θ' : ℝ → ℝ) (N δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ)
    (hθ_left : θ (-δ) = 0) (hθ_right : θ 0 = Real.pi / 2)
    (hderiv : ∀ u ∈ Set.uIcc (-δ) 0, HasDerivAt θ (θ' u) u)
    (hcont : ContinuousOn θ' (Set.uIcc (-δ) 0)) :
    Real.pi ^ 2 / (4 * δ) ≤ ∫ u in (-δ)..0, (θ' u) ^ 2 ∧
    N * Real.pi / (8 * δ) ≤ 2 * (N / (4 * Real.pi)) * ∫ u in (-δ)..0, (θ' u) ^ 2 ∧
    JTFiniteJunctionCost.controllerWork N δ = (10 / 7 : ℝ) * (N * Real.pi / (8 * δ)) ∧
    N * Real.pi / (8 * δ) < JTFiniteJunctionCost.controllerWork N δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hftc : (∫ u in (-δ)..0, θ' u) = Real.pi / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      hθ_right, hθ_left, sub_zero]
  set c : ℝ := Real.pi / (2 * δ)
  have hsq_nn : 0 ≤ ∫ u in (-δ)..0, (θ' u - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
  have hθ'2_int : IntervalIntegrable (fun u => (θ' u) ^ 2) volume (-δ) 0 :=
    (hcont.pow 2).intervalIntegrable
  have hθ'_int : IntervalIntegrable θ' volume (-δ) 0 := hcont.intervalIntegrable
  have hexp :
      (∫ u in (-δ)..0, (θ' u - c) ^ 2) =
        (∫ u in (-δ)..0, (θ' u) ^ 2) - 2 * c * (∫ u in (-δ)..0, θ' u) + c ^ 2 * δ := by
    have hfun : (fun u => (θ' u - c) ^ 2) =
        (fun u => ((θ' u) ^ 2 - (2 * c) * θ' u) + c ^ 2) := by
      ext u; ring
    rw [hfun,
      intervalIntegral.integral_add (hθ'2_int.sub (hθ'_int.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hθ'2_int (hθ'_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_neg_eq_add, zero_add, smul_eq_mul]
    ring
  have hcs : Real.pi ^ 2 / (4 * δ) ≤ ∫ u in (-δ)..0, (θ' u) ^ 2 := by
    rw [hexp, hftc] at hsq_nn
    have hc_alg : 2 * c * (Real.pi / 2) - c ^ 2 * δ = Real.pi ^ 2 / (4 * δ) := by
      dsimp only [c]
      field_simp [ne_of_gt hδ]
      ring
    linarith
  have hwork : N * Real.pi / (8 * δ) ≤
      2 * (N / (4 * Real.pi)) * ∫ u in (-δ)..0, (θ' u) ^ 2 := by
    have hcoeff_pos : 0 ≤ 2 * (N / (4 * Real.pi)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_pos
    have hrhs : 2 * (N / (4 * Real.pi)) * (Real.pi ^ 2 / (4 * δ)) = N * Real.pi / (8 * δ) := by
      field_simp [ne_of_gt hpi, ne_of_gt hδ]
      ring
    linarith
  have hq : JTFiniteJunctionCost.controllerWork N δ = (10 / 7 : ℝ) * (N * Real.pi / (8 * δ)) := by
    rw [JTFiniteJunctionCost.controllerWork_eq N (ne_of_gt hδ)]
    field_simp [ne_of_gt hδ]
    ring
  have hstrict : N * Real.pi / (8 * δ) < JTFiniteJunctionCost.controllerWork N δ := by
    rw [hq]
    have hpos : 0 < N * Real.pi / (8 * δ) := by positivity
    linarith
  exact ⟨hcs, hwork, hq, hstrict⟩

/-- Sourced JT Ward/anomaly energy ODE ledger and integrating-factor positivity:
for ANY `C¹` ramp `θ` with continuous `θ'` on `[-δ, 0]` (`δ > 0`), `k : ℝ`, `N > 0`, and any
`C¹` energy history `E` solving `E'(u) = -k sin²(θ(u)) E(u) + (N/(4π)) (θ'(u))²` on `[-δ, 0]`
with `E (-δ) = E_0 > 0`:
1. Exact energy-work conservation ledger:
   `E(0) - E(-δ) + ∫_{-δ}^0 k sin²(θ(u)) E(u) du = ∫_{-δ}^0 (N/(4π)) (θ'(u))² du`;
2. Integrating-factor positivity: for every `u ∈ [-δ, 0]`,
   `E_0 · exp(-∫_{-δ}^u k sin²(θ(s)) ds) ≤ E(u)` and hence `0 < E(u)` (in particular `0 < E(0)`). -/
theorem jt_sourced_energy_ode_ledger_and_positivity
    (θ θ' E : ℝ → ℝ) (k N δ E_0 : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hE0 : 0 < E_0)
    (hθ_cont : ContinuousOn θ (Set.Icc (-δ) 0))
    (hθ'_cont : ContinuousOn θ' (Set.Icc (-δ) 0))
    (hE_init : E (-δ) = E_0)
    (hODE : ∀ u ∈ Set.Icc (-δ) 0,
      HasDerivAt E (-k * (Real.sin (θ u)) ^ 2 * E u + (N / (4 * Real.pi)) * (θ' u) ^ 2) u) :
    (E 0 - E (-δ) + ∫ u in (-δ)..0, k * (Real.sin (θ u)) ^ 2 * E u) =
      ∫ u in (-δ)..0, (N / (4 * Real.pi)) * (θ' u) ^ 2 ∧
    (∀ u ∈ Set.Icc (-δ) 0,
      E_0 * Real.exp (-∫ s in (-δ)..u, k * (Real.sin (θ s)) ^ 2) ≤ E u ∧ 0 < E u) := by
  have huIcc : Set.uIcc (-δ) 0 = Set.Icc (-δ) 0 := Set.uIcc_of_le (by linarith)
  have hE_cont : ContinuousOn E (Set.Icc (-δ) 0) :=
    fun u hu => (hODE u hu).continuousAt.continuousWithinAt
  have hsin2_cont : ContinuousOn (fun u => k * (Real.sin (θ u)) ^ 2) (Set.Icc (-δ) 0) :=
    continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn hθ_cont).pow 2)
  have hQ_cont : ContinuousOn (fun u => (N / (4 * Real.pi)) * (θ' u) ^ 2) (Set.Icc (-δ) 0) :=
    continuousOn_const.mul (hθ'_cont.pow 2)
  have hE'_cont : ContinuousOn
      (fun u => -k * (Real.sin (θ u)) ^ 2 * E u + (N / (4 * Real.pi)) * (θ' u) ^ 2)
      (Set.Icc (-δ) 0) := by
    have h1 : ContinuousOn (fun u => -(k * (Real.sin (θ u)) ^ 2) * E u) (Set.Icc (-δ) 0) :=
      hsin2_cont.neg.mul hE_cont
    have heq : (fun u => -k * (Real.sin (θ u)) ^ 2 * E u + (N / (4 * Real.pi)) * (θ' u) ^ 2) =
        (fun u => -(k * (Real.sin (θ u)) ^ 2) * E u + (N / (4 * Real.pi)) * (θ' u) ^ 2) := by
      ext u; ring
    rw [heq]
    exact h1.add hQ_cont
  have hledger :
      (E 0 - E (-δ) + ∫ u in (-δ)..0, k * (Real.sin (θ u)) ^ 2 * E u) =
        ∫ u in (-δ)..0, (N / (4 * Real.pi)) * (θ' u) ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hODE u (huIcc ▸ hu)) (huIcc ▸ hE'_cont).intervalIntegrable
    have h1_int : IntervalIntegrable (fun u => k * (Real.sin (θ u)) ^ 2 * E u) volume (-δ) 0 :=
      (huIcc ▸ (hsin2_cont.mul hE_cont)).intervalIntegrable
    have h1_neg : IntervalIntegrable (fun u => -(k * (Real.sin (θ u)) ^ 2 * E u)) volume (-δ) 0 :=
      h1_int.neg
    have h2_int : IntervalIntegrable (fun u => (N / (4 * Real.pi)) * (θ' u) ^ 2) volume (-δ) 0 :=
      (huIcc ▸ hQ_cont).intervalIntegrable
    have hrewrite :
        (∫ u in (-δ)..0, (-k * (Real.sin (θ u)) ^ 2 * E u + (N / (4 * Real.pi)) * (θ' u) ^ 2)) =
          -(∫ u in (-δ)..0, k * (Real.sin (θ u)) ^ 2 * E u) +
            ∫ u in (-δ)..0, (N / (4 * Real.pi)) * (θ' u) ^ 2 := by
      have hfun : (fun u => -k * (Real.sin (θ u)) ^ 2 * E u + (N / (4 * Real.pi)) * (θ' u) ^ 2) =
          (fun u => -(k * (Real.sin (θ u)) ^ 2 * E u) + (N / (4 * Real.pi)) * (θ' u) ^ 2) := by
        ext u; ring
      rw [hfun, intervalIntegral.integral_add h1_neg h2_int, intervalIntegral.integral_neg]
    linarith
  refine ⟨hledger, fun u hu => ?_⟩
  -- Extend k * sin²(θ) continuously to all of ℝ via clamping to [-δ, 0]
  let clamp (s : ℝ) : ℝ := max (-δ) (min 0 s)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (-δ) 0 := by
    intro s
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc (-δ) 0, clamp s = s := by
    intro s hs
    dsimp only [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let f (s : ℝ) : ℝ := k * (Real.sin (θ (clamp s))) ^ 2
  have hf_cont : Continuous f := by
    have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    exact hsin2_cont.comp_continuous hc hclamp_mem
  let A (t : ℝ) : ℝ := ∫ s in (-δ)..t, f s
  let G (t : ℝ) : ℝ := Real.exp (A t) * E t
  have hA_eq : ∀ t ∈ Set.Icc (-δ) 0, A t = ∫ s in (-δ)..t, k * (Real.sin (θ s)) ^ 2 := by
    intro t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    dsimp only [f]
    rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  have hA_deriv : ∀ t : ℝ, HasDerivAt A (f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable (-δ) t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt
  have hG_deriv : ∀ t ∈ Set.Icc (-δ) u,
      HasDerivAt G (Real.exp (A t) * ((N / (4 * Real.pi)) * (θ' t) ^ 2)) t := by
    intro t ht
    have hsub : t ∈ Set.Icc (-δ) 0 := ⟨ht.1, ht.2.trans hu.2⟩
    have hft : f t = k * (Real.sin (θ t)) ^ 2 := by dsimp only [f]; rw [hclamp_eq t hsub]
    have h1 : HasDerivAt (fun s => Real.exp (A s)) (Real.exp (A t) * (k * (Real.sin (θ t)) ^ 2)) t := by
      have := (Real.hasDerivAt_exp (A t)).comp t (hA_deriv t)
      simpa only [hft] using this
    convert h1.mul (hODE t hsub) using 1
    ring
  have hG_mono : MonotoneOn G (Set.Icc (-δ) u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-δ) u)
    · intro t ht; exact (hG_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hG_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have hQ_nn : 0 ≤ (N / (4 * Real.pi)) * (θ' t) ^ 2 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
      exact mul_nonneg (Real.exp_nonneg _) hQ_nn
  have hGu : G (-δ) ≤ G u := hG_mono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  have hGinit : G (-δ) = E_0 := by
    dsimp only [G, A]
    rw [intervalIntegral.integral_same, Real.exp_zero, one_mul, hE_init]
  have hbound : E_0 * Real.exp (-∫ s in (-δ)..u, k * (Real.sin (θ s)) ^ 2) ≤ E u := by
    rw [← hA_eq u hu]
    have h1 : E_0 ≤ Real.exp (A u) * E u := hGinit ▸ hGu
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-A u))
    calc
      E_0 * Real.exp (-A u) ≤ (Real.exp (A u) * E u) * Real.exp (-A u) := hmul
      _ = (Real.exp (A u) * Real.exp (-A u)) * E u := by ring
      _ = E u := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact ⟨hbound, lt_of_lt_of_le (mul_pos hE0 (Real.exp_pos _)) hbound⟩

/-- Partial trace over the left (body) tensor factor, retaining the right (bath/reference) system. -/
def partialTraceLeft {Body Sys : Type*} [Fintype Body]
    (A : CMatrix (Body × Sys) (Body × Sys)) : CMatrix Sys Sys :=
  fun i j => ∑ b : Body, A (b, i) (b, j)

/-- General finite-dimensional body-trace cancellation: ANY free unitary evolution `U_free`
acting solely on the body factor cancels identically after tracing out the body, preserving
the complete bath-plus-reference density matrix. -/
theorem body_trace_cancels_free_unitary
    {Body Sys : Type*} [Fintype Body] [DecidableEq Body] [Fintype Sys] [DecidableEq Sys]
    (U : Matrix.unitaryGroup Body ℂ) (ρ : CMatrix (Body × Sys) (Body × Sys)) :
    partialTraceLeft ((U.val ⊗ₖ (1 : CMatrix Sys Sys)) * ρ *
        (U.val ⊗ₖ (1 : CMatrix Sys Sys))ᴴ) = partialTraceLeft ρ := by
  ext i j
  simp only [partialTraceLeft, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Fintype.sum_prod_type, apply_ite star, star_zero]
  simp only [Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq]
  have hU : ∀ a c : Body, ∑ b : Body, star (U.val b c) * U.val b a = if c = a then 1 else 0 := by
    intro a c
    have he := congrFun (congrFun U.property.1 c) a
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using he
  calc
    ∑ b : Body, ∑ c : Body, (∑ a : Body, U.val b a * ρ (a, i) (c, j)) * star (U.val b c)
        = ∑ b : Body, ∑ c : Body, ∑ a : Body, (star (U.val b c) * U.val b a) * ρ (a, i) (c, j) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ c : Body, ∑ a : Body, (∑ b : Body, star (U.val b c) * U.val b a) * ρ (a, i) (c, j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
    _ = ∑ c : Body, ∑ a : Body, (if c = a then 1 else 0) * ρ (a, i) (c, j) := by
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by rw [hU a c]
    _ = ∑ c : Body, ρ (c, i) (c, j) := by
      refine Finset.sum_congr rfl fun c _ => by simp

/-! ### Explicit 16-dim Noncommuting Packet-Body Clock Witness -/

/-- Packet isometry `F : ℂ^8 → ℂ^16` mapping each logical basis state `j` to
`(|2j⟩ + |2j+1⟩) / √2`. -/
def packetIso16 : CMatrix (Fin 16) (Fin 8) :=
  fun a j => if a.val = 2 * j.val ∨ a.val = 2 * j.val + 1
    then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0

/-- Ambient diagonal positive Hamiltonian `H = diag(1, …, 16)` on `ℂ^16`. -/
def ambientHam16 : CMatrix (Fin 16) (Fin 16) :=
  Matrix.diagonal fun a : Fin 16 => ((a.val + 1 : ℝ) : ℂ)

/-- Exact free body unitary at `u = π`: `U_free = exp(-i π H) = diag((-1)^{a+1})`. -/
def freeBodyUnitary16 : CMatrix (Fin 16) (Fin 16) :=
  Matrix.diagonal fun a : Fin 16 => ((-1 : ℂ) ^ (a.val + 1))

/-- Packet-subspace projector `P = F Fᴴ` on `ℂ^16`. -/
def packetProj16 : CMatrix (Fin 16) (Fin 16) := packetIso16 * packetIso16ᴴ

/-- Logical-label SWAP on `Fin 8 × Fin 2`: swaps the first body qubit (`body / 4`) with the
bath qubit (`bath`), leaving the remaining two body qubits (`body % 4`) intact. -/
def labelSwap8 : CMatrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) :=
  fun p q => if p.1.val = q.2.val * 4 + q.1.val % 4 ∧ p.2.val = q.1.val / 4 then 1 else 0

/-- Physical packet SWAP on `Fin 16 × Fin 2`, acting as `labelSwap8` on the packet subspace
and as the identity on its orthogonal complement. -/
def physicalPacketSwap16 : CMatrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) :=
  (packetIso16 ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))) * labelSwap8 *
    (packetIso16ᴴ ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))) +
  ((1 : CMatrix (Fin 16) (Fin 16)) - packetProj16) ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))

/-- Canonical `8 × 2` middle-bin isometry `Q_0` (`Q_0ᴴ Q_0 = I_2`) whose 1-qubit radiation
reduced state is `diag(7/8, 1/8)` with purity `25/32`. -/
def canonicalIsometryQ0 : CMatrix (Fin 8) (Fin 2) :=
  fun a r =>
    if (a = 0 ∧ r = 0) ∨ (a = 1 ∧ r = 1) then ((Real.sqrt 14 / 4 : ℝ) : ℂ)
    else if (a = 6 ∧ r = 0) ∨ (a = 7 ∧ r = 1) then ((Real.sqrt 2 / 4 : ℝ) : ℂ)
    else 0

/-- Initial Bell-referenced pure vector on `(Fin 16 × Fin 2) × Fin 2` (body × bath × ref)
with bath initialized in `|0⟩`. -/
def canonicalInitialState16 : (Fin 16 × Fin 2) × Fin 2 → ℂ :=
  fun p => if p.1.2 = 0 then (packetIso16 * canonicalIsometryQ0) p.1.1 p.2 / (Real.sqrt 2 : ℂ) else 0

private theorem sqrt2_half_sq :
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [← Complex.ofReal_mul, h]
  norm_num

private theorem sqrt14_quarter_sq :
    ((Real.sqrt 14 / 4 : ℝ) : ℂ) * ((Real.sqrt 14 / 4 : ℝ) : ℂ) = (7 / 8 : ℂ) := by
  have h : (Real.sqrt 14 / 4 : ℝ) * (Real.sqrt 14 / 4 : ℝ) = 7 / 8 := by
    have hs : Real.sqrt 14 * Real.sqrt 14 = 14 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [← Complex.ofReal_mul, h]
  norm_num

private theorem sqrt2_quarter_sq :
    ((Real.sqrt 2 / 4 : ℝ) : ℂ) * ((Real.sqrt 2 / 4 : ℝ) : ℂ) = (1 / 8 : ℂ) := by
  have h : (Real.sqrt 2 / 4 : ℝ) * (Real.sqrt 2 / 4 : ℝ) = 1 / 8 := by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [← Complex.ofReal_mul, h]
  norm_num

private theorem packetIso16_isometry :
    packetIso16ᴴ * packetIso16 = (1 : CMatrix (Fin 8) (Fin 8)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, packetIso16]
  have hconj : star ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by simp
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let a0 : Fin 16 := ⟨2 * i.val, by omega⟩
    let a1 : Fin 16 := ⟨2 * i.val + 1, by omega⟩
    have hne : a0 ≠ a1 := by
      intro h; have hv := congrArg Fin.val h; dsimp only [a0, a1] at hv; omega
    have hfilt : ∀ a : Fin 16,
        (if a.val = 2 * i.val ∨ a.val = 2 * i.val + 1 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0) =
          (if a = a0 ∨ a = a1 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) else 0) := by
      intro a; congr 1; apply propext; simp [a0, a1, Fin.ext_iff]
    simp_rw [hfilt, apply_ite star, star_zero, hconj]
    rw [Finset.sum_eq_add a0 a1 hne
      (fun a _ h01 => by simp [h01.1, h01.2])
      (fun h => absurd (Finset.mem_univ a0) h)
      (fun h => absurd (Finset.mem_univ a1) h)]
    simp only [true_or, or_true, ↓reduceIte, sqrt2_half_sq]
    norm_num
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hdisj : ¬ ((a.val = 2 * i.val ∨ a.val = 2 * i.val + 1) ∧
        (a.val = 2 * j.val ∨ a.val = 2 * j.val + 1)) := by
      intro ⟨hi, hj⟩; apply hij; apply Fin.ext; omega
    by_cases hi : a.val = 2 * i.val ∨ a.val = 2 * i.val + 1
    · have hj : ¬ (a.val = 2 * j.val ∨ a.val = 2 * j.val + 1) := fun h => hdisj ⟨hi, h⟩
      simp [hi, hj]
    · simp [hi]

private theorem labelSwap8_hermitian_and_involutive :
    labelSwap8ᴴ = labelSwap8 ∧ labelSwap8 * labelSwap8 = 1 := by
  have hinv : ∀ p q : Fin 8 × Fin 2,
      (p.1.val = q.2.val * 4 + q.1.val % 4 ∧ p.2.val = q.1.val / 4) ↔
      (q.1.val = p.2.val * 4 + p.1.val % 4 ∧ q.2.val = p.1.val / 4) := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    have hp1 := p1.isLt; have hp2 := p2.isLt; have hq1 := q1.isLt; have hq2 := q2.isLt
    omega
  constructor
  · ext p q
    simp only [Matrix.conjTranspose_apply, labelSwap8, apply_ite star, star_one, star_zero]
    by_cases h : p.1.val = q.2.val * 4 + q.1.val % 4 ∧ p.2.val = q.1.val / 4
    · rw [if_pos ((hinv p q).mp h), if_pos h]
    · rw [if_neg (fun h' => h ((hinv p q).mpr h')), if_neg h]
  · ext p q
    simp only [Matrix.mul_apply, labelSwap8, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    let r : Fin 8 × Fin 2 := (⟨p.2.val * 4 + p.1.val % 4, by omega⟩, ⟨p.1.val / 4, by omega⟩)
    rw [Finset.sum_eq_single r]
    · have hp_r : p.1.val = r.2.val * 4 + r.1.val % 4 ∧ p.2.val = r.1.val / 4 := by
        dsimp only [r]; have := p.1.isLt; have := p.2.isLt; omega
      simp only [hp_r, and_self, ↓reduceIte]
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl, if_pos ((hinv p r).mp hp_r)]
      · rw [if_neg hpq, if_neg]
        intro hqr
        apply hpq
        ext
        · have := p.1.isLt; have := q.1.isLt; dsimp only [r] at hqr; omega
        · have := p.2.isLt; have := q.2.isLt; dsimp only [r] at hqr; omega
    · intro x _ hxr
      have hnot : ¬ (p.1.val = x.2.val * 4 + x.1.val % 4 ∧ p.2.val = x.1.val / 4) := by
        intro hx
        apply hxr
        ext
        · have := p.1.isLt; have := x.1.isLt; have := x.2.isLt; dsimp only [r]; omega
        · have := p.1.isLt; have := x.1.isLt; have := x.2.isLt; dsimp only [r]; omega
      simp [hnot]
    · intro hr; exact absurd (Finset.mem_univ r) hr

private theorem canonicalIsometryQ0_isometry :
    canonicalIsometryQ0ᴴ * canonicalIsometryQ0 = 1 := by
  have h14 : ((Real.sqrt 14 : ℂ) / 4) * ((Real.sqrt 14 : ℂ) / 4) = 7 / 8 := by
    simpa [Complex.ofReal_div] using sqrt14_quarter_sq
  have h2 : ((Real.sqrt 2 : ℂ) / 4) * ((Real.sqrt 2 : ℂ) / 4) = 1 / 8 := by
    simpa [Complex.ofReal_div] using sqrt2_quarter_sq
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_eight, canonicalIsometryQ0, map_ofNat]
  · rw [h14, h2]; norm_num
  · rw [h14, h2]; norm_num

private theorem canonicalIsometryQ0_inner_bath (a b : Fin 2) :
    ∑ k : Fin 4, ∑ r : Fin 2,
      canonicalIsometryQ0 ⟨a.val * 4 + k.val, by omega⟩ r *
      star (canonicalIsometryQ0 ⟨b.val * 4 + k.val, by omega⟩ r) =
    if a = b then (if a = 0 then (7 / 4 : ℂ) else (1 / 4 : ℂ)) else 0 := by
  have h14 : ((Real.sqrt 14 : ℂ) / 4) * ((Real.sqrt 14 : ℂ) / 4) = 7 / 8 := by
    simpa [Complex.ofReal_div] using sqrt14_quarter_sq
  have h2 : ((Real.sqrt 2 : ℂ) / 4) * ((Real.sqrt 2 : ℂ) / 4) = 1 / 8 := by
    simpa [Complex.ofReal_div] using sqrt2_quarter_sq
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, canonicalIsometryQ0, map_ofNat]
  · rw [h14]; norm_num
  · rw [h2]; norm_num

private theorem canonicalIsometryQ0_inner_ref (r s : Fin 2) :
    ∑ j : Fin 8, canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j s) =
      if r = s then 1 else 0 := by
  have h := congrFun (congrFun canonicalIsometryQ0_isometry s) r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  have hcomm : ∑ j : Fin 8, canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j s) =
      ∑ j : Fin 8, star (canonicalIsometryQ0 j s) * canonicalIsometryQ0 j r :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm, h]
  by_cases hrs : r = s <;> simp [hrs, eq_comm]

set_option maxHeartbeats 400000 in
/-- Noncommuting canonical packet-body clock witness on `ℂ^16 × ℂ^2 × ℂ^2`:
1. `Fᴴ F = I_8`, `P² = P`, `[H, P] ≠ 0`, and `P U_free F = 0` (at `u = π`, free evolution
   moves every packet to its orthogonal complement);
2. Physical packet-SWAP `S` is Hermitian and unitary (`Sᴴ = S`, `S² = I_32`);
3. Tracked interaction-picture release `(U_free ⊗ I_2 ⊗ I_2)(S ⊗ I_2) ψ_0` gives exact
   bath density `diag(7/8, 1/8)` (purity `25/32`) and reference `I_2 / 2`;
4. Untracked static release `(S ⊗ I_2)(U_free ⊗ I_2 ⊗ I_2) ψ_0` gives pure bath `diag(1, 0)`
   (purity `1`) and reference `I_2 / 2`. -/
theorem canonical_noncommuting_packet_clock_witness :
    packetIso16ᴴ * packetIso16 = 1 ∧
    packetProj16 * packetProj16 = packetProj16 ∧
    ambientHam16 * packetProj16 ≠ packetProj16 * ambientHam16 ∧
    packetProj16 * freeBodyUnitary16 * packetIso16 = 0 ∧
    physicalPacketSwap16ᴴ = physicalPacketSwap16 ∧
    physicalPacketSwap16 * physicalPacketSwap16 = 1 ∧
    (let tracked : (Fin 16 × Fin 2) × Fin 2 → ℂ :=
        (((freeBodyUnitary16 ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))) * physicalPacketSwap16) ⊗ₖ
          (1 : CMatrix (Fin 2) (Fin 2))) *ᵥ canonicalInitialState16
     let untracked : (Fin 16 × Fin 2) × Fin 2 → ℂ :=
        ((physicalPacketSwap16 * (freeBodyUnitary16 ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2)))) ⊗ₖ
          (1 : CMatrix (Fin 2) (Fin 2))) *ᵥ canonicalInitialState16
     let bathDensity (ψ : (Fin 16 × Fin 2) × Fin 2 → ℂ) : CMatrix (Fin 2) (Fin 2) :=
        fun a b => ∑ body : Fin 16, ∑ ref : Fin 2, ψ ((body, a), ref) * star (ψ ((body, b), ref))
     let refDensity (ψ : (Fin 16 × Fin 2) × Fin 2 → ℂ) : CMatrix (Fin 2) (Fin 2) :=
        fun r s => ∑ body : Fin 16, ∑ bath : Fin 2, ψ ((body, bath), r) * star (ψ ((body, bath), s))
     bathDensity tracked = Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] ∧
     refDensity tracked = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] ∧
     bathDensity untracked = Matrix.diagonal ![(1 : ℂ), (0 : ℂ)] ∧
     refDensity untracked = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]) := by
  have hF := packetIso16_isometry
  have hP2 : packetProj16 * packetProj16 = packetProj16 := by
    dsimp only [packetProj16]
    calc
      (packetIso16 * packetIso16ᴴ) * (packetIso16 * packetIso16ᴴ)
          = packetIso16 * (packetIso16ᴴ * packetIso16) * packetIso16ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = packetIso16 * packetIso16ᴴ := by rw [hF, Matrix.mul_one]
  have hPherm : packetProj16ᴴ = packetProj16 := by
    dsimp only [packetProj16]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcomm : ambientHam16 * packetProj16 ≠ packetProj16 * ambientHam16 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    have hP01 : packetProj16 0 1 = (1 / 2 : ℂ) := by
      dsimp only [packetProj16]
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (0 : Fin 8)]
      · simp only [packetIso16, Matrix.conjTranspose_apply, Fin.val_zero, Fin.val_one,
          Nat.mul_zero, zero_add, true_or, or_true, ↓reduceIte]
        rw [Complex.star_def, Complex.conj_ofReal]
        exact sqrt2_half_sq
      · intro j _ hj
        have hne : (0 : ℕ) ≠ 2 * j.val ∧ (0 : ℕ) ≠ 2 * j.val + 1 := by
          have := Fin.val_ne_of_ne hj; omega
        simp [packetIso16, hne.1]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp only [ambientHam16, Matrix.diagonal_mul, Matrix.mul_diagonal, hP01] at h01
    norm_num at h01
  have hFUF : packetIso16ᴴ * (freeBodyUnitary16 * packetIso16) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [freeBodyUnitary16, Matrix.diagonal_mul, Matrix.conjTranspose_apply, Matrix.zero_apply]
    have hconj : star ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by simp
    by_cases hij : i = j
    · subst hij
      let a0 : Fin 16 := ⟨2 * i.val, by omega⟩
      let a1 : Fin 16 := ⟨2 * i.val + 1, by omega⟩
      have hne : a0 ≠ a1 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [a0, a1] at hv; omega
      rw [Finset.sum_eq_add a0 a1 hne
        (fun a _ h01 => by
          have hn : ¬ (a.val = 2 * i.val ∨ a.val = 2 * i.val + 1) := by
            intro h; rcases h with h | h
            · exact h01.1 (Fin.ext h)
            · exact h01.2 (Fin.ext h)
          simp [packetIso16, hn])
        (fun h => absurd (Finset.mem_univ a0) h)
        (fun h => absurd (Finset.mem_univ a1) h)]
      have ha0 : a0.val = 2 * i.val := rfl
      have ha1 : a1.val = 2 * i.val + 1 := rfl
      simp only [packetIso16, ha0, ha1, true_or, or_true, ↓reduceIte, hconj]
      have hp0 : (-1 : ℂ) ^ (2 * i.val + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hp1 : (-1 : ℂ) ^ (2 * i.val + 1 + 1) = 1 := by
        rw [show 2 * i.val + 1 + 1 = 2 * (i.val + 1) by omega, pow_mul]; norm_num
      rw [hp0, hp1]; ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      have hdisj : ¬ ((a.val = 2 * i.val ∨ a.val = 2 * i.val + 1) ∧
          (a.val = 2 * j.val ∨ a.val = 2 * j.val + 1)) := by
        intro ⟨hi, hj⟩; apply hij; apply Fin.ext; omega
      by_cases hi : a.val = 2 * i.val ∨ a.val = 2 * i.val + 1
      · have hj : ¬ (a.val = 2 * j.val ∨ a.val = 2 * j.val + 1) := fun h => hdisj ⟨hi, h⟩
        simp [packetIso16, hi, hj]
      · simp [packetIso16, hi]
  have hPUF : packetProj16 * freeBodyUnitary16 * packetIso16 = 0 := by
    dsimp only [packetProj16]
    calc
      (packetIso16 * packetIso16ᴴ) * freeBodyUnitary16 * packetIso16
          = packetIso16 * (packetIso16ᴴ * (freeBodyUnitary16 * packetIso16)) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFUF, Matrix.mul_zero]
  obtain ⟨hLherm, hLsq⟩ := labelSwap8_hermitian_and_involutive
  let I2 : CMatrix (Fin 2) (Fin 2) := 1
  let F2 : CMatrix (Fin 16 × Fin 2) (Fin 8 × Fin 2) := packetIso16 ⊗ₖ I2
  have hF2h : F2ᴴ = packetIso16ᴴ ⊗ₖ I2 := by
    dsimp only [F2, I2]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hS_def : physicalPacketSwap16 = F2 * labelSwap8 * F2ᴴ + ((1 - packetProj16) ⊗ₖ I2) := by
    rw [hF2h]; rfl
  have hSherm : physicalPacketSwap16ᴴ = physicalPacketSwap16 := by
    rw [hS_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hLherm, Matrix.mul_assoc]
    congr 1
    dsimp only [I2]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, hPherm]
  have hFB_iso : F2ᴴ * F2 = 1 := by
    rw [hF2h]; dsimp only [F2, I2]
    rw [← Matrix.mul_kronecker_mul, hF, Matrix.mul_one, Matrix.one_kronecker_one]
  have hP_comp_mul : ((1 : CMatrix (Fin 16) (Fin 16)) - packetProj16) * packetIso16 = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, packetProj16, Matrix.mul_assoc, hF, Matrix.mul_one, sub_self]
  have hF_comp_mul : packetIso16ᴴ * ((1 : CMatrix (Fin 16) (Fin 16)) - packetProj16) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, packetProj16, ← Matrix.mul_assoc, hF, Matrix.one_mul, sub_self]
  have hP_comp_sq : ((1 : CMatrix (Fin 16) (Fin 16)) - packetProj16) *
      ((1 : CMatrix (Fin 16) (Fin 16)) - packetProj16) =
      (1 : CMatrix (Fin 16) (Fin 16)) - packetProj16 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP2]
    abel
  have hSsq : physicalPacketSwap16 * physicalPacketSwap16 = 1 := by
    set A : CMatrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) := F2 * labelSwap8 * F2ᴴ
    set B : CMatrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) := (1 - packetProj16) ⊗ₖ I2
    have hAB : A * B = 0 := by
      dsimp only [A, B]; rw [hF2h]; dsimp only [I2]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hF_comp_mul,
        Matrix.zero_kronecker, Matrix.mul_zero, Matrix.mul_zero]
    have hBA : B * A = 0 := by
      dsimp only [A, B, F2, I2]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hP_comp_mul,
        Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_mul]
    have hAA : A * A = packetProj16 ⊗ₖ I2 := by
      dsimp only [A]
      calc
        (F2 * labelSwap8 * F2ᴴ) * (F2 * labelSwap8 * F2ᴴ)
            = F2 * labelSwap8 * (F2ᴴ * F2) * labelSwap8 * F2ᴴ := by simp only [Matrix.mul_assoc]
        _ = F2 * (labelSwap8 * labelSwap8) * F2ᴴ := by
          rw [hFB_iso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = F2 * F2ᴴ := by rw [hLsq, Matrix.mul_one]
        _ = packetProj16 ⊗ₖ I2 := by
          rw [hF2h]; dsimp only [F2, I2]
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]; rfl
    have hBB : B * B = B := by
      dsimp only [B, I2]
      rw [← Matrix.mul_kronecker_mul, hP_comp_sq, Matrix.mul_one]
    rw [hS_def]
    change (A + B) * (A + B) = 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAA, hAB, hBA, hBB, add_zero, zero_add]
    dsimp only [B, I2]
    rw [← Matrix.add_kronecker, add_sub_cancel, Matrix.one_kronecker_one]
  refine ⟨hF, hP2, hcomm, hPUF, hSherm, hSsq, ?_⟩
  have hS_on_F : physicalPacketSwap16 * F2 = F2 * labelSwap8 := by
    rw [hS_def, Matrix.add_mul, Matrix.mul_assoc, hFB_iso, Matrix.mul_one]
    have hzero : ((1 - packetProj16) ⊗ₖ I2) * F2 = 0 := by
      dsimp only [F2, I2]
      rw [← Matrix.mul_kronecker_mul, hP_comp_mul, Matrix.zero_kronecker]
    rw [hzero, add_zero]
  have hS_on_UF : physicalPacketSwap16 * ((freeBodyUnitary16 ⊗ₖ I2) * F2) =
      (freeBodyUnitary16 ⊗ₖ I2) * F2 := by
    have hUF2 : (freeBodyUnitary16 ⊗ₖ I2) * F2 = (freeBodyUnitary16 * packetIso16) ⊗ₖ I2 := by
      dsimp only [F2, I2]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hUF2, hS_def, Matrix.add_mul, Matrix.mul_assoc, hF2h]
    have h1 : (packetIso16ᴴ ⊗ₖ I2) * ((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) = 0 := by
      dsimp only [I2]; rw [← Matrix.mul_kronecker_mul, hFUF, Matrix.zero_kronecker]
    have h2 : ((1 - packetProj16) ⊗ₖ I2) * ((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) =
        (freeBodyUnitary16 * packetIso16) ⊗ₖ I2 := by
      dsimp only [I2]
      rw [← Matrix.mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
        hPUF, sub_zero, Matrix.mul_one]
    rw [Matrix.mul_assoc, h1, Matrix.mul_zero, Matrix.mul_zero, zero_add, h2]
  let ψ_log : (Fin 8 × Fin 2) × Fin 2 → ℂ :=
    fun p => if p.1.2 = 0 then canonicalIsometryQ0 p.1.1 p.2 / (Real.sqrt 2 : ℂ) else 0
  have hinit_eq : canonicalInitialState16 = (F2 ⊗ₖ I2) *ᵥ ψ_log := by
    ext ⟨⟨a, bath⟩, ref⟩
    simp only [canonicalInitialState16, ψ_log, F2, I2, Matrix.mulVec, dotProduct,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hinner : ∀ j : Fin 8,
        (∑ b : Fin 2, ∑ r : Fin 2,
          (packetIso16 a j * (if bath = b then (1 : ℂ) else 0)) * (if ref = r then 1 else 0) *
            (if b = 0 then canonicalIsometryQ0 j r / (Real.sqrt 2 : ℂ) else 0)) =
        if bath = 0 then packetIso16 a j * (canonicalIsometryQ0 j ref / (Real.sqrt 2 : ℂ)) else 0 := by
      intro j
      rw [Finset.sum_eq_single bath]
      · rw [Finset.sum_eq_single ref]
        · by_cases hb : bath = 0 <;> simp [hb]
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ ref) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ bath) h
    simp_rw [hinner]
    by_cases hb : bath = 0
    · subst hb
      simp only [↓reduceIte, Matrix.mul_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    · simp [hb]
  let U16_2 : CMatrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) := freeBodyUnitary16 ⊗ₖ I2
  have htracked_eq :
      ((U16_2 * physicalPacketSwap16) ⊗ₖ I2) *ᵥ canonicalInitialState16 =
      (((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) *ᵥ ((labelSwap8 ⊗ₖ I2) *ᵥ ψ_log) := by
    rw [hinit_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hm : ((U16_2 * physicalPacketSwap16) ⊗ₖ I2) * (F2 ⊗ₖ I2) =
        (((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) * (labelSwap8 ⊗ₖ I2) := by
      dsimp only [I2]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_assoc, hS_on_F, ← Matrix.mul_assoc]
      congr 1
      dsimp only [U16_2, F2, I2]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hm]
  have huntracked_eq :
      ((physicalPacketSwap16 * U16_2) ⊗ₖ I2) *ᵥ canonicalInitialState16 =
      (((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) *ᵥ ψ_log := by
    rw [hinit_eq, Matrix.mulVec_mulVec]
    have hm : ((physicalPacketSwap16 * U16_2) ⊗ₖ I2) * (F2 ⊗ₖ I2) =
        ((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2 := by
      dsimp only [I2]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
      dsimp only [U16_2]
      rw [hS_on_UF]
      congr 1
      dsimp only [F2, I2]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hm]
  have hUF_iso : (freeBodyUnitary16 * packetIso16)ᴴ * (freeBodyUnitary16 * packetIso16) = 1 := by
    have hU2 : freeBodyUnitary16ᴴ * freeBodyUnitary16 = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, freeBodyUnitary16,
        Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab
          have h1 : star ((-1 : ℂ) ^ (a.val + 1)) * (-1 : ℂ) ^ (a.val + 1) = 1 := by
            simp only [star_pow, star_neg, star_one, ← mul_pow]; norm_num
          simpa using h1
        · simp [hab]
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc freeBodyUnitary16ᴴ, hU2,
      Matrix.one_mul, hF]
  have hiso_trace : ∀ (χ : (Fin 8 × Fin 2) × Fin 2 → ℂ) (a b r s : Fin 2),
      ∑ body : Fin 16,
        ((((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) *ᵥ χ) ((body, a), r) *
        star (((((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) *ᵥ χ) ((body, b), s)) =
      ∑ j : Fin 8, χ ((j, a), r) * star (χ ((j, b), s)) := by
    intro χ a b r s
    set V := freeBodyUnitary16 * packetIso16
    have happ : ∀ (body : Fin 16) (bath ref : Fin 2),
        (((V ⊗ₖ I2) ⊗ₖ I2) *ᵥ χ) ((body, bath), ref) = ∑ j : Fin 8, V body j * χ ((j, bath), ref) := by
      intro body bath ref
      simp only [I2, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [happ, star_sum, star_mul]
    calc
      ∑ body : Fin 16, (∑ j : Fin 8, V body j * χ ((j, a), r)) *
          (∑ k : Fin 8, star (χ ((k, b), s)) * star (V body k))
          = ∑ body : Fin 16, ∑ j : Fin 8, ∑ k : Fin 8,
              (star (V body k) * V body j) * (χ ((j, a), r) * star (χ ((k, b), s))) := by
        refine Finset.sum_congr rfl fun body _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin 8, ∑ k : Fin 8,
            (∑ body : Fin 16, star (V body k) * V body j) *
              (χ ((j, a), r) * star (χ ((k, b), s))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
      _ = ∑ j : Fin 8, ∑ k : Fin 8,
            (if k = j then (1 : ℂ) else 0) * (χ ((j, a), r) * star (χ ((k, b), s))) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hkj := congrFun (congrFun hUF_iso k) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hkj
        rw [hkj]
      _ = ∑ j : Fin 8, χ ((j, a), r) * star (χ ((j, b), s)) := by
        refine Finset.sum_congr rfl fun j _ => by simp
  have hsqrt2_inv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hne]; nlinarith
    have hconj : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by simp
    rw [hconj, ← Complex.ofReal_inv, ← Complex.ofReal_mul, h]
    norm_num
  have hswap_log : ∀ (j : Fin 8) (bath ref : Fin 2),
      ((labelSwap8 ⊗ₖ I2) *ᵥ ψ_log) ((j, bath), ref) =
        if hj : j.val < 4 then
          canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ ref / (Real.sqrt 2 : ℂ)
        else 0 := by
    intro j bath ref
    simp only [I2, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, labelSwap8, ψ_log]
    have hinner : ∀ q : Fin 8, ∀ b : Fin 2,
        (∑ r : Fin 2,
          ((if j.val = b.val * 4 + q.val % 4 ∧ bath.val = q.val / 4 then (1 : ℂ) else 0) *
            (if ref = r then 1 else 0)) *
          (if b = 0 then canonicalIsometryQ0 q r / (Real.sqrt 2 : ℂ) else 0)) =
        if b = 0 ∧ j.val = q.val % 4 ∧ bath.val = q.val / 4 then
          canonicalIsometryQ0 q ref / (Real.sqrt 2 : ℂ)
        else 0 := by
      intro q b
      rw [Finset.sum_eq_single ref]
      · by_cases hb : b = 0
        · subst hb
          by_cases hcond : j.val = q.val % 4 ∧ bath.val = q.val / 4
          · simp [hcond]
          · simp [hcond]
        · simp [hb]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ ref) h
    simp_rw [hinner]
    let q0 : Fin 8 := ⟨bath.val * 4 + j.val % 4, by omega⟩
    rw [Finset.sum_eq_single q0]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · by_cases hj : j.val < 4
        · have hcond : j.val = q0.val % 4 ∧ bath.val = q0.val / 4 := by
            dsimp only [q0]; have := bath.isLt; omega
          have hq0_eq : q0 = ⟨bath.val * 4 + j.val, by omega⟩ := Fin.ext (by dsimp only [q0]; omega)
          rw [if_pos ⟨rfl, hcond⟩, dif_pos hj, hq0_eq]
        · have hcond : ¬ (j.val = q0.val % 4 ∧ bath.val = q0.val / 4) := by
            intro ⟨h1, _⟩; dsimp only [q0] at h1; omega
          rw [if_neg (fun h => hcond h.2), dif_neg hj]
      · intro b _ hb; simp [hb]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro q _ hq
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = 0
      · subst hb
        have hnot : ¬ (j.val = q.val % 4 ∧ bath.val = q.val / 4) := by
          intro ⟨h1, h2⟩; apply hq; apply Fin.ext; dsimp only [q0]; have := q.isLt; omega
        rw [if_neg (fun h => hnot h.2)]
      · simp [hb]
    · intro hq; exact absurd (Finset.mem_univ q0) hq
  dsimp only
  change _ ∧ _ ∧ _ ∧ _
  have htr :
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
          (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) freeBodyUnitary16 (1 : CMatrix (Fin 2) (Fin 2)) *
            physicalPacketSwap16)
          (1 : CMatrix (Fin 2) (Fin 2)) *ᵥ canonicalInitialState16 =
      (((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) *ᵥ ((labelSwap8 ⊗ₖ I2) *ᵥ ψ_log) :=
    htracked_eq
  have hutr :
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
          (physicalPacketSwap16 *
            Matrix.kroneckerMap (fun x1 x2 => x1 * x2) freeBodyUnitary16 (1 : CMatrix (Fin 2) (Fin 2)))
          (1 : CMatrix (Fin 2) (Fin 2)) *ᵥ canonicalInitialState16 =
      (((freeBodyUnitary16 * packetIso16) ⊗ₖ I2) ⊗ₖ I2) *ᵥ ψ_log :=
    huntracked_eq
  simp_rw [htr, hutr]
  have hsum4 : ∀ (g : (j : Fin 8) → j.val < 4 → ℂ),
      (∑ j : Fin 8, if hj : j.val < 4 then g j hj else 0) =
      ∑ k : Fin 4, g ⟨k.val, by omega⟩ k.isLt := by
    intro g
    rw [Fin.sum_univ_eight, Fin.sum_univ_four]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Tracked bath density = diag(7/8, 1/8)
    ext a b
    rw [Finset.sum_comm]
    simp_rw [hiso_trace, hswap_log]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 8,
        (∑ r : Fin 2,
          (if hj : j.val < 4 then canonicalIsometryQ0 ⟨a.val * 4 + j.val, by omega⟩ r / (Real.sqrt 2 : ℂ) else 0) *
          star (if hj : j.val < 4 then canonicalIsometryQ0 ⟨b.val * 4 + j.val, by omega⟩ r / (Real.sqrt 2 : ℂ) else 0)) =
        if hj : j.val < 4 then
          (1 / 2 : ℂ) * ∑ r : Fin 2,
            canonicalIsometryQ0 ⟨a.val * 4 + j.val, by omega⟩ r *
            star (canonicalIsometryQ0 ⟨b.val * 4 + j.val, by omega⟩ r)
        else 0 := by
      intro j
      by_cases hj : j.val < 4
      · simp only [hj, ↓reduceDIte, div_eq_mul_inv, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        calc
          canonicalIsometryQ0 ⟨a.val * 4 + j.val, by omega⟩ r * (Real.sqrt 2 : ℂ)⁻¹ *
              (star (Real.sqrt 2 : ℂ)⁻¹ * star (canonicalIsometryQ0 ⟨b.val * 4 + j.val, by omega⟩ r))
              = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
                (canonicalIsometryQ0 ⟨a.val * 4 + j.val, by omega⟩ r *
                  star (canonicalIsometryQ0 ⟨b.val * 4 + j.val, by omega⟩ r)) := by ring
          _ = (1 / 2 : ℂ) * (canonicalIsometryQ0 ⟨a.val * 4 + j.val, by omega⟩ r *
                star (canonicalIsometryQ0 ⟨b.val * 4 + j.val, by omega⟩ r)) := by rw [hsqrt2_inv_sq]
      · simp [hj]
    simp_rw [hterm]
    rw [hsum4 (fun j hj => (1 / 2 : ℂ) * ∑ r : Fin 2,
      canonicalIsometryQ0 ⟨a.val * 4 + j.val, by omega⟩ r *
      star (canonicalIsometryQ0 ⟨b.val * 4 + j.val, by omega⟩ r)),
      ← Finset.mul_sum, canonicalIsometryQ0_inner_bath]
    fin_cases a <;> fin_cases b <;> norm_num
  · -- Tracked ref density = diag(1/2, 1/2)
    ext r s
    rw [Finset.sum_comm]
    simp_rw [hiso_trace, hswap_log]
    have hterm : ∀ bath : Fin 2, ∀ j : Fin 8,
        (if hj : j.val < 4 then canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ r / (Real.sqrt 2 : ℂ) else 0) *
        star (if hj : j.val < 4 then canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ s / (Real.sqrt 2 : ℂ) else 0) =
        if hj : j.val < 4 then
          (1 / 2 : ℂ) * (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ r *
            star (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ s))
        else 0 := by
      intro bath j
      by_cases hj : j.val < 4
      · simp only [hj, ↓reduceDIte, div_eq_mul_inv, star_mul]
        calc
          canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ r * (Real.sqrt 2 : ℂ)⁻¹ *
              (star (Real.sqrt 2 : ℂ)⁻¹ * star (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ s))
              = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
                (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ r *
                  star (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ s)) := by ring
          _ = _ := by rw [hsqrt2_inv_sq, one_div]; ring
      · simp [hj]
    simp_rw [hterm]
    have hstep : ∀ bath : Fin 2,
        (∑ j : Fin 8, if hj : j.val < 4 then
          (1 / 2 : ℂ) * (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ r *
            star (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ s))
        else 0) =
        (1 / 2 : ℂ) * ∑ k : Fin 4,
          canonicalIsometryQ0 ⟨bath.val * 4 + k.val, by omega⟩ r *
          star (canonicalIsometryQ0 ⟨bath.val * 4 + k.val, by omega⟩ s) := by
      intro bath
      rw [hsum4 (fun j hj => (1 / 2 : ℂ) * (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ r *
        star (canonicalIsometryQ0 ⟨bath.val * 4 + j.val, by omega⟩ s))), ← Finset.mul_sum]
    simp_rw [hstep, ← Finset.mul_sum]
    have hsplit8 : (∑ bath : Fin 2, ∑ k : Fin 4,
        canonicalIsometryQ0 ⟨bath.val * 4 + k.val, by omega⟩ r *
        star (canonicalIsometryQ0 ⟨bath.val * 4 + k.val, by omega⟩ s)) =
        ∑ j : Fin 8, canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j s) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight]
      simp [add_assoc]
    rw [hsplit8, canonicalIsometryQ0_inner_ref]
    fin_cases r <;> fin_cases s <;> norm_num
  · -- Untracked bath density = diag(1, 0)
    have hψ0 : ∀ j r, ψ_log ((j, 0), r) = canonicalIsometryQ0 j r / (Real.sqrt 2 : ℂ) :=
      fun _ _ => if_pos rfl
    have hψ1 : ∀ j r, ψ_log ((j, 1), r) = 0 := fun _ _ => if_neg (show (1 : Fin 2) ≠ 0 by decide)
    ext a b
    rw [Finset.sum_comm]
    simp_rw [hiso_trace]
    fin_cases a <;> fin_cases b
    · change (∑ r : Fin 2, ∑ j : Fin 8, ψ_log ((j, 0), r) * star (ψ_log ((j, 0), r))) =
        (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) 0 0
      simp_rw [hψ0]
      have hreord : ∀ r : Fin 2, ∀ j : Fin 8,
          (canonicalIsometryQ0 j r / (Real.sqrt 2 : ℂ)) *
            star (canonicalIsometryQ0 j r / (Real.sqrt 2 : ℂ)) =
          (1 / 2 : ℂ) * (canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j r)) := by
        intro r j
        simp only [div_eq_mul_inv, star_mul]
        calc
          _ = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
              (canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j r)) := by ring
          _ = _ := by rw [hsqrt2_inv_sq, one_div]; ring
      simp_rw [hreord, ← Finset.mul_sum, canonicalIsometryQ0_inner_ref]
      simp
    · change (∑ r : Fin 2, ∑ j : Fin 8, ψ_log ((j, 0), r) * star (ψ_log ((j, 1), r))) =
        (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) 0 1
      simp [hψ1]
    · change (∑ r : Fin 2, ∑ j : Fin 8, ψ_log ((j, 1), r) * star (ψ_log ((j, 0), r))) =
        (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) 1 0
      simp [hψ1]
    · change (∑ r : Fin 2, ∑ j : Fin 8, ψ_log ((j, 1), r) * star (ψ_log ((j, 1), r))) =
        (Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) 1 1
      simp [hψ1]
  · -- Untracked ref density = diag(1/2, 1/2)
    have hψ0 : ∀ j r, ψ_log ((j, 0), r) = canonicalIsometryQ0 j r / (Real.sqrt 2 : ℂ) :=
      fun _ _ => if_pos rfl
    have hψ1 : ∀ j r, ψ_log ((j, 1), r) = 0 := fun _ _ => if_neg (show (1 : Fin 2) ≠ 0 by decide)
    ext r s
    rw [Finset.sum_comm]
    simp_rw [hiso_trace]
    rw [Fin.sum_univ_two]
    simp_rw [hψ0, hψ1]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    have hreord : ∀ j : Fin 8,
        (canonicalIsometryQ0 j r / (Real.sqrt 2 : ℂ)) *
          star (canonicalIsometryQ0 j s / (Real.sqrt 2 : ℂ)) =
        (1 / 2 : ℂ) * (canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j s)) := by
      intro j
      simp only [div_eq_mul_inv, star_mul]
      calc
        _ = ((Real.sqrt 2 : ℂ)⁻¹ * star (Real.sqrt 2 : ℂ)⁻¹) *
            (canonicalIsometryQ0 j r * star (canonicalIsometryQ0 j s)) := by ring
        _ = _ := by rw [hsqrt2_inv_sq, one_div]; ring
    simp_rw [hreord, ← Finset.mul_sum, canonicalIsometryQ0_inner_ref]
    fin_cases r <;> fin_cases s <;> norm_num

/-! ## Section 3: Canonical JT/EOW Middle-Row Discrepancy & Six Birds `C2` Fredholm Separation -/

/-- Exact canonical `8 × 2` middle-bin isometry `Q_0`, its reduced 1-qubit radiation density
`diag(7/8, 1/8)` (purity `25/32`), the complete middle-bin purity stability interval
`[93/128, 107/128]` (containing `[47/64, 53/64]` and `25/32`), the polar-ball radius margin
`2(1/512)/(1 - 1/512) < 1/128`, and exclusion of every Clifford cut purity `p ∈ {1, 1/2}`. -/
theorem canonical_eow_middle_bin_isometry_and_stability :
    canonicalIsometryQ0ᴴ * canonicalIsometryQ0 = 1 ∧
    (let ρ_body : CMatrix (Fin 8) (Fin 8) :=
        ((1 / 2 : ℝ) : ℂ) • (canonicalIsometryQ0 * canonicalIsometryQ0ᴴ)
     let ρ_rad : CMatrix (Fin 2) (Fin 2) :=
        fun a b => ∑ k : Fin 4, ρ_body ⟨a.val * 4 + k.val, by omega⟩ ⟨b.val * 4 + k.val, by omega⟩
     ρ_rad = Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] ∧
     (Matrix.trace (ρ_rad * ρ_rad)).re = (25 / 32 : ℝ)) ∧
    (∀ p : ℝ, (93 / 128 : ℝ) ≤ p → p ≤ 107 / 128 →
      (1 / 8 : ℝ) < p ^ (4 : ℕ) ∧ p ^ (4 : ℕ) < 1 / 2 ∧
      (1 / 4 : ℝ) < -Real.logb 2 p ∧ -Real.logb 2 p < 3 / 4) ∧
    (2 * (1 / 512 : ℝ) / (1 - 1 / 512) < 1 / 128) ∧
    (∀ p : ℝ, p = 1 ∨ p = 1 / 2 → ¬ ((1 / 8 : ℝ) < p ^ (4 : ℕ) ∧ p ^ (4 : ℕ) < 1 / 2)) := by
  refine ⟨canonicalIsometryQ0_isometry, ?_, ?_, by norm_num, ?_⟩
  · dsimp only
    have hrad : (fun a b : Fin 2 =>
        ∑ k : Fin 4, (((1 / 2 : ℝ) : ℂ) • (canonicalIsometryQ0 * canonicalIsometryQ0ᴴ))
          ⟨a.val * 4 + k.val, by omega⟩ ⟨b.val * 4 + k.val, by omega⟩) =
        Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        ← Finset.mul_sum, canonicalIsometryQ0_inner_bath]
      fin_cases a <;> fin_cases b <;> norm_num
    refine ⟨hrad, ?_⟩
    rw [hrad, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two]
    norm_num
  · intro p hlo hhi
    have hp_pos : 0 < p := by linarith
    have h4lo : (1 / 8 : ℝ) < p ^ (4 : ℕ) := by
      have h1 : (93 / 128 : ℝ) ^ (4 : ℕ) ≤ p ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hlo 4
      have h2 : (1 / 8 : ℝ) < (93 / 128 : ℝ) ^ (4 : ℕ) := by norm_num
      linarith
    have h4hi : p ^ (4 : ℕ) < 1 / 2 := by
      have h1 : p ^ (4 : ℕ) ≤ (107 / 128 : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hp_pos) hhi 4
      have h2 : (107 / 128 : ℝ) ^ (4 : ℕ) < 1 / 2 := by norm_num
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pow : Real.logb 2 (p ^ (4 : ℕ)) = 4 * Real.logb 2 p := by
      simp [Real.logb, Real.log_pow]; ring
    have hlog_lo : Real.logb 2 (1 / 8 : ℝ) < Real.logb 2 (p ^ (4 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) h4lo
    have hlog_hi : Real.logb 2 (p ^ (4 : ℕ)) < Real.logb 2 (1 / 2 : ℝ) :=
      Real.logb_lt_logb (by norm_num) (pow_pos hp_pos 4) h4hi
    have h18 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      rw [Real.logb, show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      field_simp [ne_of_gt hlog2_pos]
      ring
    have h12 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [Real.logb, one_div, Real.log_inv]
      field_simp [ne_of_gt hlog2_pos]
    rw [hlog_pow, h18] at hlog_lo
    rw [hlog_pow, h12] at hlog_hi
    exact ⟨h4lo, h4hi, by linarith, by linarith⟩
  · intro p hp
    rcases hp with rfl | rfl <;> norm_num

/-- Explicit positive constant `p_* = e^{-3} (1/512)^{32} / 16!` used as the canonical
JT/EOW middle-bin lower-bound parameter (deriving `μ(middle_bin) ≥ p_*` from the JT/EOW measure
belongs to the written analysis). -/
def canonicalMiddleBinPStar : ℝ :=
  Real.exp (-3) * (1 / 512 : ℝ) ^ (32 : ℕ) / (Nat.factorial 16 : ℝ)

theorem canonicalMiddleBinPStar_pos : 0 < canonicalMiddleBinPStar := by
  unfold canonicalMiddleBinPStar
  have hf : (0 : ℝ) < (Nat.factorial 16 : ℝ) := by exact_mod_cast Nat.factorial_pos 16
  positivity

/-- Exact middle-row TV and support discrepancy against any zero-mass comparison law and
every deterministic prediction `FiniteLaw.point b_isl` (`b_isl ≠ b_mid`): whenever a `FiniteLaw`
`μ` places mass `≥ p_mid > 0` on `b_mid` where `ν` places mass `0`, `TV μ ν ≥ p_mid > 0`,
`TV μ (FiniteLaw.point b_isl) ≥ p_mid`, and the positive-mass / zero-prediction support witness
`0 < μ.mass b_mid ∧ (FiniteLaw.point b_isl).mass b_mid = 0` holds (from which infinite
unregularized KL loss follows). -/
theorem canonical_jt_middle_row_tv_and_kl_discrepancy
    {B : Type*} [Fintype B] [DecidableEq B]
    (μ ν : FiniteLaw B) (b_mid b_isl : B) (p_mid : ℝ)
    (hp_pos : 0 < p_mid) (hμ_mid : p_mid ≤ μ.mass b_mid)
    (hν_zero : ν.mass b_mid = 0) (hne : b_isl ≠ b_mid) :
    p_mid ≤ TV μ ν ∧ 0 < TV μ ν ∧
    p_mid ≤ TV μ (FiniteLaw.point b_isl) ∧
    0 < μ.mass b_mid ∧ (FiniteLaw.point b_isl).mass b_mid = 0 := by
  have h1 : p_mid ≤ TV μ ν := by
    have h := eventDifference_le_TV μ ν {b_mid}
    simp only [eventMass, Finset.sum_singleton, hν_zero, sub_zero] at h
    exact hμ_mid.trans h
  have hpt_zero : (FiniteLaw.point b_isl).mass b_mid = 0 := by
    simp [FiniteLaw.point, hne.symm]
  have h2 : p_mid ≤ TV μ (FiniteLaw.point b_isl) := by
    have h := eventDifference_le_TV μ (FiniteLaw.point b_isl) {b_mid}
    simp only [eventMass, Finset.sum_singleton, hpt_zero, sub_zero] at h
    exact hμ_mid.trans h
  exact ⟨h1, lt_of_lt_of_le hp_pos h1, h2, lt_of_lt_of_le hp_pos hμ_mid, hpt_zero⟩

/-- The Six Birds `C2` Fredholm linear functional `χ = (3, -7, 4)` on `(1, p_2, p_4)`. -/
def c2FredholmQubit (p2 p4 : ℝ) : ℝ := 3 - 7 * p2 + 4 * p4

/-- Exact Haar mean radiation purity formula for an isometric encoder from `K` to `D = r · b`. -/
def haarMeanPurity (D K r b : ℝ) : ℝ :=
  ((D - 1 / K) * b + (D / K - 1) * r) / (D ^ 2 - 1)

/-- Universal qubit `C2` Fredholm Bloch-length identity, middle-bin negative ceiling,
and zero characterization on `Density (Fin 2)`. -/
theorem qubit_c2_fredholm_bloch_identity_and_separation
    (ρ : Density (Fin 2)) :
    let p2 : ℝ := powerMoment 2 ρ.matrix
    let p4 : ℝ := powerMoment 4 ρ.matrix
    let x : ℝ := 2 * p2 - 1
    (0 ≤ x ∧ x ≤ 1) ∧
    c2FredholmQubit p2 p4 = x * (x - 1) / 2 ∧
    c2FredholmQubit p2 p4 ≤ 0 ∧
    (c2FredholmQubit p2 p4 = 0 ↔ p2 = 1 / 2 ∨ p2 = 1) ∧
    ((47 / 64 : ℝ) ≤ p2 → p2 ≤ 53 / 64 → c2FredholmQubit p2 p4 ≤ -231 / 2048) := by
  let l := ρ.positive.isHermitian.eigenvalues
  have hsum : l 0 + l 1 = 1 := by
    simpa [Fin.sum_univ_two] using density_eigenvalues_sum_one ρ
  have hl0 : 0 ≤ l 0 := ρ.positive.eigenvalues_nonneg 0
  have hl1 : 0 ≤ l 1 := ρ.positive.eigenvalues_nonneg 1
  have hp2 : powerMoment 2 ρ.matrix = l 0 ^ 2 + l 1 ^ 2 := by
    rw [powerMoment_spectral 2 ρ.matrix ρ.positive.isHermitian, Fin.sum_univ_two]
    norm_cast
  have hp4 : powerMoment 4 ρ.matrix = l 0 ^ 4 + l 1 ^ 4 := by
    rw [powerMoment_spectral 4 ρ.matrix ρ.positive.isHermitian, Fin.sum_univ_two]
    norm_cast
  dsimp only
  rw [hp2, hp4]
  have hx_eq : 2 * (l 0 ^ 2 + l 1 ^ 2) - 1 = (l 0 - l 1) ^ 2 := by
    have h1 : (l 0 + l 1) ^ 2 = 1 := by rw [hsum]; norm_num
    nlinarith
  have hx_nn : 0 ≤ 2 * (l 0 ^ 2 + l 1 ^ 2) - 1 := by rw [hx_eq]; exact sq_nonneg _
  have hx_le : 2 * (l 0 ^ 2 + l 1 ^ 2) - 1 ≤ 1 := by
    rw [hx_eq]
    have h1 : |l 0 - l 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (l 0 - l 1)]
  have hid : c2FredholmQubit (l 0 ^ 2 + l 1 ^ 2) (l 0 ^ 4 + l 1 ^ 4) =
      (2 * (l 0 ^ 2 + l 1 ^ 2) - 1) * ((2 * (l 0 ^ 2 + l 1 ^ 2) - 1) - 1) / 2 := by
    unfold c2FredholmQubit
    have h1 : l 1 = 1 - l 0 := by linarith
    rw [h1]; ring
  have hnonpos : c2FredholmQubit (l 0 ^ 2 + l 1 ^ 2) (l 0 ^ 4 + l 1 ^ 4) ≤ 0 := by
    rw [hid]
    have hprod : (2 * (l 0 ^ 2 + l 1 ^ 2) - 1) * ((2 * (l 0 ^ 2 + l 1 ^ 2) - 1) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx_nn (by linarith)
    linarith
  have hzero_iff : c2FredholmQubit (l 0 ^ 2 + l 1 ^ 2) (l 0 ^ 4 + l 1 ^ 4) = 0 ↔
      l 0 ^ 2 + l 1 ^ 2 = 1 / 2 ∨ l 0 ^ 2 + l 1 ^ 2 = 1 := by
    rw [hid]
    constructor
    · intro h
      have hmul : (2 * (l 0 ^ 2 + l 1 ^ 2) - 1) * ((2 * (l 0 ^ 2 + l 1 ^ 2) - 1) - 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · left; linarith
      · right; linarith
    · intro h
      rcases h with h1 | h2
      · rw [h1]; norm_num
      · rw [h2]; norm_num
  refine ⟨⟨hx_nn, hx_le⟩, hid, hnonpos, hzero_iff, fun hlo hhi => ?_⟩
  rw [hid]
  set x := 2 * (l 0 ^ 2 + l 1 ^ 2) - 1
  have hxlo : (15 / 32 : ℝ) ≤ x := by linarith
  have hxhi : x ≤ 21 / 32 := by linarith
  have hcent : (x - 1 / 2) ^ 2 ≤ (5 / 32 : ℝ) ^ 2 := by
    have habs : |x - 1 / 2| ≤ 5 / 32 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [sq_abs (x - 1 / 2)]
  have hprod : x * (x - 1) ≤ -231 / 1024 := by
    have heq : x * (x - 1) = (x - 1 / 2) ^ 2 - 1 / 4 := by ring
    linarith
  linarith

/-- Ensemble `C2` Fredholm separation on the narrower purity window `[47/64, 53/64]` under
`FiniteLaw`, algebraic `haarMeanPurity` identities, and exact rational evaluations on the
stated `D = 8, K = 2, r = 2` reference moment tuples:
1. Any `FiniteLaw` `μ` of 1-qubit densities placing supplied mass `≥ p_* / 2` (`p_* > 0`) on
   the narrower purity window `[47/64, 53/64]` (note: a qubit with spectrum `(3/4, 1/4)` has
   purity `5/8` inside the full middle bin `{1/8 < p^4 < 1/2}` yet Bloch functional
   `-3/32 > -231/2048`) satisfies `3 - 7 E[p_2] + 4 E[p_4] ≤ -(231 / 4096) p_* < 0`, whereas
   every convex combination of the Clifford 1-qubit endpoints `(1, 1)` and `(1/2, 1/8)` has
   exact `C2` value `0`;
2. Algebraic rational identities for `haarMeanPurity` (early/late rank-deficit formulas for all
   `D = r · b`, `K ≠ 0`, `D² - 1 ≠ 0`);
3. Exact rational evaluations on the stated `D = 8, K = 2, r = 2` moment tuples `(4/7, 291/1232)`
   (Haar) vs `(4/7, 1/4)` (uniform Clifford): `haarMeanPurity 8 2 2 4 = 4/7`, `C2` residual
   `-17/308` vs `0`, fourth-moment gap `17/1232`, and unwhitened Gaussian ratio
   `(r + b K) / (D K + 1) = 10/17 ≠ 4/7` (deriving `μ(p_2 ∈ [47/64, 53/64]) ≥ p_* / 2` and
   integrating the Haar, Clifford, and Gaussian moment tuples over their respective probability
   measures belong to the written analysis). -/
theorem canonical_jt_c2_ensemble_separation_and_haar_controls
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FiniteLaw Ω) (ρ : Ω → Density (Fin 2)) (p_star : ℝ) (hp_star : 0 < p_star)
    (hmass : p_star / 2 ≤
      ∑ ω ∈ Finset.univ.filter (fun ω =>
        (47 / 64 : ℝ) ≤ powerMoment 2 (ρ ω).matrix ∧ powerMoment 2 (ρ ω).matrix ≤ 53 / 64),
        μ.mass ω) :
    (c2FredholmQubit
        (∑ ω, μ.mass ω * powerMoment 2 (ρ ω).matrix)
        (∑ ω, μ.mass ω * powerMoment 4 (ρ ω).matrix) ≤ -(231 / 4096 : ℝ) * p_star ∧
      c2FredholmQubit
        (∑ ω, μ.mass ω * powerMoment 2 (ρ ω).matrix)
        (∑ ω, μ.mass ω * powerMoment 4 (ρ ω).matrix) < 0) ∧
    (∀ (lam : ℝ), c2FredholmQubit (lam * 1 + (1 - lam) * (1 / 2)) (lam * 1 + (1 - lam) * (1 / 8)) = 0) ∧
    (∀ (D K r b : ℝ), D = r * b → K ≠ 0 → D ^ 2 - 1 ≠ 0 →
      r * haarMeanPurity D K r b - 1 = (r ^ 2 - 1) * (D - K) / (K * (D ^ 2 - 1)) ∧
      b * K * haarMeanPurity D K r b - 1 = (b ^ 2 - 1) * (D * K - 1) / (D ^ 2 - 1)) ∧
    (haarMeanPurity 8 2 2 4 = 4 / 7 ∧
      c2FredholmQubit (4 / 7) (291 / 1232) = -17 / 308 ∧
      c2FredholmQubit (4 / 7) (1 / 4) = 0 ∧
      (1 / 4 : ℝ) - 291 / 1232 = 17 / 1232 ∧
      ((2 + 4 * 2 : ℝ) / (8 * 2 + 1) = 10 / 17 ∧ (10 / 17 : ℝ) ≠ 4 / 7)) := by
  let S := Finset.univ.filter (fun ω =>
    (47 / 64 : ℝ) ≤ powerMoment 2 (ρ ω).matrix ∧ powerMoment 2 (ρ ω).matrix ≤ 53 / 64)
  have hlin :
      c2FredholmQubit
        (∑ ω, μ.mass ω * powerMoment 2 (ρ ω).matrix)
        (∑ ω, μ.mass ω * powerMoment 4 (ρ ω).matrix) =
      ∑ ω, μ.mass ω * c2FredholmQubit (powerMoment 2 (ρ ω).matrix) (powerMoment 4 (ρ ω).matrix) := by
    unfold c2FredholmQubit
    have h3 : (3 : ℝ) = ∑ ω, μ.mass ω * 3 := by
      rw [← Finset.sum_mul, μ.total, one_mul]
    calc
      3 - 7 * ∑ ω, μ.mass ω * powerMoment 2 (ρ ω).matrix +
          4 * ∑ ω, μ.mass ω * powerMoment 4 (ρ ω).matrix
          = (∑ ω, μ.mass ω * 3) - (∑ ω, 7 * (μ.mass ω * powerMoment 2 (ρ ω).matrix)) +
            (∑ ω, 4 * (μ.mass ω * powerMoment 4 (ρ ω).matrix)) := by
        rw [← h3, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ ω, (μ.mass ω * 3 - 7 * (μ.mass ω * powerMoment 2 (ρ ω).matrix) +
            4 * (μ.mass ω * powerMoment 4 (ρ ω).matrix)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      _ = ∑ ω, μ.mass ω * (3 - 7 * powerMoment 2 (ρ ω).matrix +
            4 * powerMoment 4 (ρ ω).matrix) := by
        refine Finset.sum_congr rfl fun ω _ => by ring
  have hc2_ens :
      c2FredholmQubit
        (∑ ω, μ.mass ω * powerMoment 2 (ρ ω).matrix)
        (∑ ω, μ.mass ω * powerMoment 4 (ρ ω).matrix) ≤ -(231 / 4096 : ℝ) * p_star := by
    rw [hlin]
    have hsplit :
        ∑ ω, μ.mass ω * c2FredholmQubit (powerMoment 2 (ρ ω).matrix) (powerMoment 4 (ρ ω).matrix) ≤
        ∑ ω ∈ S, μ.mass ω * c2FredholmQubit (powerMoment 2 (ρ ω).matrix) (powerMoment 4 (ρ ω).matrix) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hrest : ∑ ω ∈ Finset.univ \ S,
          μ.mass ω * c2FredholmQubit (powerMoment 2 (ρ ω).matrix) (powerMoment 4 (ρ ω).matrix) ≤ 0 :=
        Finset.sum_nonpos fun ω _ =>
          mul_nonpos_of_nonneg_of_nonpos (μ.nonneg ω)
            (qubit_c2_fredholm_bloch_identity_and_separation (ρ ω)).2.2.1
      linarith
    have honS :
        ∑ ω ∈ S, μ.mass ω * c2FredholmQubit (powerMoment 2 (ρ ω).matrix) (powerMoment 4 (ρ ω).matrix) ≤
        ∑ ω ∈ S, μ.mass ω * (-231 / 2048 : ℝ) := by
      refine Finset.sum_le_sum fun ω hω => ?_
      have hmem := (Finset.mem_filter.mp hω).2
      exact mul_le_mul_of_nonneg_left
        ((qubit_c2_fredholm_bloch_identity_and_separation (ρ ω)).2.2.2.2 hmem.1 hmem.2) (μ.nonneg ω)
    have hbound : ∑ ω ∈ S, μ.mass ω * (-231 / 2048 : ℝ) ≤ -(231 / 4096 : ℝ) * p_star := by
      rw [← Finset.sum_mul]
      linarith
    exact (hsplit.trans honS).trans hbound
  refine ⟨⟨hc2_ens, by linarith⟩, fun lam => by unfold c2FredholmQubit; ring, ?_, ?_⟩
  · intro D K r b hD hK hden
    unfold haarMeanPurity
    constructor
    · field_simp [hK, hden]; rw [hD]; ring
    · field_simp [hK, hden]; rw [hD]; ring
  · refine ⟨by unfold haarMeanPurity; norm_num, by unfold c2FredholmQubit; norm_num,
      by unfold c2FredholmQubit; norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩

/-! ## Section 4: Source Selection with Independence — Full Exposure, Bounded-Precision Native Realizer, Port Join & Robust `¬ Γ_scr` Witness -/

private theorem trace_conjTranspose_diag_mul_re
    {N P : Type*} [Fintype N] [DecidableEq N] [Fintype P]
    (r : N → ℝ) (X : CMatrix N P) :
    (Matrix.trace (Xᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * X)).re =
      ∑ i : N, r i * ∑ p : P, Complex.normSq (X i p) := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  have hmul : ∀ p : P, ((Xᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * X) p p).re =
      ∑ i : N, r i * Complex.normSq (X i p) := by
    intro p
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have heq : (star (X i p) * (r i : ℂ)) * X i p = (r i : ℂ) * (X i p * (starRingEnd ℂ) (X i p)) := by
      rw [Complex.star_def]; ring
    rw [heq, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private theorem trace_conjTranspose_mul_self_re
    {N P : Type*} [Fintype N] [Fintype P] (X : CMatrix N P) :
    (Matrix.trace (Xᴴ * X)).re = ∑ i : N, ∑ p : P, Complex.normSq (X i p) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  have heq : star (X i p) * X i p = X i p * (starRingEnd ℂ) (X i p) := by
    rw [Complex.star_def, mul_comm]
  rw [heq, Complex.mul_conj, Complex.ofReal_re]

/-- Spectral-box norm controls on `r ∈ [1/2, 3/2]^N` with `R = diag(r)` and `Fᴴ F = R`:
1. Quadratic operator bounds `‖R^{-1/2} v‖² ≤ 2 ‖v‖²` and `‖F v‖² ≤ (3/2) ‖v‖²`;
2. On the physical Gram trace cut `Re Tr(Bᴴ R B) + Re Tr(Cᴴ R C) ≤ T_cut`, the Hilbert–Schmidt
   norms satisfy `Re Tr(Bᴴ B) ≤ 2 T_cut` and `Re Tr(Cᴴ C) ≤ 2 T_cut`. -/
theorem canonical_spectral_box_norm_bounds
    {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq N]
    (r : N → ℝ) (F : CMatrix M N) (B : CMatrix N N) (C : CMatrix N K) (T_cut : ℝ)
    (hbox : ∀ i : N, (1 / 2 : ℝ) ≤ r i ∧ r i ≤ 3 / 2)
    (hF : Fᴴ * F = Matrix.diagonal (fun i => (r i : ℂ)))
    (hcut : (Matrix.trace (Bᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * B)).re +
        (Matrix.trace (Cᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * C)).re ≤ T_cut) :
    (∀ v : N → ℂ,
      (∑ i : N, Complex.normSq ((Real.sqrt (r i))⁻¹ • v i)) ≤
        2 * (∑ i : N, Complex.normSq (v i))) ∧
    (∀ v : N → ℂ,
      (∑ m : M, Complex.normSq ((F *ᵥ v) m)) ≤
        (3 / 2 : ℝ) * (∑ i : N, Complex.normSq (v i))) ∧
    (Matrix.trace (Bᴴ * B)).re ≤ 2 * T_cut ∧
    (Matrix.trace (Cᴴ * C)).re ≤ 2 * T_cut := by
  have hB_half : (1 / 2 : ℝ) * (Matrix.trace (Bᴴ * B)).re ≤
      (Matrix.trace (Bᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * B)).re := by
    rw [trace_conjTranspose_diag_mul_re, trace_conjTranspose_mul_self_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hbox i).1 (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hC_half : (1 / 2 : ℝ) * (Matrix.trace (Cᴴ * C)).re ≤
      (Matrix.trace (Cᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * C)).re := by
    rw [trace_conjTranspose_diag_mul_re, trace_conjTranspose_mul_self_re, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hbox i).1 (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hB_nn : 0 ≤ (Matrix.trace (Bᴴ * B)).re := by
    rw [trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hC_nn : 0 ≤ (Matrix.trace (Cᴴ * C)).re := by
    rw [trace_conjTranspose_mul_self_re]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · intro v
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hri_pos : 0 < r i := by linarith [(hbox i).1]
    have hsq : ((Real.sqrt (r i))⁻¹) ^ 2 ≤ 2 := by
      rw [inv_pow, Real.sq_sqrt (le_of_lt hri_pos)]
      exact (inv_le_comm₀ hri_pos (by norm_num)).mpr (by linarith [(hbox i).1])
    have hns : Complex.normSq ((Real.sqrt (r i))⁻¹ • v i) =
        ((Real.sqrt (r i))⁻¹) ^ 2 * Complex.normSq (v i) := by
      rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    rw [hns]
    exact mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)
  · intro v
    have hquad : (∑ m : M, Complex.normSq ((F *ᵥ v) m)) =
        ∑ i : N, r i * Complex.normSq (v i) := by
      have hre : ((∑ m : M, star ((F *ᵥ v) m) * (F *ᵥ v) m) : ℂ) =
          ∑ i : N, (r i : ℂ) * (star (v i) * v i) := by
        calc
          ∑ m : M, star ((F *ᵥ v) m) * (F *ᵥ v) m
              = ∑ m : M, (∑ i : N, star (v i) * star (F m i)) * (∑ j : N, F m j * v j) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
          _ = ∑ i : N, ∑ j : N, star (v i) * ((Fᴴ * F) i j) * v j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => by ring
          _ = ∑ i : N, (r i : ℂ) * (star (v i) * v i) := by
            rw [hF]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
      have hre' := congrArg Complex.re hre
      simp only [Complex.re_sum] at hre'
      convert hre' using 1
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (star (v i)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re]
    rw [hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hbox i).2 (Complex.normSq_nonneg _)

private theorem posDef_inv_sqrt_whitens
    {P : Type*} [Fintype P] [DecidableEq P] (A : CMatrix P P) (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ᴴ = (CFC.sqrt A)⁻¹ ∧ (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  set S := CFC.sqrt A
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hS_unit : IsUnit S := (IsStrictlyPositive.sqrt hA.isStrictlyPositive).2
  have hS_det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨(hS_herm.inv).eq, ?_⟩
  rw [← hS_sq, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hS_det,
    Matrix.one_mul, Matrix.mul_nonsing_inv _ hS_det]

/-- Full canonical unitary exposure from current boundary Grams:
given rectangular packet frame `F : CMatrix M N` with `Fᴴ F = R` (`R` positive-definite,
`R_inv_sqrt := (CFC.sqrt R)⁻¹`, `O := F * R_inv_sqrt`), invertible `B : CMatrix N N`,
`G_B := F * B`, `A_B := G_Bᴴ * G_B`, `S_B := G_Bᴴ * F`, `A_B_inv_sqrt := (CFC.sqrt A_B)⁻¹`,
`Q_B := G_B * A_B_inv_sqrt`, and `U_0 := A_B_inv_sqrt * S_B * R_inv_sqrt`:
1. `O` is isometric (`Oᴴ O = 1`) and `U_0 = Q_Bᴴ * O`;
2. `U_0` is unitary on `ℂ^N` (`U_0ᴴ U_0 = 1 ∧ U_0 U_0ᴴ = 1`);
3. Left physical-carrier gauge invariance: for any isometry `V : CMatrix M' M` (`Vᴴ V = 1`),
   replacing `F ↦ V * F` leaves `R, A_B, S_B, U_0` identically unchanged;
4. Right equivariance: for any unitary `V : Matrix.unitaryGroup N ℂ`, replacing `B ↦ B * V.val`
   transforms `U_0 ↦ V.valᴴ * U_0`;
5. Completed-frame code injection: for any `C : CMatrix N K` (`G_C := F * C`, `A_C := G_Cᴴ G_C`
   positive-definite, `Q_C := G_C * (CFC.sqrt A_C)⁻¹`), any `J : CMatrix N K` and unitary
   `w_q : CMatrix N N` extending `q := R_inv_sqrt * (Fᴴ * G_C) * (CFC.sqrt A_C)⁻¹`
   (`w_q * J = q`), the completed unitary `U := Q_Bᴴ * (O * w_q)` is unitary on `ℂ^N` and
   satisfies `U * J = Q_Bᴴ * Q_C`. -/
theorem canonical_full_gram_unitary_exposure
    {M M' N K : Type*} [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M']
    [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    (F : CMatrix M N) (B : CMatrix N N) (C : CMatrix N K)
    (hR : (Fᴴ * F).PosDef) (hB : IsUnit B) :
    let R := Fᴴ * F
    let R_is := (CFC.sqrt R)⁻¹
    let O := F * R_is
    let G_B := F * B
    let A_B := G_Bᴴ * G_B
    let S_B := G_Bᴴ * F
    let A_B_is := (CFC.sqrt A_B)⁻¹
    let Q_B := G_B * A_B_is
    let U_0 := A_B_is * S_B * R_is
    Oᴴ * O = 1 ∧
    U_0 = Q_Bᴴ * O ∧
    (U_0ᴴ * U_0 = 1 ∧ U_0 * U_0ᴴ = 1) ∧
    (∀ (V : CMatrix M' M), Vᴴ * V = 1 →
      let F' := V * F
      let G_B' := F' * B
      F'ᴴ * F' = R ∧ G_B'ᴴ * G_B' = A_B ∧ G_B'ᴴ * F' = S_B ∧
      (CFC.sqrt (G_B'ᴴ * G_B'))⁻¹ * (G_B'ᴴ * F') * (CFC.sqrt (F'ᴴ * F'))⁻¹ = U_0) ∧
    (∀ (V : Matrix.unitaryGroup N ℂ),
      let G_Br := F * (B * V.val)
      (CFC.sqrt (G_Brᴴ * G_Br))⁻¹ * (G_Brᴴ * F) * R_is = V.valᴴ * U_0) ∧
    (∀ (J : CMatrix N K) (w_q : CMatrix N N),
      w_qᴴ * w_q = 1 → w_q * w_qᴴ = 1 →
      w_q * J = R_is * (Fᴴ * (F * C)) * (CFC.sqrt ((F * C)ᴴ * (F * C)))⁻¹ →
      let U := Q_Bᴴ * (O * w_q)
      let Q_C := (F * C) * (CFC.sqrt ((F * C)ᴴ * (F * C)))⁻¹
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ U * J = Q_Bᴴ * Q_C) := by
  dsimp only
  set R := Fᴴ * F
  set R_is := (CFC.sqrt R)⁻¹
  set O := F * R_is
  set G_B := F * B
  set A_B := G_Bᴴ * G_B
  set S_B := G_Bᴴ * F
  set A_B_is := (CFC.sqrt A_B)⁻¹
  set Q_B := G_B * A_B_is
  set U_0 := A_B_is * S_B * R_is
  obtain ⟨hRis_herm, hRis_w⟩ := posDef_inv_sqrt_whitens R hR
  have hAB_pos : A_B.PosDef := by
    have heq : A_B = Bᴴ * R * B := by
      dsimp only [A_B, G_B, R]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hR.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hB)
  obtain ⟨hABis_herm, hABis_w⟩ := posDef_inv_sqrt_whitens A_B hAB_pos
  have hO_iso : Oᴴ * O = 1 := by
    dsimp only [O]
    rw [Matrix.conjTranspose_mul, hRis_herm, ← Matrix.mul_assoc, Matrix.mul_assoc R_is Fᴴ F]
    exact hRis_w
  have hU0_eq : U_0 = Q_Bᴴ * O := by
    dsimp only [U_0, Q_B, O, S_B, G_B, A_B_is]
    rw [Matrix.conjTranspose_mul (F * B), hABis_herm]
    simp only [Matrix.mul_assoc]
  have hS_R_unit : IsUnit (CFC.sqrt R) := (IsStrictlyPositive.sqrt hR.isStrictlyPositive).2
  have hS_R_det := (Matrix.isUnit_iff_isUnit_det (CFC.sqrt R)).mp hS_R_unit
  have hS_R_herm : (CFC.sqrt R).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).1
  have hS_R_sq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hGB_eq : G_B = O * (CFC.sqrt R * B) := by
    dsimp only [G_B, O, R_is]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt R)⁻¹,
      Matrix.nonsing_inv_mul _ hS_R_det, Matrix.one_mul]
  let M_B : CMatrix N N := CFC.sqrt R * B * A_B_is
  have hMB_iso : M_Bᴴ * M_B = 1 := by
    dsimp only [M_B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hABis_herm, hS_R_herm.eq]
    calc
      A_B_is * (Bᴴ * CFC.sqrt R) * (CFC.sqrt R * B * A_B_is)
          = A_B_is * (Bᴴ * (CFC.sqrt R * CFC.sqrt R) * B) * A_B_is := by simp only [Matrix.mul_assoc]
      _ = A_B_is * A_B * A_B_is := by
        rw [hS_R_sq]
        have hAB_eq : Bᴴ * R * B = A_B := by
          dsimp only [A_B, G_B, R]
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        rw [hAB_eq]
      _ = 1 := hABis_w
  have hMB_unitary : M_B * M_Bᴴ = 1 := mul_eq_one_comm.mp hMB_iso
  have hQB_eq : Q_B = O * M_B := by
    dsimp only [Q_B, M_B]
    rw [hGB_eq, Matrix.mul_assoc]
  have hU0_eq_MB : U_0 = M_Bᴴ := by
    rw [hU0_eq, hQB_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, hO_iso, Matrix.mul_one]
  have hU0_unitary : U_0ᴴ * U_0 = 1 ∧ U_0 * U_0ᴴ = 1 := by
    rw [hU0_eq_MB, Matrix.conjTranspose_conjTranspose]
    exact ⟨hMB_unitary, hMB_iso⟩
  refine ⟨hO_iso, hU0_eq, hU0_unitary, ?_, ?_, ?_⟩
  · intro V hV
    have hR' : (V * F)ᴴ * (V * F) = R := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
    have hA' : (V * F * B)ᴴ * (V * F * B) = A_B := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc
        Bᴴ * (Fᴴ * Vᴴ) * (V * F * B) = Bᴴ * (Fᴴ * (Vᴴ * V) * F) * B := by
          simp only [Matrix.mul_assoc]
        _ = A_B := by
          rw [hV, Matrix.mul_one]
          dsimp only [A_B, G_B]
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    have hS' : (V * F * B)ᴴ * (V * F) = S_B := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc
        Bᴴ * (Fᴴ * Vᴴ) * (V * F) = Bᴴ * (Fᴴ * (Vᴴ * V) * F) := by simp only [Matrix.mul_assoc]
        _ = S_B := by
          rw [hV, Matrix.mul_one]
          dsimp only [S_B, G_B]
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    exact ⟨hR', hA', hS', by rw [hA', hS', hR']⟩
  · intro V
    set A_Br := (F * (B * V.val))ᴴ * (F * (B * V.val))
    have hVV : V.val * V.valᴴ = 1 := V.property.2
    have hVhV : V.valᴴ * V.val = 1 := V.property.1
    have hABr_eq : A_Br = V.valᴴ * A_B * V.val := by
      dsimp only [A_Br, A_B, G_B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hS_AB_nn : (0 : CMatrix N N) ≤ CFC.sqrt A_B := CFC.sqrt_nonneg A_B
    have hconj_nn : (0 : CMatrix N N) ≤ V.valᴴ * CFC.sqrt A_B * V.val := by
      rw [Matrix.nonneg_iff_posSemidef] at hS_AB_nn ⊢
      exact hS_AB_nn.conjTranspose_mul_mul_same V.val
    have hconj_sq : (V.valᴴ * CFC.sqrt A_B * V.val) * (V.valᴴ * CFC.sqrt A_B * V.val) = A_Br := by
      calc
        (V.valᴴ * CFC.sqrt A_B * V.val) * (V.valᴴ * CFC.sqrt A_B * V.val)
            = V.valᴴ * CFC.sqrt A_B * (V.val * V.valᴴ) * CFC.sqrt A_B * V.val := by
          simp only [Matrix.mul_assoc]
        _ = V.valᴴ * (CFC.sqrt A_B * CFC.sqrt A_B) * V.val := by
          rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A_Br := by
          rw [CFC.sqrt_mul_sqrt_self A_B hAB_pos.posSemidef.nonneg, hABr_eq]
    have hsqrt_conj : CFC.sqrt A_Br = V.valᴴ * CFC.sqrt A_B * V.val :=
      (CFC.sqrt_eq_iff A_Br (V.valᴴ * CFC.sqrt A_B * V.val)
        (by rw [hABr_eq, Matrix.nonneg_iff_posSemidef]
            exact hAB_pos.posSemidef.conjTranspose_mul_mul_same V.val) hconj_nn).mpr hconj_sq
    have hinv_conj : (CFC.sqrt A_Br)⁻¹ = V.valᴴ * A_B_is * V.val := by
      rw [hsqrt_conj]
      have hS_AB_unit : IsUnit (CFC.sqrt A_B) := (IsStrictlyPositive.sqrt hAB_pos.isStrictlyPositive).2
      have hS_AB_det := (Matrix.isUnit_iff_isUnit_det (CFC.sqrt A_B)).mp hS_AB_unit
      have hprod : (V.valᴴ * A_B_is * V.val) * (V.valᴴ * CFC.sqrt A_B * V.val) = 1 := by
        calc
          (V.valᴴ * A_B_is * V.val) * (V.valᴴ * CFC.sqrt A_B * V.val)
              = V.valᴴ * A_B_is * (V.val * V.valᴴ) * CFC.sqrt A_B * V.val := by
            simp only [Matrix.mul_assoc]
          _ = V.valᴴ * (A_B_is * CFC.sqrt A_B) * V.val := by
            rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hS_AB_det, Matrix.mul_one, hVhV]
      exact Matrix.inv_eq_left_inv hprod
    rw [hinv_conj]
    have hSBr : (F * (B * V.val))ᴴ * F = V.valᴴ * S_B := by
      dsimp only [S_B, G_B]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hSBr]
    calc
      V.valᴴ * A_B_is * V.val * (V.valᴴ * S_B) * R_is
          = V.valᴴ * A_B_is * (V.val * V.valᴴ) * S_B * R_is := by simp only [Matrix.mul_assoc]
      _ = V.valᴴ * U_0 := by
        rw [hVV, Matrix.mul_one]
        dsimp only [U_0]; simp only [Matrix.mul_assoc]
  · intro J w_q hw1 hw2 hwJ
    have hU_eq : Q_Bᴴ * (O * w_q) = U_0 * w_q := by
      rw [← Matrix.mul_assoc, ← hU0_eq]
    have hU_unit : (Q_Bᴴ * (O * w_q))ᴴ * (Q_Bᴴ * (O * w_q)) = 1 ∧
        (Q_Bᴴ * (O * w_q)) * (Q_Bᴴ * (O * w_q))ᴴ = 1 := by
      rw [hU_eq, Matrix.conjTranspose_mul]
      refine ⟨?_, ?_⟩
      · calc
          w_qᴴ * U_0ᴴ * (U_0 * w_q) = w_qᴴ * (U_0ᴴ * U_0) * w_q := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU0_unitary.1, Matrix.mul_one, hw1]
      · calc
          U_0 * w_q * (w_qᴴ * U_0ᴴ) = U_0 * (w_q * w_qᴴ) * U_0ᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hw2, Matrix.mul_one, hU0_unitary.2]
    refine ⟨hU_unit, ?_⟩
    have hO_q : O * (R_is * (Fᴴ * (F * C))) = F * C := by
      dsimp only [O]
      calc
        F * R_is * (R_is * (Fᴴ * (F * C)))
            = F * (R_is * R_is * R) * C := by dsimp only [R]; simp only [Matrix.mul_assoc]
        _ = F * C := by
          have hR_inv : R_is * R_is * R = 1 := by
            set S_R := CFC.sqrt R
            change S_R⁻¹ * S_R⁻¹ * R = 1
            rw [← hS_R_sq]
            calc
              S_R⁻¹ * S_R⁻¹ * (S_R * S_R) = S_R⁻¹ * (S_R⁻¹ * S_R) * S_R := by
                simp only [Matrix.mul_assoc]
              _ = 1 := by
                rw [Matrix.nonsing_inv_mul _ hS_R_det, Matrix.mul_one,
                  Matrix.nonsing_inv_mul _ hS_R_det]
          rw [hR_inv, Matrix.mul_one]
    calc
      Q_Bᴴ * (O * w_q) * J = Q_Bᴴ * (O * (w_q * J)) := by simp only [Matrix.mul_assoc]
      _ = Q_Bᴴ * (O * (R_is * (Fᴴ * (F * C)) * (CFC.sqrt ((F * C)ᴴ * (F * C)))⁻¹)) := by rw [hwJ]
      _ = Q_Bᴴ * ((O * (R_is * (Fᴴ * (F * C)))) * (CFC.sqrt ((F * C)ᴴ * (F * C)))⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = Q_Bᴴ * ((F * C) * (CFC.sqrt ((F * C)ᴴ * (F * C)))⁻¹) := by rw [hO_q]

/-- The literal full canonical Gram exposure matrix
`U_0(F, B) = A_B^{-1/2} S_B R^{-1/2}` (`G_B = F * B`, `A_B = G_Bᴴ * G_B`, `S_B = G_Bᴴ * F`,
`R = Fᴴ * F`). -/
def canonicalFullGramUnitary {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (F : CMatrix M N) (B : CMatrix N N) : CMatrix N N :=
  let G_B := F * B
  (CFC.sqrt (G_Bᴴ * G_B))⁻¹ * (G_Bᴴ * F) * (CFC.sqrt (Fᴴ * F))⁻¹

/-- The literal full canonical Gram exposure unitary in `Matrix.unitaryGroup N ℂ`, proved unitary
directly via `canonical_full_gram_unitary_exposure`. -/
def canonicalFullGramUnitaryGroup {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N]
    (F : CMatrix M N) (B : CMatrix N N)
    (hR : (Fᴴ * F).PosDef) (hB : IsUnit B) : Matrix.unitaryGroup N ℂ :=
  ⟨canonicalFullGramUnitary F B,
    Matrix.mem_unitaryGroup_iff'.mpr
      (canonical_full_gram_unitary_exposure (M' := M) (K := N) F B 1 hR hB).2.2.1.1⟩

private theorem canonical_adjugate_continuous {N : Type*} [Fintype N] [DecidableEq N] :
    Continuous (Matrix.adjugate : CMatrix N N → CMatrix N N) := by
  apply continuous_matrix
  intro i j
  simp only [Matrix.adjugate_apply]
  exact (continuous_id.matrix_updateRow j continuous_const).matrix_det

private theorem canonical_matrix_inverse_measurable {N : Type*} [Fintype N] [DecidableEq N] :
    Measurable (fun A : CMatrix N N => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul canonical_adjugate_continuous.measurable

private theorem canonical_rect_mul_continuous {P Q R : Type*} [Fintype P] [Fintype Q] [Fintype R] :
    Continuous (fun p : CMatrix P Q × CMatrix Q R => p.1 * p.2) := by
  apply continuous_matrix
  intro i k
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ fun j _ =>
    (continuous_fst.matrix_elem i j).mul (continuous_snd.matrix_elem j k)

private theorem canonical_rect_inv_sqrt_measurable
    {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] :
    Measurable (fun A : CMatrix M N => (CFC.sqrt (Aᴴ * A))⁻¹) := by
  letI : CStarAlgebra (CMatrix N N) := {}
  have hgram_cont : Continuous (fun A : CMatrix M N => Aᴴ * A) :=
    canonical_rect_mul_continuous.comp
      ((continuous_id.matrix_conjTranspose).prodMk continuous_id)
  have hsqrt_cont : Continuous (fun A : CMatrix M N => CFC.sqrt (Aᴴ * A)) :=
    CFC.continuousOn_sqrt.comp_continuous hgram_cont fun A =>
      (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  exact canonical_matrix_inverse_measurable.comp hsqrt_cont.measurable

private theorem canonical_rect_mul_measurable
    {Ω P Q R : Type*} [MeasurableSpace Ω] [Fintype P] [Fintype Q] [Fintype R]
    {f : Ω → CMatrix P Q} {g : Ω → CMatrix Q R} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => f ω * g ω) := by
  have hentry : ∀ i k, Measurable (fun ω => (f ω * g ω) i k) := fun i k => by
    simp only [Matrix.mul_apply]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((continuous_id.matrix_elem i j).measurable.comp hf).mul
      ((continuous_id.matrix_elem j k).measurable.comp hg)
  have hpi : Measurable (fun ω => (fun i k => (f ω * g ω) i k) : Ω → P → R → ℂ) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => hentry i k
  have hof : Continuous (Matrix.of : (P → R → ℂ) → CMatrix P R) :=
    continuous_matrix fun i k => (continuous_apply k).comp (continuous_apply i)
  exact hof.measurable.comp hpi

theorem canonicalFullGramUnitaryGroup_measurable
    {Ω M N : Type*} [MeasurableSpace Ω] [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (F : Ω → CMatrix M N) (B : Ω → CMatrix N N)
    (hF : Measurable F) (hB_m : Measurable B)
    (hR : ∀ ω, ((F ω)ᴴ * F ω).PosDef) (hB : ∀ ω, IsUnit (B ω)) :
    Measurable (fun ω => canonicalFullGramUnitaryGroup (F ω) (B ω) (hR ω) (hB ω)) := by
  have hG_m : Measurable (fun ω => F ω * B ω) := canonical_rect_mul_measurable hF hB_m
  have hAB_is_m : Measurable (fun ω => (CFC.sqrt ((F ω * B ω)ᴴ * (F ω * B ω)))⁻¹) :=
    canonical_rect_inv_sqrt_measurable.comp hG_m
  have hR_is_m : Measurable (fun ω => (CFC.sqrt ((F ω)ᴴ * F ω))⁻¹) :=
    canonical_rect_inv_sqrt_measurable.comp hF
  have hSB_m : Measurable (fun ω => (F ω * B ω)ᴴ * F ω) :=
    canonical_rect_mul_measurable (continuous_id.matrix_conjTranspose.measurable.comp hG_m) hF
  have hABSB_m : Measurable (fun ω => (CFC.sqrt ((F ω * B ω)ᴴ * (F ω * B ω)))⁻¹ * ((F ω * B ω)ᴴ * F ω)) :=
    canonical_rect_mul_measurable hAB_is_m hSB_m
  have hU0_m : Measurable (fun ω => canonicalFullGramUnitary (F ω) (B ω)) :=
    canonical_rect_mul_measurable hABSB_m hR_is_m
  exact hU0_m.subtype_mk

private def tracePairReadoutLocal {I : Type*} [Fintype I] [DecidableEq I]
    (T : CMatrix I I) : CMatrix I I →L[ℝ] ℝ :=
  Complex.reCLM.comp ((Matrix.traceLinearMap I ℝ ℂ).comp (LinearMap.mulLeft ℝ T)).toContinuousLinearMap

/-- Bounded-precision strict-slack + noisy-calibration native-word realizer order-2 diamond bound:
on ANY probability space `(Ω, μ)` with wire carrier `Basis W` (`N := Fintype.card (Basis W)`),
measurable canonical packet frame `F` and invertible basis `B` defining the **literal**
canonical Gram exposure unitary `U_0 ω = canonicalFullGramUnitaryGroup (F ω) (B ω)`
(`(U_0 ω).val = canonicalFullGramUnitary (F ω) (B ω)`), a supplied finite native-word net
`(L, word)` covering unitary encodings within strict slack `0 < ρ < η = 1/(16 N)`
(`χ := η - ρ > 0`), and a measurable noisy calibration readout `U_hat` matching `U_0` within
`χ / 4` up to phase on measurable calibration-good event `G` (`(μ Gᶜ).toReal ≤ p_cal`):
constructs via `measurable_native_net_selector` a measurable phase-invariant selector
`choice : Matrix.unitaryGroup (Basis W) ℂ → Fin k` whose **literally executed native-word
unitary** `D_x := nativeGramWordUnitary L word ∘ choice ∘ U_hat`
(`(D_x ω).val = nativeWordMatrix (word (choice (U_hat ω)))`) satisfies unconditionally:
- `momentChannelDiamondDistance μ 2 U_0 D_x ≤ 4 ρ + χ + 2 p_cal`;
- Deterministic calibration (`p_cal = 0`): `momentChannelDiamondDistance μ 2 U_0 D_x < 1/(4N)`;
- Noisy calibration (`p_cal ≤ 3 χ / 2`): `momentChannelDiamondDistance μ 2 U_0 D_x ≤ 1/(4N)`. -/
theorem bounded_precision_native_realizer_order2_diamond
    {Ω M W : Type*} [MeasurableSpace Ω] [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → CMatrix M (Basis W)) (B : Ω → CMatrix (Basis W) (Basis W))
    (hF : Measurable F) (hB_m : Measurable B)
    (hR : ∀ ω, ((F ω)ᴴ * F ω).PosDef) (hB : ∀ ω, IsUnit (B ω))
    {k : ℕ} (L : Fin k → ℕ) (word : (i : Fin k) → NativeWord W (L i))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hslack : ρ < 1 / (16 * (Fintype.card (Basis W) : ℝ)))
    (cover : ∀ U : {U : CMatrix (Basis W) (Basis W) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word i) - z • U.val‖ < ρ)
    (U_hat : Ω → Matrix.unitaryGroup (Basis W) ℂ) (hUhat : Measurable U_hat)
    (G : Set Ω) (hG : MeasurableSet G)
    (p_cal : ℝ) (hp_cal : (μ Gᶜ).toReal ≤ p_cal)
    (hcal : ∀ ω ∈ G, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖(U_hat ω).val - z • canonicalFullGramUnitary (F ω) (B ω)‖ ≤
        (1 / (16 * (Fintype.card (Basis W) : ℝ)) - ρ) / 4) :
    let N : ℝ := (Fintype.card (Basis W) : ℝ)
    let χ : ℝ := 1 / (16 * N) - ρ
    let U_0 : Ω → Matrix.unitaryGroup (Basis W) ℂ :=
      fun ω => canonicalFullGramUnitaryGroup (F ω) (B ω) (hR ω) (hB ω)
    ∃ choice : Matrix.unitaryGroup (Basis W) ℂ → Fin k,
      Measurable choice ∧
      (∀ U V {z : ℂ}, ‖z‖ = 1 → V.val = z • U.val → choice V = choice U) ∧
      (let D_x : Ω → Matrix.unitaryGroup (Basis W) ℂ :=
          nativeGramWordUnitary L word ∘ choice ∘ U_hat
       (∀ ω, (D_x ω).val = nativeWordMatrix (word (choice (U_hat ω)))) ∧
       momentChannelDiamondDistance μ 2 U_0 D_x ≤ 4 * ρ + χ + 2 * p_cal ∧
       (p_cal = 0 → momentChannelDiamondDistance μ 2 U_0 D_x < 1 / (4 * N)) ∧
       (p_cal ≤ (3 / 2 : ℝ) * χ → momentChannelDiamondDistance μ 2 U_0 D_x ≤ 1 / (4 * N))) := by
  dsimp only
  set N : ℝ := (Fintype.card (Basis W) : ℝ)
  have hN : 0 < N := by
    by_contra hle
    push_neg at hle
    have hnonpos : 1 / (16 * N) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    linarith
  set η : ℝ := 1 / (16 * N)
  set χ : ℝ := η - ρ
  have hχ_pos : 0 < χ := sub_pos.mpr hslack
  have h4η_eq : 4 * η = 1 / (4 * N) := by
    dsimp only [η]; field_simp [ne_of_gt hN]; ring
  obtain ⟨pick, hpick, hfirst, hphase⟩ := measurable_native_net_selector ρ L word cover
  let e (U : Matrix.unitaryGroup (Basis W) ℂ) :
      {A : CMatrix (Basis W) (Basis W) // IsEncoding A} := ⟨U.val, U.property.1⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk
  let choice : Matrix.unitaryGroup (Basis W) ℂ → Fin k := pick ∘ e
  have hc : Measurable choice := hpick.comp he
  let U_0 : Ω → Matrix.unitaryGroup (Basis W) ℂ :=
    fun ω => canonicalFullGramUnitaryGroup (F ω) (B ω) (hR ω) (hB ω)
  let D_x : Ω → Matrix.unitaryGroup (Basis W) ℂ :=
    nativeGramWordUnitary L word ∘ choice ∘ U_hat
  have hU0 : Measurable U_0 := canonicalFullGramUnitaryGroup_measurable F B hF hB_m hR hB
  have hDx : Measurable D_x :=
    (measurable_of_countable (nativeGramWordUnitary L word)).comp (hc.comp hUhat)
  have hquant : ∀ ω ∈ G, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(D_x ω).val - z • (U_0 ω).val‖ ≤ ρ + χ / 4 := by
    intro ω hω
    obtain ⟨z₁, hz₁, hnet⟩ := (hfirst (e (U_hat ω))).1
    obtain ⟨z₂, hz₂, hcal_ω⟩ := hcal ω hω
    refine ⟨z₁ * z₂, by rw [norm_mul, hz₁, hz₂, mul_one], ?_⟩
    have hsplit : (D_x ω).val - (z₁ * z₂) • (U_0 ω).val =
        ((D_x ω).val - z₁ • (U_hat ω).val) + z₁ • ((U_hat ω).val - z₂ • (U_0 ω).val) := by
      rw [smul_sub, smul_smul]; abel
    rw [hsplit]
    calc
      ‖((D_x ω).val - z₁ • (U_hat ω).val) + z₁ • ((U_hat ω).val - z₂ • (U_0 ω).val)‖
          ≤ ‖(D_x ω).val - z₁ • (U_hat ω).val‖ + ‖z₁ • ((U_hat ω).val - z₂ • (U_0 ω).val)‖ :=
        norm_add_le _ _
      _ = ‖nativeWordMatrix (word (choice (U_hat ω))) - z₁ • (U_hat ω).val‖ +
          ‖z₁‖ * ‖(U_hat ω).val - z₂ • (U_0 ω).val‖ := by
        rw [norm_smul]; rfl
      _ ≤ ρ + χ / 4 := by
        rw [hz₁, one_mul]
        exact add_le_add hnet.le hcal_ω
  have hdiamond : momentChannelDiamondDistance μ 2 U_0 D_x ≤ 4 * ρ + χ + 2 * p_cal := by
    apply csSup_le
    · refine ⟨_, 0,
        (0 : CMatrix (MomentIndex (Basis W) 2 × Fin 0) (MomentIndex (Basis W) 2 × Fin 0)),
        ?_, rfl⟩
      simp [traceNorm]
    · rintro d ⟨r, X, hX, rfl⟩
      let diff (ω : Ω) :
          CMatrix (MomentIndex (Basis W) 2 × Fin r) (MomentIndex (Basis W) 2 × Fin r) :=
        momentConjugation 2 (D_x ω) X - momentConjugation 2 (U_0 ω) X
      have hcont_mc : Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
          momentConjugation 2 U X) := by
        have hmu : Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
            (momentUnitary U 2).val) := by
          apply continuous_matrix; intro p q
          change Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
            U.val p.1 q.1 * (U.val p.2.1 q.2.1 * (1 : CMatrix PUnit PUnit) p.2.2 q.2.2))
          exact (continuous_subtype_val.matrix_elem p.1 q.1).mul
            ((continuous_subtype_val.matrix_elem p.2.1 q.2.1).mul continuous_const)
        have href : Continuous (fun U : Matrix.unitaryGroup (Basis W) ℂ =>
            (momentUnitary U 2).val ⊗ₖ (1 : CMatrix (Fin r) (Fin r))) := by
          apply continuous_matrix; intro p q
          exact (hmu.matrix_elem p.1 q.1).mul continuous_const
        exact (href.mul continuous_const).mul href.matrix_conjTranspose
      have hnorm_mc : ∀ U : Matrix.unitaryGroup (Basis W) ℂ, ‖momentConjugation 2 U X‖ ≤ ‖X‖ := by
        intro U
        let A : Matrix.unitaryGroup (MomentIndex (Basis W) 2 × Fin r) ℂ :=
          ⟨(momentUnitary U 2).val ⊗ₖ 1,
            Matrix.kronecker_mem_unitary (momentUnitary U 2).property
              (1 : Matrix.unitaryGroup (Fin r) ℂ).property⟩
        change ‖A.val * X * A.valᴴ‖ ≤ ‖X‖
        have hA := matrix_unitary_norm_le_one A
        calc
          ‖A.val * X * A.valᴴ‖ ≤ ‖A.val * X‖ * ‖A.valᴴ‖ := norm_mul_le _ _
          _ ≤ ‖A.val * X‖ := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_of_le_one_right (norm_nonneg _) hA
          _ ≤ ‖A.val‖ * ‖X‖ := norm_mul_le _ _
          _ ≤ ‖X‖ := mul_le_of_le_one_left (norm_nonneg _) hA
      have hDx_int : Integrable (fun ω => momentConjugation 2 (D_x ω) X) μ :=
        Integrable.of_bound (hcont_mc.measurable.comp hDx).aestronglyMeasurable ‖X‖
          (ae_of_all _ fun ω => hnorm_mc (D_x ω))
      have hU0_int : Integrable (fun ω => momentConjugation 2 (U_0 ω) X) μ :=
        Integrable.of_bound (hcont_mc.measurable.comp hU0).aestronglyMeasurable ‖X‖
          (ae_of_all _ fun ω => hnorm_mc (U_0 ω))
      have hdiff_int : Integrable diff μ := hDx_int.sub hU0_int
      have hmean : (∫ ω, diff ω ∂μ) =
          momentChannelAverage μ 2 D_x X - momentChannelAverage μ 2 U_0 X :=
        integral_sub hDx_int hU0_int
      rw [← hmean]
      obtain ⟨T, hT, ht⟩ := traceNorm_attained (∫ ω, diff ω ∂μ)
      rw [← ht]
      change tracePairReadoutLocal T (∫ ω, diff ω ∂μ) ≤ 4 * ρ + χ + 2 * p_cal
      rw [← (tracePairReadoutLocal T).integral_comp_comm hdiff_int]
      have hpoint : ∀ ω, tracePairReadoutLocal T (diff ω) ≤
          (4 * ρ + χ) + Gᶜ.indicator (fun _ => (2 : ℝ)) ω := by
        intro ω
        have hpair : tracePairReadoutLocal T (diff ω) ≤ traceNorm (diff ω) :=
          (trace_pair_le_traceNorm T (diff ω)).trans
            (mul_le_of_le_one_left (traceNorm_nonneg_all _) hT)
        by_cases hω : ω ∈ G
        · have hnot : ω ∉ Gᶜ := fun h => h hω
          rw [Set.indicator_of_notMem hnot, add_zero]
          obtain ⟨z, hz, hzη⟩ := hquant ω hω
          have hmc := momentConjugation_difference_bound 2 (U_0 ω) (D_x ω) X z hz hzη
          have h1 : min 2 (2 * (2 : ℕ) * (ρ + χ / 4)) * traceNorm X ≤ (4 * ρ + χ) * 1 := by
            have hmin : min 2 (2 * (2 : ℕ) * (ρ + χ / 4)) ≤ 4 * ρ + χ := by
              refine (min_le_right _ _).trans ?_
              push_cast; linarith
            exact mul_le_mul hmin hX (traceNorm_nonneg_all X) (by linarith)
          linarith
        · have hmem : ω ∈ Gᶜ := hω
          rw [Set.indicator_of_mem hmem]
          have hmc := momentConjugation_difference_bound 2 (U_0 ω) (D_x ω) X 1 (by simp)
            (le_refl ‖(D_x ω).val - (1 : ℂ) • (U_0 ω).val‖)
          have h2 : min 2 (2 * (2 : ℕ) * ‖(D_x ω).val - (1 : ℂ) • (U_0 ω).val‖) * traceNorm X ≤ 2 := by
            have hmin : min 2 (2 * (2 : ℕ) * ‖(D_x ω).val - (1 : ℂ) • (U_0 ω).val‖) ≤ 2 :=
              min_le_left _ _
            have := mul_le_mul hmin hX (traceNorm_nonneg_all X) (by norm_num)
            linarith
          linarith
      have hrhs_int : Integrable (fun ω => (4 * ρ + χ) + Gᶜ.indicator (fun _ => (2 : ℝ)) ω) μ :=
        (integrable_const _).add ((integrable_const (2 : ℝ)).indicator hG.compl)
      calc
        ∫ ω, tracePairReadoutLocal T (diff ω) ∂μ
            ≤ ∫ ω, ((4 * ρ + χ) + Gᶜ.indicator (fun _ => (2 : ℝ)) ω) ∂μ :=
          integral_mono ((tracePairReadoutLocal T).integrable_comp hdiff_int) hrhs_int hpoint
        _ = (∫ _ : Ω, (4 * ρ + χ) ∂μ) + ∫ ω, Gᶜ.indicator (fun _ => (2 : ℝ)) ω ∂μ :=
          integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hG.compl)
        _ = (4 * ρ + χ) + 2 * (μ Gᶜ).toReal := by
          rw [integral_const, integral_indicator_const _ hG.compl]
          simp [smul_eq_mul, mul_comm, Measure.real]
        _ ≤ 4 * ρ + χ + 2 * p_cal := by linarith
  refine ⟨choice, hc, fun U V z hz heq => hphase (e U) (e V) hz heq,
    fun _ => rfl, hdiamond, ?_, ?_⟩
  · intro hp0
    rw [hp0] at hdiamond
    have : 4 * ρ + χ < 4 * η := by dsimp only [χ]; linarith
    linarith
  · intro hp_le
    have : 4 * ρ + χ + 2 * p_cal ≤ 4 * η := by dsimp only [χ]; linarith
    linarith

/-! ### Canonical-to-Material Port Join Unitary -/

/-- Partial isometry `W = ∑_j |v_0⟩⟨V_j| ⊗ |some j⟩⟨none|` on `M × Option N` carrying the
orthonormal packet span `V` (with vacant material `none`) onto reset body `v_0` (with
occupied material `some j`). -/
def portJoinW {M N : Type*} [Fintype N]
    (V : CMatrix M N) (v_0 : M → ℂ) : CMatrix (M × Option N) (M × Option N) :=
  fun p q =>
    match p.2, q.2 with
    | some j, none => v_0 p.1 * star (V q.1 j)
    | _, _ => 0

/-- Self-adjoint generator `h = W + Wᴴ` of the canonical-to-material port join. -/
def portJoinGen {M N : Type*} [Fintype N]
    (V : CMatrix M N) (v_0 : M → ℂ) : CMatrix (M × Option N) (M × Option N) :=
  portJoinW V v_0 + (portJoinW V v_0)ᴴ

/-- Exact unitary flow `U_port(θ) = exp(-i θ h) = (1 - P_in - P_out) + cos θ (P_in + P_out) - i sin θ h`. -/
def portJoinFlow {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (V : CMatrix M N) (v_0 : M → ℂ) (θ : ℝ) : CMatrix (M × Option N) (M × Option N) :=
  let W := portJoinW V v_0
  let P_tot := Wᴴ * W + W * Wᴴ
  (1 - P_tot) + ((Real.cos θ : ℝ) : ℂ) • P_tot - (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • (W + Wᴴ)

/-- Canonical-to-material port join theorem:
for ANY finite body dimension `M`, logical dimension `N`, orthonormal packet frame
`V : CMatrix M N` (`Vᴴ V = 1`), and unit reset vector `v_0 : M → ℂ` (`∑ m, ‖v_0 m‖² = 1`,
with NO requirement that `v_0` be orthogonal to `V`!):
1. Exact partial-isometry & occupancy-orthogonality algebra: `W² = 0`, `P_in² = P_in`,
   `P_out² = P_out`, `P_in P_out = 0`, `hᴴ = h`, `h² = P_in + P_out`, `h³ = h`;
2. Exact unitary ODE flow `U_port θ`: `U_port 0 = 1`, `HasDerivAt (U_port · p q) ((-I • (h * U_port θ)) p q) θ`,
   and `(U_port θ)ᴴ * U_port θ = 1`;
3. Exact `θ = π / 2` transfer: for EVERY logical vector `ψ : N → ℂ`,
   `U_port (π / 2) *ᵥ (V ψ ⊗ |vac⟩) = (-I) • (v_0 ⊗ J ψ)`;
4. Exact body-trace identity channel with arbitrary untouched reference `Ref`: tracing out
   `M` from `(U_port (π / 2) ⊗ 1_Ref) (ρ_encoded) (U_port (π / 2) ⊗ 1_Ref)ᴴ` returns the exact
   embedded input density on `(Option N) × Ref` with body reset `|v_0⟩⟨v_0|` independent of input;
5. Smooth pulse area: for every `T > 0`, `∫ t in (0 : ℝ)..T, (π / T) * (sin (π t / T))² = π / 2`. -/
theorem canonical_to_material_port_join_unitary
    {M N Ref : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [Fintype Ref] [DecidableEq Ref]
    (V : CMatrix M N) (v_0 : M → ℂ)
    (hV : Vᴴ * V = 1)
    (hv0 : ∑ m : M, v_0 m * star (v_0 m) = 1) :
    let W := portJoinW V v_0
    let P_in := Wᴴ * W
    let P_out := W * Wᴴ
    let h := portJoinGen V v_0
    (W * W = 0 ∧ P_in * P_in = P_in ∧ P_out * P_out = P_out ∧ P_in * P_out = 0 ∧
      hᴴ = h ∧ h * h = P_in + P_out ∧ h * h * h = h) ∧
    (portJoinFlow V v_0 0 = 1 ∧
      (∀ θ p q, HasDerivAt (fun t => portJoinFlow V v_0 t p q)
        (((-Complex.I) • (h * portJoinFlow V v_0 θ)) p q) θ) ∧
      (∀ θ, (portJoinFlow V v_0 θ)ᴴ * portJoinFlow V v_0 θ = 1)) ∧
    (∀ ψ : N → ℂ,
      let inVec : M × Option N → ℂ := fun p => if p.2 = none then (V *ᵥ ψ) p.1 else 0
      let outVec : M × Option N → ℂ := fun p =>
        match p.2 with | none => 0 | some j => (-Complex.I) * (v_0 p.1 * ψ j)
      portJoinFlow V v_0 (Real.pi / 2) *ᵥ inVec = outVec) ∧
    (∀ (ρ_in : CMatrix (N × Ref) (N × Ref)),
      let enc : CMatrix ((M × Option N) × Ref) (N × Ref) :=
        fun p q => if p.1.2 = none ∧ p.2 = q.2 then V p.1.1 q.1 else 0
      let ρ_out : CMatrix ((M × Option N) × Ref) ((M × Option N) × Ref) :=
        (portJoinFlow V v_0 (Real.pi / 2) ⊗ₖ (1 : CMatrix Ref Ref)) *
          (enc * ρ_in * encᴴ) *
        (portJoinFlow V v_0 (Real.pi / 2) ⊗ₖ (1 : CMatrix Ref Ref))ᴴ
      ∀ (o1 o2 : Option N) (r1 r2 : Ref),
        (∑ m : M, ρ_out ((m, o1), r1) ((m, o2), r2)) =
          match o1, o2 with
          | some j1, some j2 => ρ_in (j1, r1) (j2, r2)
          | _, _ => 0) ∧
    (∀ T : ℝ, 0 < T →
      (∫ t in (0 : ℝ)..T, (Real.pi / T) * (Real.sin (Real.pi * t / T)) ^ 2) = Real.pi / 2) := by
  dsimp only
  set W := portJoinW V v_0
  set P_in := Wᴴ * W
  set P_out := W * Wᴴ
  set h := portJoinGen V v_0
  have hW_sq : W * W = 0 := by
    ext ⟨m1, o1⟩ ⟨m2, o2⟩
    simp only [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => ?_
    cases o <;> cases o1 <;> cases o2 <;> simp [W, portJoinW]
  have hPin_entry : ∀ (m1 m2 : M) (o1 o2 : Option N),
      P_in (m1, o1) (m2, o2) =
        match o1, o2 with
        | none, none => (V * Vᴴ) m1 m2
        | _, _ => 0 := by
    intro m1 m2 o1 o2
    simp only [P_in, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    cases o1 <;> cases o2
    · calc
        ∑ m : M, ∑ o : Option N, star (W (m, o) (m1, none)) * W (m, o) (m2, none)
            = ∑ m : M, ∑ j : N, star (v_0 m * star (V m1 j)) * (v_0 m * star (V m2 j)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fintype.sum_option]
          simp [W, portJoinW]
        _ = ∑ j : N, (∑ m : M, v_0 m * star (v_0 m)) * (V m1 j * star (V m2 j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by simp only [star_mul, star_star]; ring
        _ = (V * Vᴴ) m1 m2 := by
          simp only [hv0, one_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
  have hPout_entry : ∀ (m1 m2 : M) (o1 o2 : Option N),
      P_out (m1, o1) (m2, o2) =
        match o1, o2 with
        | some j1, some j2 => if j1 = j2 then v_0 m1 * star (v_0 m2) else 0
        | _, _ => 0 := by
    intro m1 m2 o1 o2
    simp only [P_out, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    cases o1 <;> cases o2
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · rename_i j1 j2
      calc
        ∑ m : M, ∑ o : Option N, W (m1, some j1) (m, o) * star (W (m2, some j2) (m, o))
            = ∑ m : M, (v_0 m1 * star (V m j1)) * star (v_0 m2 * star (V m j2)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Fintype.sum_option]
          simp [W, portJoinW]
        _ = (v_0 m1 * star (v_0 m2)) * (∑ m : M, star (V m j1) * V m j2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by simp only [star_mul, star_star]; ring
        _ = if j1 = j2 then v_0 m1 * star (v_0 m2) else 0 := by
          have hj := congrFun (congrFun hV j1) j2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hj
          rw [hj]; split_ifs <;> ring
  have hPin_sq : P_in * P_in = P_in := by
    ext ⟨m1, o1⟩ ⟨m2, o2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hPin_entry]
    cases o1 <;> cases o2
    · simp_rw [Fintype.sum_option]
      simp only [Finset.sum_const_zero, add_zero, mul_zero]
      have hVV : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
        calc
          (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
      exact congrFun (congrFun hVV m1) m2
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp
  have hPout_sq : P_out * P_out = P_out := by
    ext ⟨m1, o1⟩ ⟨m2, o2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hPout_entry]
    cases o1 <;> cases o2
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp
    · rename_i j1 j2
      simp_rw [Fintype.sum_option]
      simp only [mul_zero, zero_add]
      by_cases h12 : j1 = j2
      · subst h12
        rw [if_pos rfl]
        calc
          ∑ m : M, ∑ j : N, (if j1 = j then v_0 m1 * star (v_0 m) else 0) *
              (if j = j1 then v_0 m * star (v_0 m2) else 0)
              = ∑ m : M, (v_0 m1 * star (v_0 m)) * (v_0 m * star (v_0 m2)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_eq_single j1]
            · simp
            · intro j _ hj; simp [hj]
            · intro h1; exact absurd (Finset.mem_univ j1) h1
          _ = (v_0 m1 * star (v_0 m2)) * (∑ m : M, v_0 m * star (v_0 m)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = v_0 m1 * star (v_0 m2) := by rw [hv0, mul_one]
      · rw [if_neg h12]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j1 = j
        · subst hj; simp [h12]
        · simp [hj]
  have hPin_Pout : P_in * P_out = 0 := by
    ext ⟨m1, o1⟩ ⟨m2, o2⟩
    simp only [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type, hPin_entry, hPout_entry]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by
      cases o <;> cases o1 <;> cases o2 <;> simp
  have hPout_Pin : P_out * P_in = 0 := by
    have h1 := congrArg Matrix.conjTranspose hPin_Pout
    have hPin_h : P_inᴴ = P_in := by
      dsimp only [P_in]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hPout_h : P_outᴴ = P_out := by
      dsimp only [P_out]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, hPin_h, hPout_h] using h1
  have hW_adj_sq : Wᴴ * Wᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW_sq
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] using this
  have hW_Pin : W * P_in = W := by
    ext ⟨m1, o1⟩ ⟨m2, o2⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hPin_entry]
    cases o1 <;> cases o2
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
    · rename_i j1
      simp_rw [Fintype.sum_option]
      simp only [W, portJoinW, mul_zero, Finset.sum_const_zero, add_zero]
      calc
        ∑ m : M, (v_0 m1 * star (V m j1)) * (V * Vᴴ) m m2
            = v_0 m1 * ∑ m : M, star (V m j1) * ∑ j : N, V m j * star (V m2 j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]; ring
        _ = v_0 m1 * ∑ j : N, (∑ m : M, star (V m j1) * V m j) * star (V m2 j) := by
          congr 1
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
        _ = v_0 m1 * star (V m2 j1) := by
          congr 1
          rw [Finset.sum_eq_single j1]
          · have hj := congrFun (congrFun hV j1) j1
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hj
            rw [hj, one_mul]
          · intro j _ hjne
            have hj := congrFun (congrFun hV j1) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
              if_neg (Ne.symm hjne)] at hj
            rw [hj, zero_mul]
          · intro h1; exact absurd (Finset.mem_univ j1) h1
    · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun o _ => by cases o <;> simp [W, portJoinW]
  have hPout_W : P_out * W = W := by
    simpa only [P_out, P_in, Matrix.mul_assoc] using hW_Pin
  have hPin_W : P_in * W = 0 := by
    dsimp only [P_in]; rw [Matrix.mul_assoc, hW_sq, Matrix.mul_zero]
  have hW_Pout : W * P_out = 0 := by
    dsimp only [P_out]; rw [← Matrix.mul_assoc, hW_sq, Matrix.zero_mul]
  have hh_herm : hᴴ = h := by
    dsimp only [h, portJoinGen]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have hh_sq : h * h = P_in + P_out := by
    dsimp only [h, portJoinGen]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hW_sq, hW_adj_sq, zero_add, add_zero, add_comm]
  have hh_cu : h * h * h = h := by
    rw [hh_sq]
    dsimp only [h, portJoinGen]
    have hWh_Pout : Wᴴ * P_out = Wᴴ := by
      have := congrArg Matrix.conjTranspose hPout_W
      have hPout_h : P_outᴴ = P_out := by
        dsimp only [P_out]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simpa only [Matrix.conjTranspose_mul, hPout_h] using this
    have hPout_Wh : P_out * Wᴴ = 0 := by
      dsimp only [P_out]; rw [Matrix.mul_assoc, hW_adj_sq, Matrix.mul_zero]
    have hPin_Wh : P_in * Wᴴ = Wᴴ := by
      have := congrArg Matrix.conjTranspose hW_Pin
      have hPin_h : P_inᴴ = P_in := by
        dsimp only [P_in]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simpa only [Matrix.conjTranspose_mul, hPin_h] using this
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPin_W, hPin_Wh, hPout_W, hPout_Wh,
      zero_add, add_zero, add_comm]
  set P_tot := P_in + P_out
  have hPtot_sq : P_tot * P_tot = P_tot := by
    dsimp only [P_tot]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hPin_sq, hPin_Pout, hPout_Pin, hPout_sq,
      add_zero, zero_add]
  have hPtot_herm : P_totᴴ = P_tot := by
    dsimp only [P_tot, P_in, P_out]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hh_Ptot : h * P_tot = h := by rw [← hh_sq, ← Matrix.mul_assoc, hh_cu]
  have hPtot_h : P_tot * h = h := by rw [← hh_sq, hh_cu]
  have hflow_eq : ∀ θ : ℝ, portJoinFlow V v_0 θ =
      (1 - P_tot) + ((Real.cos θ : ℝ) : ℂ) • P_tot - (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • h :=
    fun _ => rfl
  have hpi2_act : ∀ ψ : N → ℂ,
      portJoinFlow V v_0 (Real.pi / 2) *ᵥ
        (fun p : M × Option N => if p.2 = none then (V *ᵥ ψ) p.1 else 0) =
      fun p : M × Option N => match p.2 with
        | none => 0
        | some j => (-Complex.I) * (v_0 p.1 * ψ j) := by
    intro ψ
    have hflow_pi2 : portJoinFlow V v_0 (Real.pi / 2) = (1 - P_tot) - Complex.I • h := by
      rw [hflow_eq (Real.pi / 2)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    rw [hflow_pi2]
    ext ⟨m, o⟩
    let v : M × Option N → ℂ := fun p => if p.2 = none then (V *ᵥ ψ) p.1 else 0
    have hsplit : ((1 - P_tot - Complex.I • h) *ᵥ v) (m, o) =
        (v (m, o) - (P_tot *ᵥ v) (m, o)) - Complex.I * (h *ᵥ v) (m, o) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
    change ((1 - P_tot - Complex.I • h) *ᵥ v) (m, o) = _
    rw [hsplit]
    cases o
    · have hPtot_in : (P_tot *ᵥ v) (m, none) = (V *ᵥ ψ) m := by
        dsimp only [P_tot]
        rw [Matrix.add_mulVec, Pi.add_apply]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hPin_entry, hPout_entry]
        have hzero : (∑ m' : M, ∑ o' : Option N,
            (match (none : Option N), o' with
             | some j1, some j2 => if j1 = j2 then v_0 m * star (v_0 m') else 0
             | _, _ => 0) * v (m', o')) = 0 :=
          Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => by cases o' <;> simp
        rw [hzero, add_zero]
        simp_rw [Fintype.sum_option]
        simp only [v, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
        have hVVV : (V * Vᴴ) * V = V := by rw [Matrix.mul_assoc, hV, Matrix.mul_one]
        have h2 : ((V * Vᴴ) *ᵥ (V *ᵥ ψ)) m = (V *ᵥ ψ) m := by rw [Matrix.mulVec_mulVec, hVVV]
        simpa only [Matrix.mulVec, dotProduct] using h2
      have hh_in : (h *ᵥ v) (m, none) = 0 := by
        dsimp only [h, portJoinGen]
        rw [Matrix.add_mulVec, Pi.add_apply]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        have h1 : (∑ m' : M, ∑ o' : Option N, W (m, none) (m', o') * v (m', o')) = 0 :=
          Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => by cases o' <;> simp [W, portJoinW]
        have h2 : (∑ m' : M, ∑ o' : Option N, Wᴴ (m, none) (m', o') * v (m', o')) = 0 :=
          Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => by
            cases o' <;> simp [W, portJoinW, v, Matrix.conjTranspose_apply]
        rw [h1, h2, add_zero]
      rw [hPtot_in, hh_in]
      simp [v]
    · rename_i j
      have hPtot_in : (P_tot *ᵥ v) (m, some j) = 0 := by
        dsimp only [P_tot]
        rw [Matrix.add_mulVec, Pi.add_apply]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hPin_entry, hPout_entry]
        have h1 : (∑ m' : M, ∑ o' : Option N,
            (match (some j : Option N), o' with
             | none, none => (V * Vᴴ) m m'
             | _, _ => 0) * v (m', o')) = 0 :=
          Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => by cases o' <;> simp
        have h2 : (∑ m' : M, ∑ o' : Option N,
            (match (some j : Option N), o' with
             | some j1, some j2 => if j1 = j2 then v_0 m * star (v_0 m') else 0
             | _, _ => 0) * v (m', o')) = 0 :=
          Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => by cases o' <;> simp [v]
        rw [h1, h2, add_zero]
      have hh_in : (h *ᵥ v) (m, some j) = v_0 m * ψ j := by
        dsimp only [h, portJoinGen]
        rw [Matrix.add_mulVec, Pi.add_apply]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        have h2 : (∑ m' : M, ∑ o' : Option N, Wᴴ (m, some j) (m', o') * v (m', o')) = 0 :=
          Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun o' _ => by
            cases o' <;> simp [W, portJoinW, Matrix.conjTranspose_apply]
        rw [h2, add_zero]
        simp_rw [Fintype.sum_option]
        simp only [portJoinW, v, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
        calc
          ∑ m' : M, v_0 m * star (V m' j) * (V *ᵥ ψ) m'
              = v_0 m * ∑ m' : M, star (V m' j) * (V *ᵥ ψ) m' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
          _ = v_0 m * ((Vᴴ *ᵥ (V *ᵥ ψ)) j) := rfl
          _ = v_0 m * ψ j := by
            rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      rw [hPtot_in, hh_in]
      simp [v]
  refine ⟨⟨hW_sq, hPin_sq, hPout_sq, hPin_Pout, hh_herm, hh_sq, hh_cu⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [hflow_eq 0]; simp [Real.cos_zero, Real.sin_zero]
    · intro θ p q
      have hflow_entry : ∀ t : ℝ, portJoinFlow V v_0 t p q =
          (1 - P_tot) p q + (Real.cos t : ℂ) * P_tot p q - (Complex.I * (Real.sin t : ℂ)) * h p q := by
        intro t
        rw [hflow_eq t]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hderiv_entry : HasDerivAt (fun t : ℝ => portJoinFlow V v_0 t p q)
          (0 + (-(Real.sin θ : ℂ)) * P_tot p q - (Complex.I * (Real.cos θ : ℂ)) * h p q) θ := by
        simp_rw [hflow_entry]
        have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
          have := (Real.hasDerivAt_cos θ).ofReal_comp
          simpa only [Complex.ofReal_neg] using this
        have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
          (Real.hasDerivAt_sin θ).ofReal_comp
        exact ((hasDerivAt_const θ _).add (hcos.mul_const _)).sub
          ((hsin.const_mul Complex.I).mul_const _)
      have hrhs_eq :
          ((-Complex.I) • (h * portJoinFlow V v_0 θ)) p q =
            0 + (-(Real.sin θ : ℂ)) * P_tot p q - (Complex.I * (Real.cos θ : ℂ)) * h p q := by
        have hmul : h * portJoinFlow V v_0 θ =
            ((Real.cos θ : ℝ) : ℂ) • h - (Complex.I * ((Real.sin θ : ℝ) : ℂ)) • P_tot := by
          rw [hflow_eq θ, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
            Matrix.mul_smul, Matrix.mul_smul, hh_Ptot, sub_self, zero_add, hh_sq]
        rw [hmul]
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination ((Real.sin θ : ℂ) * P_tot p q) * hI2
      rw [hrhs_eq]
      exact hderiv_entry
    · intro θ
      rw [hflow_eq θ]
      set c : ℂ := (Real.cos θ : ℂ)
      set s : ℂ := (Real.sin θ : ℂ)
      set Q := 1 - P_tot
      have hch : star c = c := Complex.conj_ofReal _
      have hsh : star s = s := Complex.conj_ofReal _
      have hQ_sq : Q * Q = Q := by
        dsimp only [Q]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hPtot_sq]
        abel
      have hQ_P : Q * P_tot = 0 := by
        dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hPtot_sq, sub_self]
      have hP_Q : P_tot * Q = 0 := by
        dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hPtot_sq, sub_self]
      have hQ_h : Q * h = 0 := by
        dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hPtot_h, sub_self]
      have hh_Q : h * Q = 0 := by
        dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hh_Ptot, sub_self]
      have hIs_star : star (Complex.I * s) = -(Complex.I * s) := by
        rw [star_mul, hsh, Complex.star_def, Complex.conj_I]; ring
      have hconj : (Q + c • P_tot - (Complex.I * s) • h)ᴴ =
          Q + c • P_tot + (Complex.I * s) • h := by
        dsimp only [Q]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, hPtot_herm, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hPtot_herm, hh_herm, hch, hIs_star, neg_smul, sub_neg_eq_add]
      rw [hconj]
      have hexpand :
          (Q + c • P_tot + (Complex.I * s) • h) * (Q + c • P_tot - (Complex.I * s) • h) =
          Q + (c * c - (Complex.I * s) * (Complex.I * s)) • P_tot := by
        have h1 : Q * (Q + c • P_tot - (Complex.I * s) • h) = Q := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            hQ_sq, hQ_P, hQ_h, smul_zero, smul_zero, add_zero, sub_zero]
        have h2 : P_tot * (Q + c • P_tot - (Complex.I * s) • h) = c • P_tot - (Complex.I * s) • h := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            hP_Q, hPtot_sq, hPtot_h, zero_add]
        have h3 : h * (Q + c • P_tot - (Complex.I * s) • h) = c • h - (Complex.I * s) • P_tot := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            hh_Q, hh_Ptot, hh_sq, zero_add]
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h1, h2, h3]
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hexpand]
      have hcs2 : c * c - (Complex.I * s) * (Complex.I * s) = 1 := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        have htrigC : c ^ 2 + s ^ 2 = 1 := by
          dsimp only [c, s]; rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, htrig]
          norm_num
        linear_combination htrigC - s ^ 2 * hI2
      rw [hcs2, one_smul]
      dsimp only [Q]
      exact sub_add_cancel 1 P_tot
  · exact hpi2_act
  · intro ρ_in
    let enc : CMatrix ((M × Option N) × Ref) (N × Ref) :=
      fun p q => if p.1.2 = none ∧ p.2 = q.2 then V p.1.1 q.1 else 0
    let U_full := portJoinFlow V v_0 (Real.pi / 2) ⊗ₖ (1 : CMatrix Ref Ref)
    have hUenc : ∀ (m : M) (o : Option N) (r' : Ref) (j : N) (r : Ref),
        (U_full * enc) ((m, o), r') (j, r) =
          match o with
          | none => 0
          | some j' => if j' = j ∧ r' = r then (-Complex.I) * v_0 m else 0 := by
      intro m o r' j r
      have hcol : ∀ (m' : M) (o' : Option N) (r'' : Ref),
          enc ((m', o'), r'') (j, r) =
            (if o' = none then (V *ᵥ Pi.single j (1 : ℂ)) m' else 0) * (if r'' = r then 1 else 0) := by
        intro m' o' r''
        simp only [enc, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases ho : o' = none <;> by_cases hr : r'' = r <;> simp [ho, hr]
      have h1 : (U_full * enc) ((m, o), r') (j, r) =
          (portJoinFlow V v_0 (Real.pi / 2) *ᵥ
            (fun p : M × Option N => if p.2 = none then (V *ᵥ Pi.single j (1 : ℂ)) p.1 else 0))
            (m, o) * (if r' = r then 1 else 0) := by
        simp only [U_full, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type, hcol]
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hr : r' = r
        · subst hr
          simp only [↓reduceIte, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_option]
          simp
        · simp [hr]
      rw [h1, hpi2_act (Pi.single j (1 : ℂ))]
      cases o with
      | none => simp
      | some j' =>
        simp only [Pi.single_apply]
        by_cases hj : j' = j <;> by_cases hr : r' = r <;> simp [hj, hr]
    intro o1 o2 r1 r2
    have hassoc : U_full * (enc * ρ_in * encᴴ) * U_fullᴴ =
        (U_full * enc) * ρ_in * (U_full * enc)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    change ∑ m : M, (U_full * (enc * ρ_in * encᴴ) * U_fullᴴ) ((m, o1), r1) ((m, o2), r2) = _
    rw [hassoc]
    cases o1 <;> cases o2
    · refine Finset.sum_eq_zero fun m _ => by simp [Matrix.mul_apply, hUenc]
    · refine Finset.sum_eq_zero fun m _ => by simp [Matrix.mul_apply, hUenc]
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [Matrix.conjTranspose_apply, hUenc]
      simp
    · rename_i j1 j2
      calc
        ∑ m : M, ((U_full * enc) * ρ_in * (U_full * enc)ᴴ) ((m, some j1), r1) ((m, some j2), r2)
            = ∑ m : M, ((-Complex.I) * v_0 m) * ρ_in (j1, r1) (j2, r2) *
                star ((-Complex.I) * v_0 m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hUenc]
          rw [Finset.sum_eq_single j2]
          · rw [Finset.sum_eq_single r2]
            · rw [Finset.sum_eq_single j1]
              · rw [Finset.sum_eq_single r1]
                · simp
                · intro r _ hr; simp [Ne.symm hr]
                · intro h; exact absurd (Finset.mem_univ r1) h
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact absurd (Finset.mem_univ j1) h
            · intro r _ hr; simp [Ne.symm hr]
            · intro h; exact absurd (Finset.mem_univ r2) h
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ j2) h
        _ = (∑ m : M, v_0 m * star (v_0 m)) * ρ_in (j1, r1) (j2, r2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hI : (-Complex.I) * star (-Complex.I) = 1 := by
            rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_mul, Complex.I_mul_I, neg_neg]
          simp only [star_mul]
          linear_combination v_0 m * star (v_0 m) * ρ_in (j1, r1) (j2, r2) * hI
        _ = ρ_in (j1, r1) (j2, r2) := by rw [hv0, one_mul]
  · intro T hT
    let P (t : ℝ) : ℝ := Real.pi * t / (2 * T) - Real.sin (2 * Real.pi * t / T) / 4
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt P ((Real.pi / T) * (Real.sin (Real.pi * t / T)) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s => Real.pi * s / (2 * T)) (Real.pi / (2 * T)) t := by
        simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * T)
      have h2 : HasDerivAt (fun s => Real.sin (2 * Real.pi * s / T) / 4)
          (Real.cos (2 * Real.pi * t / T) * (2 * Real.pi / T) / 4) t := by
        have hin : HasDerivAt (fun s => 2 * Real.pi * s / T) (2 * Real.pi / T) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).div_const T
        exact ((Real.hasDerivAt_sin _).comp t hin).div_const 4
      convert h1.sub h2 using 1
      have hcos2 : Real.cos (2 * Real.pi * t / T) = 1 - 2 * (Real.sin (Real.pi * t / T)) ^ 2 := by
        rw [show 2 * Real.pi * t / T = 2 * (Real.pi * t / T) by ring, Real.cos_two_mul']
        linarith [Real.cos_sq_add_sin_sq (Real.pi * t / T)]
      rw [hcos2]
      field_simp [ne_of_gt hT]
      ring
    have hcont : Continuous (fun t => (Real.pi / T) * (Real.sin (Real.pi * t / T)) ^ 2) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.continuousOn.intervalIntegrable]
    dsimp only [P]
    have hT0 : T ≠ 0 := ne_of_gt hT
    have hsin2pi : Real.sin (2 * Real.pi * T / T) = 0 := by
      rw [mul_div_cancel_right₀ _ hT0, Real.sin_two_pi]
    rw [hsin2pi]
    simp only [mul_zero, zero_div, Real.sin_zero, sub_zero]
    field_simp [hT0]

private theorem frob_sq_mul_left
    {K : Type*} [Fintype K] [DecidableEq K] (A B : CMatrix K K) :
    (∑ i, ∑ j, ‖(A * B) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have hcol : ∀ j : K, (∑ i : K, ‖(A * B) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * (∑ i : K, ‖B i j‖ ^ 2) := by
    intro j
    let x : EuclideanSpace ℂ K := WithLp.toLp 2 (fun i => B i j)
    have hAx : Matrix.toEuclideanCLM (𝕜 := ℂ) A x = WithLp.toLp 2 (fun i => (A * B) i j) := by
      ext i
      change (A *ᵥ (fun k => B k j)) i = (A * B) i j
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ≤ ‖A‖ * ‖x‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ x
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hAx, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [x] using hsq
  calc
    ∑ i : K, ∑ j : K, ‖(A * B) i j‖ ^ 2
        = ∑ j : K, ∑ i : K, ‖(A * B) i j‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : K, ‖A‖ ^ 2 * ∑ i : K, ‖B i j‖ ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = ‖A‖ ^ 2 * ∑ j : K, ∑ i : K, ‖B i j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = ‖A‖ ^ 2 * ∑ i : K, ∑ j : K, ‖B i j‖ ^ 2 := by rw [Finset.sum_comm]

private theorem frob_sq_mul_right
    {K : Type*} [Fintype K] [DecidableEq K] (B A : CMatrix K K) :
    (∑ i, ∑ j, ‖(B * A) i j‖ ^ 2) ≤ ‖A‖ ^ 2 * (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  have htr : ∀ M : CMatrix K K, (∑ i, ∑ j, ‖Mᴴ i j‖ ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    intro M
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp [Matrix.conjTranspose_apply]
  have h1 := frob_sq_mul_left Aᴴ Bᴴ
  rw [← Matrix.conjTranspose_mul, htr, htr, Matrix.l2_opNorm_conjTranspose] at h1
  exact h1

/-- Auxiliary Hilbert–Schmidt norm bound for two-copy unitary conjugation difference:
if `‖U - z • U_h‖ ≤ δ` (`‖z‖ = 1`), then for EVERY `v : HS.HermitianSpace (I × I)`:
`‖twoCopyAction U hU v - twoCopyAction U_h hUh v‖ ≤ 4 δ ‖v‖`. -/
private theorem twoCopyAction_hs_perturbation
    {I : Type*} [Fintype I] [DecidableEq I]
    (U U_h : CMatrix I I) (hU : IsEncoding U) (hUh : IsEncoding U_h)
    (z : ℂ) (hz : ‖z‖ = 1) (δ : ℝ) (hδ : ‖U - z • U_h‖ ≤ δ)
    (v : HS.HermitianSpace (I × I)) :
    ‖twoCopyAction U hU v - twoCopyAction U_h hUh v‖ ≤ 4 * δ * ‖v‖ := by
  let Uu : Matrix.unitaryGroup I ℂ := ⟨U, Matrix.mem_unitaryGroup_iff'.mpr hU⟩
  have hzm : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hphase : twoCopyAction U_h hUh v =
      twoCopyAction (z • U_h) (by
        rw [IsEncoding, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_comm (star z) z, hzm, one_smul]; exact hUh) v := by
    apply HS.toMatrix_injective
    simp only [toMatrix_twoCopyAction, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hcoeff : star z * star z * (z * z) = 1 := by
      calc star z * star z * (z * z) = (z * star z) * (z * star z) := by ring
      _ = 1 := by rw [hzm, mul_one]
    rw [hcoeff, one_smul]
  have hhs_frob : ∀ (w : HS.HermitianSpace (I × I)),
      ‖w‖ ^ 2 = ∑ i, ∑ j, ‖HS.toMatrix w i j‖ ^ 2 := by
    intro w
    rw [← real_inner_self_eq_norm_sq, HS.inner_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : HS.toMatrix w j i = star (HS.toMatrix w i j) := by
      have := congrFun (congrFun (HS.toMatrix_hermitian w) j) i
      simpa only [Matrix.conjTranspose_apply] using this.symm
    rw [hsym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  set P := z • U_h
  let hP_unit : Matrix.unitaryGroup I ℂ := ⟨P, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (z • U_h)ᴴ * (z • U_h) = 1
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star z) z, hzm, one_smul]; exact hUh⟩
  have hU_le1 : ‖U‖ ≤ 1 := matrix_unitary_norm_le_one Uu
  have hP_le1 : ‖P‖ ≤ 1 := matrix_unitary_norm_le_one hP_unit
  have hU_op : ‖U ⊗ₖ U‖ ≤ 1 :=
    (matrix_kronecker_opNorm_le U U).trans (by nlinarith [norm_nonneg U])
  have hP_op : ‖P ⊗ₖ P‖ ≤ 1 :=
    (matrix_kronecker_opNorm_le P P).trans (by nlinarith [norm_nonneg P])
  have hdiff_op : ‖U ⊗ₖ U - P ⊗ₖ P‖ ≤ 2 * δ := by
    have heq : U ⊗ₖ U - P ⊗ₖ P = (U - P) ⊗ₖ U + P ⊗ₖ (U - P) := by
      ext i j; simp only [Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.sub_apply]; ring
    rw [heq]
    have h1 : ‖(U - P) ⊗ₖ U‖ ≤ δ :=
      (matrix_kronecker_opNorm_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hU_le1).trans hδ)
    have h2 : ‖P ⊗ₖ (U - P)‖ ≤ δ :=
      (matrix_kronecker_opNorm_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hP_le1).trans hδ)
    exact (norm_add_le _ _).trans (by linarith)
  have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans hδ
  set A := U ⊗ₖ U
  set B := P ⊗ₖ P
  set X := HS.toMatrix v
  have hM_eq : HS.toMatrix (twoCopyAction U hU v - twoCopyAction U_h hUh v) =
      (A - B) * X * Aᴴ + B * X * (A - B)ᴴ := by
    have hAh : Aᴴ = Uᴴ ⊗ₖ Uᴴ := Matrix.conjTranspose_kronecker U U
    have hBh : Bᴴ = Pᴴ ⊗ₖ Pᴴ := Matrix.conjTranspose_kronecker P P
    calc
      HS.toMatrix (twoCopyAction U hU v - twoCopyAction U_h hUh v)
          = A * X * Aᴴ - B * X * Bᴴ := by
        rw [toMatrix_sub, hphase, toMatrix_twoCopyAction, toMatrix_twoCopyAction, hAh, hBh]
      _ = (A - B) * X * Aᴴ + B * X * (A - B)ᴴ := by
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
        abel
  have hM1_sq : (∑ i, ∑ j, ‖((A - B) * X * Aᴴ) i j‖ ^ 2) ≤ (2 * δ * ‖v‖) ^ 2 := by
    have h1 := frob_sq_mul_right ((A - B) * X) Aᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h1
    have h2 := frob_sq_mul_left (A - B) X
    rw [← hhs_frob v] at h2
    have hA2 : ‖A‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg A, hU_op]
    have hd2 : ‖A - B‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_op 2
    calc
      ∑ i, ∑ j, ‖((A - B) * X * Aᴴ) i j‖ ^ 2
          ≤ ‖A‖ ^ 2 * (∑ i, ∑ j, ‖((A - B) * X) i j‖ ^ 2) := h1
      _ ≤ 1 * (∑ i, ∑ j, ‖((A - B) * X) i j‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hA2 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = ∑ i, ∑ j, ‖((A - B) * X) i j‖ ^ 2 := one_mul _
      _ ≤ ‖A - B‖ ^ 2 * ‖v‖ ^ 2 := h2
      _ ≤ (2 * δ) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
      _ = (2 * δ * ‖v‖) ^ 2 := by ring
  have hM2_sq : (∑ i, ∑ j, ‖(B * X * (A - B)ᴴ) i j‖ ^ 2) ≤ (2 * δ * ‖v‖) ^ 2 := by
    have h1 := frob_sq_mul_right (B * X) (A - B)ᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at h1
    have h2 := frob_sq_mul_left B X
    rw [← hhs_frob v] at h2
    have hB2 : ‖B‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg B, hP_op]
    have hd2 : ‖A - B‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_op 2
    calc
      ∑ i, ∑ j, ‖(B * X * (A - B)ᴴ) i j‖ ^ 2
          ≤ ‖A - B‖ ^ 2 * (∑ i, ∑ j, ‖(B * X) i j‖ ^ 2) := h1
      _ ≤ ‖A - B‖ ^ 2 * (‖B‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ (2 * δ) ^ 2 * (1 * ‖v‖ ^ 2) := by gcongr
      _ = (2 * δ * ‖v‖) ^ 2 := by ring
  let toE (M : CMatrix (I × I) (I × I)) : EuclideanSpace ℂ ((I × I) × (I × I)) :=
    WithLp.toLp 2 (fun p => M p.1 p.2)
  have hE_norm : ∀ M, ‖toE M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
    intro M; rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have h2dv_nn : 0 ≤ 2 * δ * ‖v‖ := mul_nonneg (mul_nonneg zero_le_two hδ_nn) (norm_nonneg v)
  have hE1 : ‖toE ((A - B) * X * Aᴴ)‖ ≤ 2 * δ * ‖v‖ :=
    le_of_sq_le_sq (by rw [hE_norm]; exact hM1_sq) h2dv_nn
  have hE2 : ‖toE (B * X * (A - B)ᴴ)‖ ≤ 2 * δ * ‖v‖ :=
    le_of_sq_le_sq (by rw [hE_norm]; exact hM2_sq) h2dv_nn
  have htot : ‖toE (HS.toMatrix (twoCopyAction U hU v - twoCopyAction U_h hUh v))‖ ≤ 4 * δ * ‖v‖ := by
    rw [hM_eq]
    have hadd : toE ((A - B) * X * Aᴴ + B * X * (A - B)ᴴ) =
        toE ((A - B) * X * Aᴴ) + toE (B * X * (A - B)ᴴ) := rfl
    rw [hadd]
    exact (norm_add_le _ _).trans (by linarith)
  have heq_norm : ‖twoCopyAction U hU v - twoCopyAction U_h hUh v‖ =
      ‖toE (HS.toMatrix (twoCopyAction U hU v - twoCopyAction U_h hUh v))‖ := by
    apply le_antisymm
    · exact le_of_sq_le_sq (by rw [hhs_frob, hE_norm]) (norm_nonneg _)
    · exact le_of_sq_le_sq (by rw [hhs_frob, hE_norm]) (norm_nonneg _)
  rw [heq_norm]
  exact htot

private theorem hermitian_opNorm_le_hs {K : Type*} [Fintype K] [DecidableEq K]
    (w : HS.HermitianSpace K) : ‖HS.toMatrix w‖ ≤ ‖w‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun x => ?_
  have hhs : ‖w‖ ^ 2 = ∑ i : K, ∑ j : K, ‖HS.toMatrix w i j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, HS.inner_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hsym : HS.toMatrix w j i = star (HS.toMatrix w i j) := by
      have := congrFun (congrFun (HS.toMatrix_hermitian w) j) i
      simpa only [Matrix.conjTranspose_apply] using this.symm
    rw [hsym, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (HS.toMatrix w) x‖ ^ 2 ≤ (‖w‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hhs, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrow : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (HS.toMatrix w) x) i‖ ≤
        ∑ j : K, ‖HS.toMatrix w i j‖ * ‖x j‖ := by
      change ‖(HS.toMatrix w *ᵥ x) i‖ ≤ _
      simp only [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset K)
      (fun j => ‖HS.toMatrix w i j‖) (fun j => ‖x j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) hrow 2).trans hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg w) (norm_nonneg x))

private theorem hermitian_hs_le_traceNorm {K : Type*} [Fintype K] [DecidableEq K]
    (w : HS.HermitianSpace K) : ‖w‖ ≤ traceNorm (HS.toMatrix w) := by
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact traceNorm_nonneg_all _
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    let M := HS.toMatrix w
    let T : CMatrix K K := ((‖w‖⁻¹ : ℝ) : ℂ) • M
    have hT_le : ‖T‖ ≤ 1 := by
      dsimp only [T]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      calc
        ‖w‖⁻¹ * ‖M‖ ≤ ‖w‖⁻¹ * ‖w‖ :=
          mul_le_mul_of_nonneg_left (hermitian_opNorm_le_hs w) (inv_nonneg.mpr hw_pos.le)
        _ = 1 := inv_mul_cancel₀ hw
    have hpair : (Matrix.trace (T * M)).re = ‖w‖ := by
      dsimp only [T, M]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have htr : (Matrix.trace (HS.toMatrix w * HS.toMatrix w)).re = ‖w‖ ^ 2 := by
        rw [← HS.inner_eq_trace, real_inner_self_eq_norm_sq]
      rw [htr, sq, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    calc
      ‖w‖ = (Matrix.trace (T * M)).re := hpair.symm
      _ ≤ ‖T‖ * traceNorm M := trace_pair_le_traceNorm T M
      _ ≤ 1 * traceNorm M := mul_le_mul_of_nonneg_right hT_le (traceNorm_nonneg_all M)
      _ = traceNorm M := one_mul _

private theorem traceNorm_nonneg_smul {K : Type*} [Fintype K] [DecidableEq K]
    (c : ℝ) (hc : 0 ≤ c) (X : CMatrix K K) :
    traceNorm ((c : ℂ) • X) = c * traceNorm X := by
  apply le_antisymm
  · obtain ⟨T, hT, ht⟩ := traceNorm_attained ((c : ℂ) • X)
    rw [← ht, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left
      ((trace_pair_le_traceNorm T X).trans (mul_le_of_le_one_left (traceNorm_nonneg_all X) hT)) hc
  · obtain ⟨T, hT, ht⟩ := traceNorm_attained X
    have h1 : c * traceNorm X = (Matrix.trace (T * ((c : ℂ) • X))).re := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ht]
    rw [h1]
    exact (trace_pair_le_traceNorm T ((c : ℂ) • X)).trans
      (mul_le_of_le_one_left (traceNorm_nonneg_all _) hT)

private theorem populationTest_norm_and_traceNorm {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (hab : a ≠ b) :
    let N : ℝ := (Fintype.card I : ℝ)
    ‖populationTest a b‖ = Real.sqrt (2 * N) ∧
    traceNorm (HS.toMatrix (populationTest a b)) = 2 * N := by
  dsimp only
  set M := HS.toMatrix (populationTest a b)
  have hM_diag : M = Matrix.diagonal (fun p : I × I =>
      if p.1 = a then (1 : ℂ) else if p.1 = b then (-1 : ℂ) else 0) := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    change (populationDifference a b ⊗ₖ (1 : CMatrix I I)) (i1, j1) (i2, j2) = _
    simp only [populationDifference, Matrix.kroneckerMap_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases h1 : i1 = i2 <;> by_cases h2 : j1 = j2
    · subst h1 h2
      by_cases ha : i1 = a
      · subst ha; simp [hab.symm]
      · by_cases hb : i1 = b
        · subst hb; simp [hab, ha]
        · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    · simp [h1, h2]
    · have hna : ¬ (a = i1 ∧ a = i2) := fun h => h1 (h.1.symm.trans h.2)
      have hnb : ¬ (b = i1 ∧ b = i2) := fun h => h1 (h.1.symm.trans h.2)
      simp [h1, h2, hna, hnb]
    · simp [h1, h2]
  let P : CMatrix (I × I) (I × I) :=
    Matrix.diagonal (fun p : I × I => if p.1 = a ∨ p.1 = b then (1 : ℂ) else 0)
  have hM_sq : Mᴴ * M = P := by
    rw [hM_diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext ⟨i, j⟩
    by_cases ha : i = a
    · subst ha; simp [hab]
    · by_cases hb : i = b
      · subst hb; simp [hab.symm]
      · simp [ha, hb]
  have hP_nonneg : (0 : CMatrix (I × I) (I × I)) ≤ P := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.diagonal fun p => ?_
    split_ifs <;> norm_num
  have hP_sq : P * P = P := by
    dsimp only [P]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext p; split_ifs <;> simp
  have habs : CFC.abs M = P := by
    change CFC.sqrt (Mᴴ * M) = P
    rw [hM_sq]
    exact (CFC.sqrt_eq_iff P P hP_nonneg hP_nonneg).mpr hP_sq
  have htrP : (Matrix.trace P).re = 2 * (Fintype.card I : ℝ) := by
    dsimp only [P]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte,
      Fintype.sum_prod_type, Complex.re_sum]
    have hrow : ∀ i : I,
        (∑ _j : I, ((if i = a ∨ i = b then (1 : ℂ) else 0)).re) =
          if i = a ∨ i = b then (Fintype.card I : ℝ) else 0 := by
      intro i
      split_ifs <;> simp
    simp_rw [hrow]
    have hsplit : (∑ i : I, if i = a ∨ i = b then (Fintype.card I : ℝ) else 0) =
        (∑ i : I, if i = a then (Fintype.card I : ℝ) else 0) +
        (∑ i : I, if i = b then (Fintype.card I : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha : i = a
      · subst ha; simp [hab]
      · by_cases hb : i = b
        · subst hb; simp [hab.symm]
        · simp [ha, hb]
    rw [hsplit]
    simp [two_mul]
  have htn : traceNorm M = 2 * (Fintype.card I : ℝ) := by
    unfold traceNorm; rw [habs]; exact htrP
  have hnorm_sq : ‖populationTest a b‖ ^ 2 = 2 * (Fintype.card I : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, HS.inner_eq_trace]
    have hMh : Mᴴ = M := HS.toMatrix_hermitian (populationTest a b)
    have hM2 : M * M = P := by simpa only [hMh] using hM_sq
    change (Matrix.trace (M * M)).re = 2 * (Fintype.card I : ℝ)
    rw [hM2]; exact htrP
  have hnorm : ‖populationTest a b‖ = Real.sqrt (2 * (Fintype.card I : ℝ)) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hnorm, htn⟩

/-- Robust negative scrambling-independence witness (`¬ Γ_scr`) on any carrier `I` with
`a ≠ b` (`N := Fintype.card I ≥ 2`), composing with `DesignFailure` and `MatrixTraceNorm`:
for ANY finite unitary ensemble `(μ, U)` supported within phase-quotient operator-norm distance
`δ` of a fixed deterministic unitary `U_h` (such as the canonical rainbow word):
1. On the raw population test `v = populationTest a b`, `‖v‖ = √(2N)`,
   `traceNorm (HS.toMatrix v) = 2N`, and
   `‖DesignFailure.moment μ U hU v - haarTwo v‖ ≥ (1 - 4 δ) ‖v‖`;
2. On the normalized trace-norm-1 input `X_norm = ((2N)⁻¹ : ℂ) • HS.toMatrix v`
   (`traceNorm X_norm = 1`), the induced channel difference output
   `Y_norm = ((2N)⁻¹ : ℂ) • HS.toMatrix (DesignFailure.moment μ U hU v - haarTwo v)` satisfies
   `traceNorm Y_norm ≥ (1 - 4 δ) / √(2N)` (whenever `0 ≤ 1 - 4 δ`);
3. For EVERY `δ ≤ 1 / (16 * N)`: `¬ HSDesign μ U hU (1 / 4)` AND
   `traceNorm Y_norm ≥ 1 / N - 4 δ ≥ 3 / (4 * N) > 1 / (4 * N)` (directly rejecting two-copy
   diamond error `e_2 ≤ 1 / (4 * N)` on the normalized test `X_norm`). -/
theorem robust_negative_scrambling_witness
    {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    (μ : FiniteLaw H) (U : H → CMatrix I I) (hU : ∀ h, IsEncoding (U h))
    (U_h : CMatrix I I) (hUh : IsEncoding U_h)
    (a b : I) (hab : a ≠ b) (δ : ℝ)
    (hclose : ∀ h, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U h - z • U_h‖ ≤ δ) :
    let N : ℝ := (Fintype.card I : ℝ)
    let v := populationTest a b
    let X_norm : CMatrix (I × I) (I × I) := (((2 * N)⁻¹ : ℝ) : ℂ) • HS.toMatrix v
    let Y_norm : CMatrix (I × I) (I × I) :=
      (((2 * N)⁻¹ : ℝ) : ℂ) •
        HS.toMatrix (SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v - haarTwo v)
    (1 - 4 * δ) * ‖v‖ ≤
      ‖SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v - haarTwo v‖ ∧
    ‖v‖ = Real.sqrt (2 * N) ∧
    traceNorm (HS.toMatrix v) = 2 * N ∧
    traceNorm X_norm = 1 ∧
    ((1 - 4 * δ) / Real.sqrt (2 * N) ≤ traceNorm Y_norm) ∧
    (δ ≤ 1 / (16 * N) →
      ¬ HSDesign μ U hU (1 / 4) ∧
      1 / N - 4 * δ ≤ traceNorm Y_norm ∧
      3 / (4 * N) ≤ traceNorm Y_norm ∧
      1 / (4 * N) < traceNorm Y_norm) := by
  dsimp only
  set N : ℝ := (Fintype.card I : ℝ)
  set v := populationTest a b
  have hN_ge2 : (2 : ℝ) ≤ N := by
    have h2 : 2 ≤ Fintype.card I := by
      have hcard : ({a, b} : Finset I).card = 2 := Finset.card_pair hab
      exact hcard ▸ Finset.card_le_univ _
    show (2 : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast h2
  have hN_pos : (0 : ℝ) < N := by linarith
  have hδ_nn : 0 ≤ δ := by
    have hne : (Finset.univ : Finset H).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have htot := μ.total
      rw [h, Finset.sum_empty] at htot
      norm_num at htot
    obtain ⟨h0, _⟩ := hne
    obtain ⟨z, _, hle⟩ := hclose h0
    exact (norm_nonneg _).trans hle
  obtain ⟨hv_norm, hv_tn⟩ := populationTest_norm_and_traceNorm a b hab
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (populationTest_ne_zero a b hab)
  have hpert : ‖SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v -
      twoCopyAction U_h hUh v‖ ≤ 4 * δ * ‖v‖ := by
    have hsub : SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v -
        twoCopyAction U_h hUh v =
        ∑ h : H, μ.mass h • (twoCopyAction (U h) (hU h) v - twoCopyAction U_h hUh v) := by
      unfold SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment
      have h1 : twoCopyAction U_h hUh v = ∑ h : H, μ.mass h • twoCopyAction U_h hUh v := by
        rw [← Finset.sum_smul, μ.total, one_smul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => (smul_sub _ _ _).symm
    rw [hsub]
    calc
      ‖∑ h : H, μ.mass h • (twoCopyAction (U h) (hU h) v - twoCopyAction U_h hUh v)‖
          ≤ ∑ h : H, ‖μ.mass h • (twoCopyAction (U h) (hU h) v - twoCopyAction U_h hUh v)‖ :=
        norm_sum_le _ _
      _ = ∑ h : H, μ.mass h * ‖twoCopyAction (U h) (hU h) v - twoCopyAction U_h hUh v‖ := by
        refine Finset.sum_congr rfl fun h _ => by
          rw [norm_smul, Real.norm_of_nonneg (μ.nonneg h)]
      _ ≤ ∑ h : H, μ.mass h * (4 * δ * ‖v‖) := by
        refine Finset.sum_le_sum fun h _ => ?_
        obtain ⟨z, hz, hδ⟩ := hclose h
        exact mul_le_mul_of_nonneg_left
          (twoCopyAction_hs_perturbation (U h) U_h (hU h) hUh z hz δ hδ v) (μ.nonneg h)
      _ = 4 * δ * ‖v‖ := by rw [← Finset.sum_mul, μ.total, one_mul]
  have hlower : (1 - 4 * δ) * ‖v‖ ≤
      ‖SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v - haarTwo v‖ := by
    rw [haarTwo_populationTest a b, sub_zero]
    have hnorm_Uh : ‖twoCopyAction U_h hUh v‖ = ‖v‖ := (twoCopyAction U_h hUh).norm_map v
    have htri : ‖twoCopyAction U_h hUh v‖ ≤
        ‖SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v‖ +
        ‖SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v -
          twoCopyAction U_h hUh v‖ := by
      have heq : twoCopyAction U_h hUh v =
          SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v -
          (SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v -
            twoCopyAction U_h hUh v) := by abel
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    linarith
  have h2N_pos : (0 : ℝ) < 2 * N := by positivity
  have hX_tn : traceNorm ((((2 * N)⁻¹ : ℝ) : ℂ) • HS.toMatrix v) = 1 := by
    rw [traceNorm_nonneg_smul _ (inv_nonneg.mpr h2N_pos.le), hv_tn, inv_mul_cancel₀ (ne_of_gt h2N_pos)]
  have hY_sqrt :
      (1 - 4 * δ) / Real.sqrt (2 * N) ≤
        traceNorm ((((2 * N)⁻¹ : ℝ) : ℂ) •
          HS.toMatrix (SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v - haarTwo v)) := by
    rw [traceNorm_nonneg_smul _ (inv_nonneg.mpr h2N_pos.le)]
    have h1 : (2 * N)⁻¹ * ((1 - 4 * δ) * Real.sqrt (2 * N)) = (1 - 4 * δ) / Real.sqrt (2 * N) := by
      have hspos : Real.sqrt (2 * N) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2N_pos)
      field_simp [ne_of_gt h2N_pos, hspos]
      rw [Real.sq_sqrt h2N_pos.le]
      ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left
      ((hv_norm ▸ hlower).trans (hermitian_hs_le_traceNorm _)) (inv_nonneg.mpr h2N_pos.le)
  refine ⟨hlower, hv_norm, hv_tn, hX_tn, hY_sqrt, fun hδ => ?_⟩
  have h4δ_le : 4 * δ ≤ 1 / (4 * N) := by
    have h1 := mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 4)
    have h2 : 4 * (1 / (16 * N)) = 1 / (4 * N) := by field_simp [ne_of_gt hN_pos]; ring
    linarith
  have h4δ_lt : 4 * δ < 3 / 4 := by
    have hinv : 1 / (4 * N) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hsqrt_le_N : Real.sqrt (2 * N) ≤ N := by
    rw [Real.sqrt_le_iff]
    exact ⟨hN_pos.le, by nlinarith⟩
  have h1m4δ_nn : 0 ≤ 1 - 4 * δ := by linarith
  have hdiv_ge : (1 - 4 * δ) / N ≤ (1 - 4 * δ) / Real.sqrt (2 * N) :=
    div_le_div_of_nonneg_left h1m4δ_nn (Real.sqrt_pos.mpr h2N_pos) hsqrt_le_N
  have h1N_m4δ : 1 / N - 4 * δ ≤ (1 - 4 * δ) / N := by
    rw [sub_div]
    have hle : 4 * δ / N ≤ 4 * δ := div_le_self (by linarith) (by linarith)
    linarith
  have hgap3 : 3 / (4 * N) ≤ 1 / N - 4 * δ := by
    have heq : 1 / N - 1 / (4 * N) = 3 / (4 * N) := by field_simp [ne_of_gt hN_pos]; ring
    linarith
  have hlt13 : 1 / (4 * N) < 3 / (4 * N) := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    norm_num
  have hY_1N : 1 / N - 4 * δ ≤
      traceNorm ((((2 * N)⁻¹ : ℝ) : ℂ) •
        HS.toMatrix (SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v - haarTwo v)) :=
    (h1N_m4δ.trans hdiv_ge).trans hY_sqrt
  have hY_34 : 3 / (4 * N) ≤
      traceNorm ((((2 * N)⁻¹ : ℝ) : ℂ) •
        HS.toMatrix (SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ U hU v - haarTwo v)) :=
    hgap3.trans hY_1N
  refine ⟨?_, hY_1N, hY_34, lt_of_lt_of_le hlt13 hY_34⟩
  intro hdes
  have he := hdes.2 v
  nlinarith

/-! ## Section 5: Master Assembly Theorem for `prop:replica` (iv) -/

/-- Master assembly theorem for `prop:replica` (iv), uniting the stated controlled-model
consequences across the four replica requirements:
1. **Continuum JT/EOW:** spectral-box reweighting preserves `d_N / 2 ≤ Z_*` and the exact
   first-Euler `O(κ^{-4})` OWN return;
2. **Physical Emission Clock:** general `C¹` switching-work lower bound `≥ N π / (8 δ)` vs
   quintic `5 N π / (28 δ)` (ratio `10/7`), plus the explicit noncommuting 16-dim packet-body
   clock witness (`[H, P] ≠ 0`, tracked bath density `diag(7/8, 1/8)` vs untracked `diag(1, 0)`);
3. **Canonical JT/EOW Row Comparison:** explicit `8 × 2` canonical isometry `Q_0` (`Q_0ᴴ Q_0 = 1`,
   reduced 1-qubit radiation density `diag(7/8, 1/8)`, purity `25/32`), positive constant
   `canonicalMiddleBinPStar > 0`, middle-bin stability interval `[93/128, 107/128]` strictly
   inside `1/8 < p^4 < 1/2`, Clifford exclusion, and exact rational `C2` evaluations on the
   stated reference tuples (`-(17/308)` for `(4/7, 291/1232)` vs `0` for `(4/7, 1/4)`, and
   `(2 + 4*2)/(8*2 + 1) = 10/17 ≠ 4/7`);
4. **Source Selection with Independence:** for measurable canonical packet frame/basis `(F₄, B₄)`
   defining the literal canonical Gram exposure `U_0 = canonicalFullGramUnitaryGroup F₄ B₄`,
   supplied finite native-word net `(L₄, word₄)` within strict slack `0 < ρ₄ < 1/(16N₄)`, and
   noisy calibration readout `U_hat₄` on measurable good event `G₄`, constructs a measurable
   phase-invariant native-word selector `choice` whose literally executed native-word unitary
   `nativeGramWordUnitary L₄ word₄ ∘ choice ∘ U_hat₄` satisfies
   `momentChannelDiamondDistance μ₄ 2 U_0 (nativeGramWordUnitary L₄ word₄ ∘ choice ∘ U_hat₄) ≤ 1/(4N₄)`,
   together with the robust negative witness rejecting `HSDesign` at `1/4` AND giving the
   kernel-proved trace-norm lower bound `1 / (4 * N₄) < traceNorm Y_norm₄` on the normalized
   trace-norm-1 input `X_norm₄` (`traceNorm X_norm₄ = 1`) for every `δ_neg ≤ 1 / (16 * N₄)`
   (while `canonical_full_gram_unitary_exposure`, `canonical_jt_c2_ensemble_separation_and_haar_controls`,
   and `canonical_to_material_port_join_unitary` are exported alongside as standalone theorems). -/
theorem prop_replica_iv_four_requirements_master_return
    {Ω₁ ι₁ : Type*} [MeasurableSpace Ω₁] [Fintype ι₁]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (r₁ : Ω₁ → ι₁ → ℝ) (N₁ D₁ : Ω₁ → ℝ)
    (κ M_8 d_N f_0 coeff C_quot : ℝ)
    (hκ1 : 1 ≤ κ) (hM8 : 0 ≤ M_8) (hdN : 0 < d_N)
    (hr_meas : ∀ i, Measurable (fun ω => r₁ ω i))
    (hr8_int : Integrable (fun ω => ∑ i : ι₁, (r₁ ω i - 1) ^ (8 : ℕ)) μ₁)
    (h8 : ∫ ω, (∑ i : ι₁, (r₁ ω i - 1) ^ (8 : ℕ)) ∂μ₁ ≤ M_8 * κ ^ (-8 : ℤ))
    (hN_int : Integrable N₁ μ₁) (hD_int : Integrable D₁ μ₁)
    (hD_nn : ∀ ω, 0 ≤ D₁ ω) (hD_le : ∀ ω, D₁ ω ≤ 1)
    (hN_le_D : ∀ ω, |N₁ ω| ≤ D₁ ω)
    (hD_floor : d_N ≤ ∫ ω, D₁ ω ∂μ₁)
    (hfirst_euler : |(∫ ω, N₁ ω ∂μ₁) / (∫ ω, D₁ ω ∂μ₁) - f_0 - κ ^ (-2 : ℤ) * coeff| ≤
      C_quot * κ ^ (-4 : ℤ))
    (hthr : 512 * M_8 ≤ d_N * κ ^ (8 : ℕ))
    (θ θ' : ℝ → ℝ) (N_clk δ_clk : ℝ)
    (hN_clk : 0 < N_clk) (hδ_clk : 0 < δ_clk)
    (hθ_left : θ (-δ_clk) = 0) (hθ_right : θ 0 = Real.pi / 2)
    (hθ_deriv : ∀ u ∈ Set.uIcc (-δ_clk) 0, HasDerivAt θ (θ' u) u)
    (hθ'_cont : ContinuousOn θ' (Set.uIcc (-δ_clk) 0))
    {Ω₄ M₄ W₄ H₄ : Type*} [MeasurableSpace Ω₄]
    [Fintype M₄] [DecidableEq M₄] [Fintype W₄] [DecidableEq W₄]
    [Fintype H₄] [DecidableEq H₄]
    (μ₄ : Measure Ω₄) [IsProbabilityMeasure μ₄]
    (F₄ : Ω₄ → CMatrix M₄ (Basis W₄)) (B₄ : Ω₄ → CMatrix (Basis W₄) (Basis W₄))
    (hF₄_m : Measurable F₄) (hB₄_m : Measurable B₄)
    (hR₄ : ∀ ω, ((F₄ ω)ᴴ * F₄ ω).PosDef) (hB₄ : ∀ ω, IsUnit (B₄ ω))
    {k₄ : ℕ} (L₄ : Fin k₄ → ℕ) (word₄ : (i : Fin k₄) → NativeWord W₄ (L₄ i))
    (ρ₄ : ℝ) (hρ₄ : 0 < ρ₄)
    (hslack₄ : ρ₄ < 1 / (16 * (Fintype.card (Basis W₄) : ℝ)))
    (cover₄ : ∀ U : {U : CMatrix (Basis W₄) (Basis W₄) // IsEncoding U},
      ∃ i, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖nativeWordMatrix (word₄ i) - z • U.val‖ < ρ₄)
    (U_hat₄ : Ω₄ → Matrix.unitaryGroup (Basis W₄) ℂ) (hUhat₄ : Measurable U_hat₄)
    (G₄ : Set Ω₄) (hG₄ : MeasurableSet G₄)
    (p_cal : ℝ) (hp_cal : (μ₄ G₄ᶜ).toReal ≤ p_cal)
    (hp_cal_budget : p_cal ≤ (3 / 2 : ℝ) * (1 / (16 * (Fintype.card (Basis W₄) : ℝ)) - ρ₄))
    (hcal₄ : ∀ ω ∈ G₄, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖(U_hat₄ ω).val - z • canonicalFullGramUnitary (F₄ ω) (B₄ ω)‖ ≤
        (1 / (16 * (Fintype.card (Basis W₄) : ℝ)) - ρ₄) / 4)
    (μ_neg : FiniteLaw H₄) (U_neg : H₄ → CMatrix (Basis W₄) (Basis W₄))
    (hU_neg : ∀ h, IsEncoding (U_neg h))
    (U_h : CMatrix (Basis W₄) (Basis W₄)) (hUh : IsEncoding U_h)
    (a₄ b₄ : Basis W₄) (hab₄ : a₄ ≠ b₄) (δ_neg : ℝ)
    (hclose_neg : ∀ h, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖U_neg h - z • U_h‖ ≤ δ_neg)
    (hδ_neg : δ_neg ≤ 1 / (16 * (Fintype.card (Basis W₄) : ℝ))) :
    let N₄ : ℝ := (Fintype.card (Basis W₄) : ℝ)
    let U_0₄ : Ω₄ → Matrix.unitaryGroup (Basis W₄) ℂ :=
      fun ω => canonicalFullGramUnitaryGroup (F₄ ω) (B₄ ω) (hR₄ ω) (hB₄ ω)
    let v₄ := populationTest a₄ b₄
    let X_norm₄ : CMatrix (Basis W₄ × Basis W₄) (Basis W₄ × Basis W₄) :=
      (((2 * N₄)⁻¹ : ℝ) : ℂ) • HS.toMatrix v₄
    let Y_norm₄ : CMatrix (Basis W₄ × Basis W₄) (Basis W₄ × Basis W₄) :=
      (((2 * N₄)⁻¹ : ℝ) : ℂ) •
        HS.toMatrix (SixBirdsBH.Closure.SourceIndependence.DesignFailure.moment μ_neg U_neg hU_neg v₄ -
          haarTwo v₄)
    let I2 : CMatrix (Fin 2) (Fin 2) := 1
    let U16_2 : CMatrix (Fin 16 × Fin 2) (Fin 16 × Fin 2) :=
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) freeBodyUnitary16 I2
    let ψ_tracked :=
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (U16_2 * physicalPacketSwap16) I2 *ᵥ
        canonicalInitialState16
    let ψ_untracked :=
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (physicalPacketSwap16 * U16_2) I2 *ᵥ
        canonicalInitialState16
    let ρ_body₀ : CMatrix (Fin 8) (Fin 8) :=
      ((1 / 2 : ℝ) : ℂ) • (canonicalIsometryQ0 * canonicalIsometryQ0ᴴ)
    let ρ_rad₀ : CMatrix (Fin 2) (Fin 2) :=
      fun a b => ∑ k : Fin 4, ρ_body₀ ⟨a.val * 4 + k.val, by omega⟩ ⟨b.val * 4 + k.val, by omega⟩
    (d_N / 2 ≤ ∫ ω in spectralBoxEvent r₁, D₁ ω ∂μ₁ ∧
      |(∫ ω in spectralBoxEvent r₁, N₁ ω ∂μ₁) / (∫ ω in spectralBoxEvent r₁, D₁ ω ∂μ₁) -
          f_0 - κ ^ (-2 : ℤ) * coeff| ≤ (C_quot + 1024 * M_8 / d_N) * κ ^ (-4 : ℤ)) ∧
    (N_clk * Real.pi / (8 * δ_clk) ≤ 2 * (N_clk / (4 * Real.pi)) * ∫ u in (-δ_clk)..0, (θ' u) ^ 2 ∧
      JTFiniteJunctionCost.controllerWork N_clk δ_clk =
        (10 / 7 : ℝ) * (N_clk * Real.pi / (8 * δ_clk)) ∧
      ambientHam16 * packetProj16 ≠ packetProj16 * ambientHam16 ∧
      (fun a b : Fin 2 => ∑ body : Fin 16, ∑ ref : Fin 2,
          ψ_tracked ((body, a), ref) * star (ψ_tracked ((body, b), ref))) =
        Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] ∧
      (fun a b : Fin 2 => ∑ body : Fin 16, ∑ ref : Fin 2,
          ψ_untracked ((body, a), ref) * star (ψ_untracked ((body, b), ref))) =
        Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]) ∧
    (canonicalIsometryQ0ᴴ * canonicalIsometryQ0 = 1 ∧
      ρ_rad₀ = Matrix.diagonal ![((7 / 8 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ)] ∧
      (Matrix.trace (ρ_rad₀ * ρ_rad₀)).re = 25 / 32 ∧
      0 < canonicalMiddleBinPStar ∧
      (∀ p : ℝ, (93 / 128 : ℝ) ≤ p → p ≤ 107 / 128 →
        (1 / 8 : ℝ) < p ^ (4 : ℕ) ∧ p ^ (4 : ℕ) < 1 / 2) ∧
      (∀ p : ℝ, p = 1 ∨ p = 1 / 2 → ¬ ((1 / 8 : ℝ) < p ^ (4 : ℕ) ∧ p ^ (4 : ℕ) < 1 / 2)) ∧
      c2FredholmQubit (4 / 7) (291 / 1232) = -17 / 308 ∧
      c2FredholmQubit (4 / 7) (1 / 4) = 0 ∧
      ((2 + 4 * 2 : ℝ) / (8 * 2 + 1) = 10 / 17 ∧ (10 / 17 : ℝ) ≠ 4 / 7)) ∧
    ((∃ choice : Matrix.unitaryGroup (Basis W₄) ℂ → Fin k₄,
        Measurable choice ∧
        (∀ U V {z : ℂ}, ‖z‖ = 1 → V.val = z • U.val → choice V = choice U) ∧
        momentChannelDiamondDistance μ₄ 2 U_0₄
          (nativeGramWordUnitary L₄ word₄ ∘ choice ∘ U_hat₄) ≤ 1 / (4 * N₄)) ∧
      ¬ HSDesign μ_neg U_neg hU_neg (1 / 4) ∧
      traceNorm X_norm₄ = 1 ∧
      1 / (4 * N₄) < traceNorm Y_norm₄) := by
  have h1 := jt_continuum_first_euler_box_preserved μ₁ r₁ N₁ D₁ κ M_8 d_N f_0 coeff C_quot
    hκ1 hM8 hdN hr_meas hr8_int h8 hN_int hD_int hD_nn hD_le hN_le_D hD_floor hfirst_euler hthr
  have h2a := jt_junction_general_h1_work_lower_bound θ θ' N_clk δ_clk hN_clk hδ_clk
    hθ_left hθ_right hθ_deriv hθ'_cont
  have h2b := canonical_noncommuting_packet_clock_witness
  have h3 := canonical_eow_middle_bin_isometry_and_stability
  obtain ⟨choice, hch_m, hch_ph, _, _, _, hch_le⟩ :=
    bounded_precision_native_realizer_order2_diamond μ₄ F₄ B₄ hF₄_m hB₄_m hR₄ hB₄
      L₄ word₄ ρ₄ hρ₄ hslack₄ cover₄ U_hat₄ hUhat₄ G₄ hG₄ p_cal hp_cal hcal₄
  have h4b := robust_negative_scrambling_witness μ_neg U_neg hU_neg U_h hUh a₄ b₄ hab₄ δ_neg hclose_neg
  refine ⟨h1, ⟨h2a.2.1, h2a.2.2.1, h2b.2.2.1, h2b.2.2.2.2.2.2.1, h2b.2.2.2.2.2.2.2.2.1⟩,
    ⟨h3.1, h3.2.1.1, h3.2.1.2, canonicalMiddleBinPStar_pos,
      fun p hlo hhi => ⟨(h3.2.2.1 p hlo hhi).1, (h3.2.2.1 p hlo hhi).2.1⟩,
      h3.2.2.2.2, by unfold c2FredholmQubit; norm_num, by unfold c2FredholmQubit; norm_num,
      ⟨by norm_num, by norm_num⟩⟩,
    ⟨⟨choice, hch_m, hch_ph, hch_le hp_cal_budget⟩, (h4b.2.2.2.2.2 hδ_neg).1, h4b.2.2.2.1,
      (h4b.2.2.2.2.2 hδ_neg).2.2.2⟩⟩

#print axioms jt_spectral_box_markov_exclusion
#print axioms jt_spectral_box_own_reweighting_stability
#print axioms jt_continuum_first_euler_box_preserved
#print axioms jt_junction_general_h1_work_lower_bound
#print axioms jt_sourced_energy_ode_ledger_and_positivity
#print axioms body_trace_cancels_free_unitary
#print axioms canonical_noncommuting_packet_clock_witness
#print axioms canonical_eow_middle_bin_isometry_and_stability
#print axioms canonicalMiddleBinPStar_pos
#print axioms canonical_jt_middle_row_tv_and_kl_discrepancy
#print axioms qubit_c2_fredholm_bloch_identity_and_separation
#print axioms canonical_jt_c2_ensemble_separation_and_haar_controls
#print axioms canonical_spectral_box_norm_bounds
#print axioms canonical_full_gram_unitary_exposure
#print axioms bounded_precision_native_realizer_order2_diamond
#print axioms canonical_to_material_port_join_unitary
#print axioms robust_negative_scrambling_witness
#print axioms prop_replica_iv_four_requirements_master_return

end SixBirdsBH.Replica.Gravitational
