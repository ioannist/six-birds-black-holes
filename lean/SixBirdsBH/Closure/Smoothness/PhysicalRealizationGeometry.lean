import SixBirdsBH.Closure.Smoothness.ThreePhysicalRealizations
import SixBirdsBH.Closure.Smoothness.FourDHistoryReadouts
import SixBirdsBH.Closure.Smoothness.FilteredPortSource
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Physical Realization Geometry, Protocols, Dilaton Positivity, Shutdown Guards, and ESU FOTH
(`prop:realizations` (i)–(iii), `prop:source`, `thm:bell`, `K10`, `K26`–`K30`, `K39`)

Public Lean 4 mechanization of the concrete differential-geometric, proper-time, 6-wire protocol,
global JT strip / dilaton / shutdown-reflection / chronology, 5-field ESU kinetic-matrix,
global `C²` controlled transient trapping-pulse FOTH, and large-mass static-reserve components of
Propositions `prop:realizations` (i)–(iii), `prop:source`, and Theorem `thm:bell`
(`paper/manuscript/appendices/app_j.tex:150-212`, `app_c.tex`, `app_o.tex:1185-1242, 1878-1903`,
`sections/s04.tex:95-150, 352-377`, `sections/s06.tex:25-32`).

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Part A — Realization 1 (`prop:realizations` (i) & `thm:bell`, `K10`, `K26`, `K27`, `K29`, `K30`):**
   - **Explicit `1+1` Schwarzschild ingoing Eddington–Finkelstein metric & `< 0.21M` proper clock**
     (`realization1_schwarzschild_proper_clock_and_k10`): constructs the `1+1` EF metric
     `g_EF(M, r)(dv, dr) = -(1 - 2M/r) dv² + 2 dv dr` and the closed-form `E = 1` radial infalling
     timelike geodesic `γ(τ) = (v(τ), r(τ))` crossing `r = 2M` at `τ = 0`, proves exact `HasDerivAt`
     velocities and `1+1` EF Levi-Civita geodesic equations, Killing energy `-g(∂_v, γ') = 1`, unit
     timelike normalization `-g(γ', γ') = 1`, radius bounds `3M/2 < r(τ) ≤ 2M`, outgoing
     Kruskal-type coordinate `s_K(τ)` with `s_K'(τ) > 1/8` and `6/13 < v'(τ) ≤ 1/2` on `[0, M/3]`,
     causal arrival times `τ_A < M/5` for `T_A < M/40` and `τ_B < 13M/2400` for `v_B < v_H + M/400`,
     exact proper-time integral `∫_0^{τ_complete} √(-g(γ', γ')) du = τ_complete < (21/100) M` for
     every `M > 0`, and wires `τ_complete / M < 21/100` directly into
     `FourDHistoryReadouts.fourD_early_bell_k10_and_proper_time` (`7/10 < 147559/207360 < Tr(E_yes ρ) ≤ 1`,
     conditional on the supplied all-trial comparison inequality `hp_yes`);
   - **Concrete 6-wire + 1 distinct fresh native ancilla physical protocol (`≤ 16` steps) with
     chronological CPTP execution, entangled diary-reference preservation, & flag-gated Bell event**
     (`realization1_six_wire_protocol_and_comparison_return`): constructs the explicit 14-step
     admitted word (`B, flagB, F, D, A, flagA`, 1 formation qubit, 1 distinct fresh native ancilla
     qubit `Anc`, length `14 ≤ 16`) together with a genuine step-by-step CPTP interpreter
     `execSixWireWord` on the enlarged carrier `SixWireAncRef = (Basis (Fin 6) × Qubit) × Qubit`
     (6 logical ports `Fin 6`, 1 separate fresh native ancilla wire `Anc`, and 1 untouched external
     diary reference `Ref`). Every operation executes with zero skipped steps: `freshAncillaReset`,
     `nativeGateAnc .hadamard`, and `nativeMeasureAnc` act EXCLUSIVELY on the separate scratch
     ancilla `Anc` (NEVER resetting or disturbing `wire6D`), while `Z_B, Z_F, measure_F, Z_A` and
     the lifted 16-outcome `infallerParityCheck` act on their named logical wires. Proves:
     (a) **Exact entangled diary-reference preservation:** for EVERY entangled `ρ_DR : Density (Qubit × Qubit)`
     and arbitrary `ρ_F, ρ_Anc`, BOTH the 13-step pre-check state `preExec` AND the 14-step
     post-measurement state `fullExec` preserve the `(D, Ref)` reduced density identically (`= ρ_DR`);
     (b) **Pre-check comparison identity vs post-step-14 decoherence:** when `ρ_DR = bellDensity Qubit`
     (the Choi-diary Bell pair), tracing `(Anc, Ref)` from the 13-step **pre-check** state `preExec`
     produces literally `sixWireComparisonDensity (qubitDephaseZ ρ_F)` on `Basis (Fin 6)` (with
     `AB` `|00⟩` population `72/81`, `|00⟩⟨11|` coherence `8/27`, and exact `bBlock/bData/bFlag/lateB`
     purities), whereas applying step 14 (`.infallerParityCheck`) nonselectively changes the `AB`
     `|00⟩` population from `72/81` to `40/81`;
     (c) **Flag-gated completed Bell-YES effect & failed-flag negative control (`s04.tex:354-356`):**
     defines `sixWireFlagGatedBellYes = Π_{0,0}^{AB} ⊗ |00⟩⟨00|_{flagA,flagB} ⊗ I_{FD}`
     (`0 = success, 1 = failure` matching `FilteredPortSource.source`), proves `0 ≤ E_gated ≤ 1`,
     exact probability `64/81` on the executed pre-check state (`64/81 - 1/20 = 1199/1620`), and
     the explicit failed-flag negative control (`1` ungated vs `0` flag-gated on
     `|Φ⁺⟩⟨Φ⁺|_{AB} ⊗ |11⟩⟨11|_{flagA,flagB}`); plugs directly into
     `ThreePhysicalRealizations.realization1_bell_yes_and_purity_return`.
2. **Part B — Realization 2 (`prop:realizations` (ii), `K28`):**
   - **Global JT strip metric, exact spatial Green identity, & strict interior dilaton positivity**
     (`realization2_jt_strip_green_and_dilaton_positivity`): constructs the global JT strip metric
     `(L / cos σ)² (-dτ² + dσ²)` on `(-π/2, π/2) × ℝ`, the nonnegative spatial Green kernel `G_s(x)`
     and its exact integral `g_s = π/2 - s sin s - cos s ≤ (π/4) cos²s`, proves the exact FTC
     spatial JT Green identity `w(s) = w_bdy + κ ∫ G_s(x) T(x) dx` for `-(w'/cos)' = κ T`, proves
     the exact analytic Hölder wire-length elimination, quadratic-completion opening elimination
     (`η = 41/50`), and `N`-last strict interior dilaton positivity `φ(σ, τ) > 0`, alongside an
     explicit closed-form strictly positive global JT dilaton solution `φ_0 + A_0 / cos σ` (and
     its nonnegative-stress Green perturbation);
   - **Permanent shutdown guard by free-wave reflection**
     (`realization2_jt_permanent_shutdown_guard`): constructs the exact d'Alembert free-wave
     solution `C(τ, x) = F(τ + x) + F(τ - x)` with `2π`-periodic `F'` on `ℝ × [0, π]`, proves
     `C_{ττ} - C_{xx} = 0`, Neumann boundary conditions `C_x(τ, 0) = C_x(τ, π) = 0`, global
     preservation of null-gradient bounds `|∂_± C - 1/2| ≤ ε < 1/4` under all future reflections,
     strict monotonicity `d/dτ C(τ, x(τ)) ≥ 1 - 2ε > 0` along every future causal curve
     `|x'(τ)| ≤ 1`, permanent non-reactivation `K(C(τ, x(τ))) = 0` for every coupling supported in
     `{C ≤ s_off}`, and the companion Dirichlet rod gradient reflection bound;
   - **Exact `34/25` / `69/50` strip-time chronology & conditional `K28` C*-monogamy wiring**
     (`realization2_jt_strip_chronology_and_monogamy`): proves `x - x³/3 ≤ arctan x ≤ x` for
     `x ≥ 0` from FTC, compares the declared receiver-delivery strip time `34/25` (from
     `paper/manuscript/appendices/app_j.tex:192`, not derived from a receiver PDE in Lean) against
     the Cauchy cut `τ_JT = 69/50` (`34/25 < 69/50 < τ_F`, `τ_F - 69/50 > 547/6050`), proves that
     for every `M > 0`, `p_H`, and `q ∈ [p_H + 5M, p_H + (51/10)M]` the entire `D` packet at
     `τ_JT = 69/50` lies strictly beyond the memory aperture `σ_d = 3/50`
     (`3/50 < 2977/28000 < σ_D < 43/300`) and strictly before the right-end reflection
     (`p_D < 457/300 < π/2`, margin `> 7/150`). Separately, given supplied commuting C*-algebra
     maps `(ι_M, ι_R, 𝒟)` and the continuum held-memory bound `hHeld`, wires into
     `ThreePhysicalRealizations.realization2_jt_held_memory_monogamy_ceiling` (identifying those
     abstract maps with the continuum CAR/KG packet and postcollector algebras at `τ_JT = 69/50`
     remains in the written continuum analysis of `app_j.tex`).
3. **Part C — Realization 3 (`prop:realizations` (iii)) & `prop:source`:**
   - **Explicit `5 × 5` ESU single-action kinetic matrix, action block coercivity, & strict
     positive-definiteness on `ℝ × S³`**
     (`realization3_esu_five_field_kinetic_positivity_and_ward`): constructs the explicit `5 × 5`
     symmetric kinetic matrix `esuKineticMatrix5 F c K_E` for the 4 coframe fields `X = e^t n̂` and
     1 scalar field `φ`, proves its exact quadratic form and strict positive-definiteness on ALL
     of `ℝ × S³` with explicit coercivity floor `esuKineticFloor F m t c > 0` (**pointwise positive
     in `(t, F, c)`**, uniform over `S³` at fixed `(t, F, c)`, NOT uniform as `t → +∞` since
     `m e^{-2t} → 0` in coordinate velocities `Ẋ`), constructs the explicit single-action ESU
     coframe block `esuActionKE κ M t W L F T_other_t` and proves its symmetry and Cauchy–Schwarz
     residual-reserve coercivity from `F⁻¹ ‖W‖² + (6/κ) ‖L‖² ≤ (1/(4κM²)) e^{-2t}`, proves the
     exact coframe metric pullback, and wires directly into
     `ThreePhysicalRealizations.realization3_esu_diffeomorphism_and_ward_euler`;
   - **Global `C²` controlled transient trapping pulse on `ℝ × S³` & standalone nondegenerate FOTH**
     (`realization3_esu_trapping_pulse_and_foth`): constructs an explicit odd compactly supported
     pulse `(pulseH, pulseB)` on `ℝ × S³` with localized curvature jet (`fothDelta = 1/150000`) for
     all `K ≥ 100`, proves **global `ContDiff ℝ 2` regularity across ALL seams** (`y = ±1`,
     `s = ±2, ±1 ± δ, 0`) for `pulseB`, `pulseH fothJ`, `pulseField fothJ K`, and the conformal log
     factor `pulseL fothJ K`, proves global non-ghost / non-singular conformal regularity
     `∀ t χ : ℝ, 3/4 ≤ 1 - b(t, χ)²`, exact reversion to ESU (`Ω = 1`) for all `|t| ≥ 2/K`, strict
     trapping (`θ_+ < 0, θ_- < 0`) at `(1/K, χ_0)`, strict untrapping (`θ_+ > 0, θ_- < 0`) on
     `[χ_out, π/2)`, existence by IVT of a horizon root `χ_H ∈ (χ_0, χ_out)` with `θ_+ = 0`,
     `θ_- < 0`, and genuine `HasDerivAt` inward-null expansion derivative
     `l_- θ_+ = ∂_t θ_+ - ∂_χ θ_+ = 2 (L_{tt} - L_{χχ} + csc²χ_H) < 0`. (Constructing an
     asymptotically flat normal-flux trapping horizon for `prop:normalflux` is a separate problem
     remaining open in `app_j.tex:72`.)
   - **Static-reserve stress positivity & all-time bound at large mass**
     (`realization3_static_reserve_stress_bound_all_time`): proves that for all
     `M ≥ max 1 (4 κ C_P ℏ)`, `C_P ℏ M⁻⁴ (1 + |log M|) ≤ 1 / (4 κ M²)`, extends the bound from
     one post-shutdown period `[t_off, t_off + 2π]` to all future time `t ≥ t_init` by `2π`-periodicity,
     retains strict positive coframe reserve `1 / (2 κ M²) ≤ 3 / (4 κ M²) - T_other t` for all
     `t ≥ t_init`, discharges the concrete single-action ESU block **unconditionally on the exact
     post-pulse ESU background** (`t ≥ max t_init (2/K)`, where `pulseField = 0`, `pulseF = 1`,
     `W = 0`, `L = 0`, with ZERO free `(F, W, L)` loss premise) into pointwise-positive `5 × 5`
     kinetic coercivity (`esuKineticFloor 1 (1/(2κM²)) t c > 0`, uniform over `S³` at fixed `(t, c)`,
     NOT uniform as `t → +∞`) and strict positive-definiteness via Theorem 6, retains the explicit
     perturbed-window (`|t| < 2/K`) conditional action-block implication (where `0 < pulseF fothJ K t χ`
     is proved from the constructed `C²` pulse while the Jordan current/gradient loss inequality
     `F⁻¹ ‖W‖² + (6/κ) ‖L‖² ≤ (1/(4κM²)) e^{-2t}` remains an explicit open premise), and computes
     the exact post-pulse background energy `6 π² M / κ`.

**Remaining continuum QFT / PDE inputs (external to this Lean module, matching `app_j.tex`):**
microscopic finite-wall cavity-sensor Duhamel calibration supplying `e_lead < 3/250`,
`e_cap ≤ 7/250`, `e_impl ≤ 33/64000`, all-trial comparison `hp_yes`, and normalized prefix
trace-norm distances `≤ 1/256`; coupled continuum CAR/KG/reference PDE existence, identification
of the continuum packet/postcollector algebras at `τ_JT = 69/50` with `(ι_M, ι_R, 𝒟)`, and the
256-box outward interval-arithmetic certificate for `B_aux > 1/10` supplying `e_m ≤ 1/64000` and
`hHeld`; the asymptotically flat normal-flux trapping horizon (`app_j.tex:72`); and on the closed
ESU background, the continuum renormalized quantum stress estimate
`|T_other| ≤ C_P ℏ M⁻⁴ (1 + |log M|)` together with the perturbed-window (`|t| < 2/K`) Jordan
scalar-Euler current/gradient pulse-loss estimate
`F⁻¹ ‖W‖² + (6/κ) ‖L‖² ≤ (1/(4κM²)) e^{-2t}` (the exact post-pulse background `|t| ≥ 2/K` is
discharged unconditionally here) remain in the written analysis of
`paper/manuscript/appendices/app_j.tex`.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Closure.Smoothness.FilteredPortSource
open SixBirdsBH.Closure.Smoothness.ThreeRealizations
open SixBirdsBH.Closure.Smoothness.FourDReadouts

namespace SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000

/-! ============================================================================
### Part A1: `1+1` Schwarzschild EF Metric, `E = 1` Geodesic, & `< 0.21M` Clock
============================================================================ -/

/-- Explicit `1+1` Schwarzschild metric in ingoing Eddington–Finkelstein coordinates `(v, r)`:
`g_EF(M, r)((dv₁, dr₁), (dv₂, dr₂)) = -(1 - 2M/r) dv₁ dv₂ + dv₁ dr₂ + dr₁ dv₂`.
Smooth and nondegenerate across the horizon `r = 2M`. -/
def efMetric11 (M r : ℝ) (u w : ℝ × ℝ) : ℝ :=
  -(1 - 2 * M / r) * (u.1 * w.1) + (u.1 * w.2 + u.2 * w.1)

/-- Dimensionless cube-root radial factor `q(M, τ) = (1 - 3τ/(4M))^(1/3)` for the `E = 1`
radially infalling Schwarzschild geodesic crossing `r = 2M` at `τ = 0`. -/
def efQ (M τ : ℝ) : ℝ :=
  (1 - 3 * τ / (4 * M)) ^ ((1 : ℝ) / 3)

/-- Explicit closed-form `E = 1` radial infalling timelike geodesic `γ(τ) = (v(τ), r(τ))` in
`1+1` ingoing Eddington–Finkelstein coordinates, crossing `(v_H, 2M)` at `τ = 0`. -/
def efGeodesic (M v_H τ : ℝ) : ℝ × ℝ :=
  let q := efQ M τ
  (v_H + 4 * M * ((1 - q ^ 3) / 3 - (1 - q ^ 2) / 2 + (1 - q) + Real.log ((1 + q) / 2)),
   2 * M * q ^ 2)

/-- Analytic tangent vector `γ'(τ) = (q/(1+q), -1/q)` of `efGeodesic M v_H` with respect to `τ`. -/
def efGeodesicDeriv (M τ : ℝ) : ℝ × ℝ :=
  let q := efQ M τ
  (q / (1 + q), -q⁻¹)

/-- Horizon-regular outgoing Kruskal-type null coordinate evaluated along `efGeodesic M v_H`,
normalized with shell coordinate `v_S = v_H - 8M` so `s_K(0) = 0`. -/
def efOutgoingNull (M v_H τ : ℝ) : ℝ :=
  let p := efGeodesic M v_H τ
  2 * (2 * M - p.2) * Real.exp ((v_H - 8 * M - p.1) / (4 * M) + p.2 / (2 * M) - 1)

private theorem efQ_pos_and_cube {M τ : ℝ} (hM : 0 < M) (hτ_hi : τ ≤ M / 3) :
    0 < 1 - 3 * τ / (4 * M) ∧ 0 < efQ M τ ∧ (efQ M τ) ^ 3 = 1 - 3 * τ / (4 * M) := by
  have hbase : 3 / 4 ≤ 1 - 3 * τ / (4 * M) := by
    have h1 : 3 * τ / (4 * M) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * M)]
      linarith
    linarith
  have hbase_pos : 0 < 1 - 3 * τ / (4 * M) := by linarith
  have hq_pos : 0 < efQ M τ := Real.rpow_pos_of_pos hbase_pos _
  have hcube : (efQ M τ) ^ 3 = 1 - 3 * τ / (4 * M) := by
    unfold efQ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
    norm_num
  exact ⟨hbase_pos, hq_pos, hcube⟩

private theorem efQ_bounds {M τ : ℝ} (hM : 0 < M) (hτ0 : 0 ≤ τ) (hτ_hi : τ ≤ M / 3) :
    (6 : ℝ) / 7 < efQ M τ ∧ efQ M τ ≤ 1 := by
  obtain ⟨hbase_pos, hq_pos, hcube⟩ := efQ_pos_and_cube hM hτ_hi
  have hbase_ge : (3 : ℝ) / 4 ≤ 1 - 3 * τ / (4 * M) := by
    have h1 : 3 * τ / (4 * M) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity : 0 < 4 * M)]
      linarith
    linarith
  have hbase_le : 1 - 3 * τ / (4 * M) ≤ 1 := by
    have h1 : 0 ≤ 3 * τ / (4 * M) := by positivity
    linarith
  have hq_gt : (6 : ℝ) / 7 < efQ M τ := by
    by_contra hle
    push_neg at hle
    have hpow : (efQ M τ) ^ 3 ≤ ((6 : ℝ) / 7) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt hq_pos) hle 3
    rw [hcube] at hpow
    norm_num at hpow
    linarith
  have hq_le : efQ M τ ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hpow : (1 : ℝ) ^ 3 < (efQ M τ) ^ 3 := by
      nlinarith [sq_nonneg (efQ M τ)]
    rw [hcube] at hpow
    linarith
  exact ⟨hq_gt, hq_le⟩

private theorem hasDerivAt_efQ {M τ : ℝ} (hM : 0 < M) (hτ_hi : τ ≤ M / 3) :
    HasDerivAt (efQ M) (-(4 * M * (efQ M τ) ^ 2)⁻¹) τ := by
  obtain ⟨hbase_pos, hq_pos, hcube⟩ := efQ_pos_and_cube hM hτ_hi
  have hlin : HasDerivAt (fun t : ℝ => 1 - 3 * t / (4 * M)) (-3 / (4 * M)) τ := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t / (4 * M)) (3 / (4 * M)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (3 : ℝ)).div_const (4 * M)
    simpa [neg_div] using (hasDerivAt_const τ (1 : ℝ)).sub h1
  have hrpow := hlin.rpow_const (p := (1 : ℝ) / 3) (Or.inl (ne_of_gt hbase_pos))
  convert hrpow using 1
  have hexp : (1 - 3 * τ / (4 * M)) ^ ((1 : ℝ) / 3 - 1) = ((efQ M τ) ^ 2)⁻¹ := by
    have h1 : (1 - 3 * τ / (4 * M)) ^ ((1 : ℝ) / 3 - 1) =
        ((1 - 3 * τ / (4 * M)) ^ ((2 : ℝ) / 3))⁻¹ := by
      rw [show (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg (le_of_lt hbase_pos)]
    have h2 : (1 - 3 * τ / (4 * M)) ^ ((2 : ℝ) / 3) = (efQ M τ) ^ 2 := by
      unfold efQ
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
      norm_num
    rw [h1, h2]
  rw [hexp]
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hq_ne : efQ M τ ≠ 0 := ne_of_gt hq_pos
  field_simp [hM_ne, hq_ne]

private theorem hasDerivAt_efGeodesic {M v_H τ : ℝ} (hM : 0 < M) (hτ_hi : τ ≤ M / 3) :
    HasDerivAt (fun t => (efGeodesic M v_H t).1) (efGeodesicDeriv M τ).1 τ ∧
    HasDerivAt (fun t => (efGeodesic M v_H t).2) (efGeodesicDeriv M τ).2 τ := by
  obtain ⟨_, hq_pos, _⟩ := efQ_pos_and_cube hM hτ_hi
  have hq_d := hasDerivAt_efQ hM hτ_hi
  have hq_ne : efQ M τ ≠ 0 := ne_of_gt hq_pos
  have h1q_pos : 0 < 1 + efQ M τ := by linarith
  have h1q_ne : 1 + efQ M τ ≠ 0 := ne_of_gt h1q_pos
  have hM_ne : M ≠ 0 := ne_of_gt hM
  constructor
  · have hd3 : HasDerivAt (fun t => (1 - (efQ M t) ^ 3) / 3)
        (-(efQ M τ) ^ 2 * (-(4 * M * (efQ M τ) ^ 2)⁻¹)) τ := by
      have h := ((hasDerivAt_const τ (1 : ℝ)).sub (hq_d.pow 3)).div_const (3 : ℝ)
      convert h using 1; ring
    have hd2 : HasDerivAt (fun t => (1 - (efQ M t) ^ 2) / 2)
        (-(efQ M τ) * (-(4 * M * (efQ M τ) ^ 2)⁻¹)) τ := by
      have h := ((hasDerivAt_const τ (1 : ℝ)).sub (hq_d.pow 2)).div_const (2 : ℝ)
      convert h using 1; ring
    have hd1 : HasDerivAt (fun t => 1 - efQ M t) (-(-(4 * M * (efQ M τ) ^ 2)⁻¹)) τ := by
      simpa using (hasDerivAt_const τ (1 : ℝ)).sub hq_d
    have hdlog : HasDerivAt (fun t => Real.log ((1 + efQ M t) / 2))
        ((-(4 * M * (efQ M τ) ^ 2)⁻¹) / (1 + efQ M τ)) τ := by
      have harg : HasDerivAt (fun t => (1 + efQ M t) / 2)
          ((-(4 * M * (efQ M τ) ^ 2)⁻¹) / 2) τ := by
        simpa using ((hasDerivAt_const τ (1 : ℝ)).add hq_d).div_const (2 : ℝ)
      have hlog := harg.log (by positivity : (1 + efQ M τ) / 2 ≠ 0)
      convert hlog using 1
      field_simp [hM_ne, hq_ne, h1q_ne]
    have hsum := (((hd3.sub hd2).add hd1).add hdlog).const_mul (4 * M)
    have hfull := (hasDerivAt_const τ v_H).add hsum
    convert hfull using 1
    simp only [efGeodesicDeriv]
    field_simp [hM_ne, hq_ne, h1q_ne]
    ring
  · have hr := (hq_d.pow 2).const_mul (2 * M)
    convert hr using 1
    simp only [efGeodesicDeriv]
    field_simp [hM_ne, hq_ne]
    ring

private theorem hasDerivAt_efGeodesicDeriv {M v_H τ : ℝ} (hM : 0 < M) (hτ_hi : τ ≤ M / 3) :
    let r := (efGeodesic M v_H τ).2
    let v' := (efGeodesicDeriv M τ).1
    let r' := (efGeodesicDeriv M τ).2
    HasDerivAt (fun t => (efGeodesicDeriv M t).1) (-(M / r ^ 2) * v' ^ 2) τ ∧
    HasDerivAt (fun t => (efGeodesicDeriv M t).2)
      (-((1 - 2 * M / r) * (M / r ^ 2) * v' ^ 2 - 2 * (M / r ^ 2) * v' * r')) τ := by
  obtain ⟨_, hq_pos, _⟩ := efQ_pos_and_cube hM hτ_hi
  have hq_d := hasDerivAt_efQ hM hτ_hi
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hq_ne : efQ M τ ≠ 0 := ne_of_gt hq_pos
  have h1q_ne : 1 + efQ M τ ≠ 0 := ne_of_gt (by linarith)
  constructor
  · have hdiv := hq_d.div ((hasDerivAt_const τ (1 : ℝ)).add hq_d) h1q_ne
    convert hdiv using 1
    simp only [Pi.add_apply, efGeodesic, efGeodesicDeriv]
    field_simp [hM_ne, hq_ne, h1q_ne]
    ring
  · have hinv := (hq_d.inv hq_ne).neg
    convert hinv using 1
    simp only [efGeodesic, efGeodesicDeriv]
    field_simp [hM_ne, hq_ne, h1q_ne]
    ring

private theorem efMetric11_unit_timelike_and_energy {M v_H τ : ℝ} (hM : 0 < M) (hτ_hi : τ ≤ M / 3) :
    efMetric11 M (efGeodesic M v_H τ).2 (efGeodesicDeriv M τ) (efGeodesicDeriv M τ) = -1 ∧
    -efMetric11 M (efGeodesic M v_H τ).2 (1, 0) (efGeodesicDeriv M τ) = 1 := by
  obtain ⟨_, hq_pos, _⟩ := efQ_pos_and_cube hM hτ_hi
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hq_ne : efQ M τ ≠ 0 := ne_of_gt hq_pos
  have h1q_ne : 1 + efQ M τ ≠ 0 := ne_of_gt (by linarith)
  constructor
  · simp only [efMetric11, efGeodesic, efGeodesicDeriv]
    field_simp [hM_ne, hq_ne, h1q_ne]
    ring
  · simp only [efMetric11, efGeodesic, efGeodesicDeriv]
    field_simp [hM_ne, hq_ne, h1q_ne]
    ring

private theorem exp_neg_55_div_24_gt : (1 : ℝ) / 12 < Real.exp (-(55 : ℝ) / 24) := by
  have h1 : Real.exp ((1 : ℝ) / 10) ≤ 10 / 9 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 : ℝ) / 10 < 1)
    norm_num at h ⊢
    exact h
  have h23 : Real.exp ((55 : ℝ) / 24) < 12 := by
    have hle : Real.exp ((55 : ℝ) / 24) ≤ Real.exp ((23 : ℝ) * (1 / 10)) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hpow : Real.exp ((23 : ℝ) * (1 / 10)) = (Real.exp ((1 : ℝ) / 10)) ^ 23 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow_le : (Real.exp ((1 : ℝ) / 10)) ^ 23 ≤ ((10 : ℝ) / 9) ^ 23 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 23
    have hnum : ((10 : ℝ) / 9) ^ 23 < 12 := by norm_num
    linarith
  have hpos : 0 < Real.exp ((55 : ℝ) / 24) := Real.exp_pos _
  have heq : Real.exp (-(55 : ℝ) / 24) = (Real.exp ((55 : ℝ) / 24))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [heq]
  rw [lt_inv_comm₀ (by norm_num) hpos]
  linarith

private theorem hasDerivAt_efOutgoingNull {M v_H τ : ℝ} (hM : 0 < M) (hτ_hi : τ ≤ M / 3) :
    let p := efGeodesic M v_H τ
    let q := efQ M τ
    HasDerivAt (efOutgoingNull M v_H)
      (q * (1 + q) * Real.exp ((v_H - 8 * M - p.1) / (4 * M) + p.2 / (2 * M) - 1)) τ := by
  obtain ⟨_, hq_pos, _⟩ := efQ_pos_and_cube hM hτ_hi
  obtain ⟨hv_d, hr_d⟩ := hasDerivAt_efGeodesic (v_H := v_H) hM hτ_hi
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hq_ne : efQ M τ ≠ 0 := ne_of_gt hq_pos
  have h1q_ne : 1 + efQ M τ ≠ 0 := ne_of_gt (by linarith)
  have hpre : HasDerivAt (fun t => 2 * (2 * M - (efGeodesic M v_H t).2))
      (2 * (-(efGeodesicDeriv M τ).2)) τ := by
    simpa using ((hasDerivAt_const τ (2 * M)).sub hr_d).const_mul 2
  have harg : HasDerivAt (fun t => (v_H - 8 * M - (efGeodesic M v_H t).1) / (4 * M) +
      (efGeodesic M v_H t).2 / (2 * M) - 1)
      ((-(efGeodesicDeriv M τ).1) / (4 * M) + (efGeodesicDeriv M τ).2 / (2 * M)) τ := by
    have h1 := ((hasDerivAt_const τ (v_H - 8 * M)).sub hv_d).div_const (4 * M)
    have h2 := hr_d.div_const (2 * M)
    simpa using (h1.add h2).sub_const 1
  have hexp := harg.exp
  have hprod := hpre.mul hexp
  convert hprod using 1
  dsimp only [efGeodesic, efGeodesicDeriv]
  set E := Real.exp ((v_H - 8 * M - (efGeodesic M v_H τ).1) / (4 * M) +
    (efGeodesic M v_H τ).2 / (2 * M) - 1)
  have hcoeff : efQ M τ * (1 + efQ M τ) =
      2 * - -(efQ M τ)⁻¹ +
      2 * (2 * M - 2 * M * (efQ M τ) ^ 2) *
        (-(efQ M τ / (1 + efQ M τ)) / (4 * M) + -(efQ M τ)⁻¹ / (2 * M)) := by
    field_simp [hM_ne, hq_ne, h1q_ne]
    ring
  calc efQ M τ * (1 + efQ M τ) * E
      = (2 * - -(efQ M τ)⁻¹ +
          2 * (2 * M - 2 * M * (efQ M τ) ^ 2) *
            (-(efQ M τ / (1 + efQ M τ)) / (4 * M) + -(efQ M τ)⁻¹ / (2 * M))) * E := by
        rw [hcoeff]
    _ = 2 * - -(efQ M τ)⁻¹ * E +
        2 * (2 * M - 2 * M * (efQ M τ) ^ 2) *
          (E * (-(efQ M τ / (1 + efQ M τ)) / (4 * M) + -(efQ M τ)⁻¹ / (2 * M))) := by
        ring

/-- Theorem 1 (Part A1 — `1+1` Schwarzschild EF `< 0.21M` proper clock & `K10` wiring):
For EVERY mass `M > 0`, horizon advanced time `v_H`, `A`-record outgoing launch coordinate
`0 ≤ T_A < M / 40`, `B`-record ingoing launch coordinate `v_H ≤ v_B < v_H + M / 400`, and
central handler processing proper allowance `0 ≤ τ_proc ≤ M / 100`:
1. The closed-form `E = 1` infalling timelike geodesic `efGeodesic M v_H` starts at `(v_H, 2M)`
   with `efOutgoingNull M v_H 0 = 0`, has exact `HasDerivAt` velocity `efGeodesicDeriv M τ`,
   unit timelike norm `-g_EF(γ', γ') = 1`, and Killing energy `-g_EF(∂_v, γ') = 1` on `[0, M/3]`;
2. On `[0, M/3]`, `3M/2 < r(τ) ≤ 2M`, `6/13 < v'(τ) ≤ 1/2`, and `efOutgoingNull'(τ) > 1/8`;
3. There exist causal arrival proper times `τ_A ∈ [0, M/5)` and `τ_B ∈ [0, 13M/2400)` where
   `efOutgoingNull M v_H τ_A = T_A` and `(efGeodesic M v_H τ_B).1 = v_B`, so that
   `τ_complete := max τ_A τ_B + τ_proc` satisfies `0 ≤ τ_complete < (21/100) M` and the
   first-principles metric proper-time integral obeys:
   `∫ λ in (0 : ℝ)..τ_complete, √(-efMetric11 M (efGeodesic M v_H λ).2 (efGeodesicDeriv M λ) (efGeodesicDeriv M λ)) = τ_complete < (21/100) * M`;
4. Plugging `τ_norm = τ_complete / M < 21/100` directly into
   `FourDHistoryReadouts.fourD_early_bell_k10_and_proper_time` returns both `M * τ_norm < (21/100) * M`
   and the `K10` completed early Bell YES floor `7/10 < 147559/207360 < Tr(E_yes ρ) ≤ 1`. -/
theorem realization1_schwarzschild_proper_clock_and_k10
    (M v_H T_A v_B τ_proc : ℝ)
    (hM : 0 < M)
    (hTA0 : 0 ≤ T_A) (hTA : T_A < M / 40)
    (hvB0 : v_H ≤ v_B) (hvB : v_B < v_H + M / 400)
    (hproc0 : 0 ≤ τ_proc) (hproc : τ_proc ≤ M / 100)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (E_yes : Matrix I I ℂ)
    (hE0 : E_yes.PosSemidef) (hE1 : (1 - E_yes).PosSemidef)
    (e_cap e_impl : ℝ)
    (hcap : e_cap ≤ 7 / 250) (himpl : e_impl ≤ 33 / 64000)
    (hp_yes : 1199 / 1620 - e_cap - e_impl < (Matrix.trace (E_yes * ρ.matrix)).re) :
    (efGeodesic M v_H 0 = (v_H, 2 * M) ∧ efOutgoingNull M v_H 0 = 0) ∧
    (∀ τ, 0 ≤ τ → τ ≤ M / 3 →
      HasDerivAt (fun t => (efGeodesic M v_H t).1) (efGeodesicDeriv M τ).1 τ ∧
      HasDerivAt (fun t => (efGeodesic M v_H t).2) (efGeodesicDeriv M τ).2 τ ∧
      HasDerivAt (fun t => (efGeodesicDeriv M t).1)
        (-(M / (efGeodesic M v_H τ).2 ^ 2) * (efGeodesicDeriv M τ).1 ^ 2) τ ∧
      HasDerivAt (fun t => (efGeodesicDeriv M t).2)
        (-((1 - 2 * M / (efGeodesic M v_H τ).2) * (M / (efGeodesic M v_H τ).2 ^ 2) *
          (efGeodesicDeriv M τ).1 ^ 2 -
          2 * (M / (efGeodesic M v_H τ).2 ^ 2) * (efGeodesicDeriv M τ).1 *
            (efGeodesicDeriv M τ).2)) τ ∧
      efMetric11 M (efGeodesic M v_H τ).2 (efGeodesicDeriv M τ) (efGeodesicDeriv M τ) = -1 ∧
      -efMetric11 M (efGeodesic M v_H τ).2 (1, 0) (efGeodesicDeriv M τ) = 1 ∧
      (3 / 2 : ℝ) * M < (efGeodesic M v_H τ).2 ∧
      (efGeodesic M v_H τ).2 ≤ 2 * M ∧
      (6 : ℝ) / 13 < (efGeodesicDeriv M τ).1 ∧
      (efGeodesicDeriv M τ).1 ≤ 1 / 2 ∧
      ∃ s', HasDerivAt (efOutgoingNull M v_H) s' τ ∧ (1 : ℝ) / 8 < s') ∧
    (∃ τ_A τ_B : ℝ,
      0 ≤ τ_A ∧ τ_A < M / 5 ∧ efOutgoingNull M v_H τ_A = T_A ∧
      0 ≤ τ_B ∧ τ_B < 13 * M / 2400 ∧ (efGeodesic M v_H τ_B).1 = v_B ∧
      let τ_complete := max τ_A τ_B + τ_proc
      0 ≤ τ_complete ∧
      τ_complete < (21 / 100 : ℝ) * M ∧
      (∫ u in (0 : ℝ)..τ_complete,
        Real.sqrt (-efMetric11 M (efGeodesic M v_H u).2
          (efGeodesicDeriv M u) (efGeodesicDeriv M u))) = τ_complete ∧
      (∫ u in (0 : ℝ)..τ_complete,
        Real.sqrt (-efMetric11 M (efGeodesic M v_H u).2
          (efGeodesicDeriv M u) (efGeodesicDeriv M u))) < (21 / 100 : ℝ) * M ∧
      (7 / 10 : ℝ) < k10BellYesFloor ∧
      k10BellYesFloor < (Matrix.trace (E_yes * ρ.matrix)).re ∧
      (7 / 10 : ℝ) < (Matrix.trace (E_yes * ρ.matrix)).re ∧
      (Matrix.trace (E_yes * ρ.matrix)).re ≤ 1 ∧
      M * (τ_complete / M) < (21 / 100 : ℝ) * M) := by
  have hq0 : efQ M 0 = 1 := by simp [efQ]
  have hinit : efGeodesic M v_H 0 = (v_H, 2 * M) ∧ efOutgoingNull M v_H 0 = 0 := by
    constructor
    · simp [efGeodesic, hq0]
    · simp [efOutgoingNull, efGeodesic, hq0]
  have hgeo_base : ∀ τ, 0 ≤ τ → τ ≤ M / 3 →
      HasDerivAt (fun t => (efGeodesic M v_H t).1) (efGeodesicDeriv M τ).1 τ ∧
      HasDerivAt (fun t => (efGeodesic M v_H t).2) (efGeodesicDeriv M τ).2 τ ∧
      HasDerivAt (fun t => (efGeodesicDeriv M t).1)
        (-(M / (efGeodesic M v_H τ).2 ^ 2) * (efGeodesicDeriv M τ).1 ^ 2) τ ∧
      HasDerivAt (fun t => (efGeodesicDeriv M t).2)
        (-((1 - 2 * M / (efGeodesic M v_H τ).2) * (M / (efGeodesic M v_H τ).2 ^ 2) *
          (efGeodesicDeriv M τ).1 ^ 2 -
          2 * (M / (efGeodesic M v_H τ).2 ^ 2) * (efGeodesicDeriv M τ).1 *
            (efGeodesicDeriv M τ).2)) τ ∧
      efMetric11 M (efGeodesic M v_H τ).2 (efGeodesicDeriv M τ) (efGeodesicDeriv M τ) = -1 ∧
      -efMetric11 M (efGeodesic M v_H τ).2 (1, 0) (efGeodesicDeriv M τ) = 1 ∧
      (3 / 2 : ℝ) * M < (efGeodesic M v_H τ).2 ∧
      (efGeodesic M v_H τ).2 ≤ 2 * M ∧
      (6 : ℝ) / 13 < (efGeodesicDeriv M τ).1 ∧
      (efGeodesicDeriv M τ).1 ≤ 1 / 2 := by
    intro τ hτ0 hτ_hi
    obtain ⟨hv_d, hr_d⟩ := hasDerivAt_efGeodesic (v_H := v_H) hM hτ_hi
    obtain ⟨hv_dd, hr_dd⟩ := hasDerivAt_efGeodesicDeriv (v_H := v_H) hM hτ_hi
    obtain ⟨hunit, henergy⟩ := efMetric11_unit_timelike_and_energy (v_H := v_H) hM hτ_hi
    obtain ⟨hq_gt, hq_le⟩ := efQ_bounds hM hτ0 hτ_hi
    have hq_pos : 0 < efQ M τ := by linarith
    have hr_gt : (3 / 2 : ℝ) * M < (efGeodesic M v_H τ).2 := by
      change (3 / 2 : ℝ) * M < 2 * M * (efQ M τ) ^ 2
      obtain ⟨_, _, hcube⟩ := efQ_pos_and_cube hM hτ_hi
      have hcube_ge : (3 : ℝ) / 4 ≤ (efQ M τ) ^ 3 := by
        rw [hcube]
        have h1 : 3 * τ / (4 * M) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity : 0 < 4 * M)]; linarith
        linarith
      have hsq : (3 : ℝ) / 4 < (efQ M τ) ^ 2 := by
        by_cases h1 : efQ M τ = 1
        · rw [h1]; norm_num
        · have hlt : efQ M τ < 1 := lt_of_le_of_ne hq_le h1
          have hq2_pos : 0 < (efQ M τ) ^ 2 := sq_pos_of_pos hq_pos
          have hdiff : 0 < (efQ M τ) ^ 2 * (1 - efQ M τ) := mul_pos hq2_pos (sub_pos.mpr hlt)
          nlinarith
      nlinarith
    have hr_le : (efGeodesic M v_H τ).2 ≤ 2 * M := by
      change 2 * M * (efQ M τ) ^ 2 ≤ 2 * M
      have hsq_le : (efQ M τ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hv_gt : (6 : ℝ) / 13 < (efGeodesicDeriv M τ).1 := by
      change (6 : ℝ) / 13 < efQ M τ / (1 + efQ M τ)
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hv_le : (efGeodesicDeriv M τ).1 ≤ 1 / 2 := by
      change efQ M τ / (1 + efQ M τ) ≤ 1 / 2
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact ⟨hv_d, hr_d, hv_dd, hr_dd, hunit, henergy, hr_gt, hr_le, hv_gt, hv_le⟩
  have hv_mvt : ∀ τ, 0 ≤ τ → τ ≤ M / 3 →
      v_H + (6 / 13 : ℝ) * τ ≤ (efGeodesic M v_H τ).1 ∧
      (efGeodesic M v_H τ).1 ≤ v_H + (1 / 2 : ℝ) * τ := by
    intro τ hτ0 hτ_hi
    have hv_cont : ContinuousOn (fun t => (efGeodesic M v_H t).1) (Set.Icc 0 τ) := fun t ht =>
      ((hgeo_base t ht.1 (ht.2.trans hτ_hi)).1).continuousAt.continuousWithinAt
    have hv_diff : ∀ t ∈ Set.Ioo 0 τ,
        HasDerivAt (fun s => (efGeodesic M v_H s).1) (efGeodesicDeriv M t).1 t := fun t ht =>
      (hgeo_base t (le_of_lt ht.1) ((le_of_lt ht.2).trans hτ_hi)).1
    by_cases hτ_eq : τ = 0
    · subst hτ_eq; simp [hinit.1]
    · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_eq)
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => (efGeodesic M v_H t).1)
        (fun t => (efGeodesicDeriv M t).1) hτ_pos hv_cont hv_diff
      have hc_props := hgeo_base c (le_of_lt hc.1) ((le_of_lt hc.2).trans hτ_hi)
      rw [show (efGeodesic M v_H 0).1 = v_H by rw [hinit.1], sub_zero] at hmv
      have hdiff_eq : (efGeodesic M v_H τ).1 - v_H = (efGeodesicDeriv M c).1 * τ := by
        rw [eq_div_iff (ne_of_gt hτ_pos)] at hmv; linarith
      constructor <;> nlinarith [hc_props.2.2.2.2.2.2.2.2.1, hc_props.2.2.2.2.2.2.2.2.2]
  have hs_deriv_gt : ∀ τ, 0 ≤ τ → τ ≤ M / 3 →
      let p := efGeodesic M v_H τ
      let q := efQ M τ
      (1 : ℝ) / 8 < q * (1 + q) * Real.exp ((v_H - 8 * M - p.1) / (4 * M) + p.2 / (2 * M) - 1) := by
    intro τ hτ0 hτ_hi
    dsimp only
    obtain ⟨hq_gt, _⟩ := efQ_bounds hM hτ0 hτ_hi
    have hprops := hgeo_base τ hτ0 hτ_hi
    have hv_hi := (hv_mvt τ hτ0 hτ_hi).2
    have hv_bound : (efGeodesic M v_H τ).1 - v_H ≤ M / 6 := by linarith
    have hexp_arg : -(55 : ℝ) / 24 ≤
        (v_H - 8 * M - (efGeodesic M v_H τ).1) / (4 * M) + (efGeodesic M v_H τ).2 / (2 * M) - 1 := by
      have h1 : (v_H - 8 * M - (efGeodesic M v_H τ).1) / (4 * M) ≥ -2 - 1 / 24 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < 4 * M)]
        linarith
      have h2 : (efGeodesic M v_H τ).2 / (2 * M) ≥ 3 / 4 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity : 0 < 2 * M)]
        linarith [hprops.2.2.2.2.2.2.1]
      linarith
    have hexp_gt : (1 : ℝ) / 12 <
        Real.exp ((v_H - 8 * M - (efGeodesic M v_H τ).1) / (4 * M) +
          (efGeodesic M v_H τ).2 / (2 * M) - 1) :=
      lt_of_lt_of_le exp_neg_55_div_24_gt (Real.exp_le_exp.mpr hexp_arg)
    have hq_prod : (78 : ℝ) / 49 < efQ M τ * (1 + efQ M τ) := by nlinarith
    nlinarith
  have hgeo_props : ∀ τ, 0 ≤ τ → τ ≤ M / 3 →
      HasDerivAt (fun t => (efGeodesic M v_H t).1) (efGeodesicDeriv M τ).1 τ ∧
      HasDerivAt (fun t => (efGeodesic M v_H t).2) (efGeodesicDeriv M τ).2 τ ∧
      HasDerivAt (fun t => (efGeodesicDeriv M t).1)
        (-(M / (efGeodesic M v_H τ).2 ^ 2) * (efGeodesicDeriv M τ).1 ^ 2) τ ∧
      HasDerivAt (fun t => (efGeodesicDeriv M t).2)
        (-((1 - 2 * M / (efGeodesic M v_H τ).2) * (M / (efGeodesic M v_H τ).2 ^ 2) *
          (efGeodesicDeriv M τ).1 ^ 2 -
          2 * (M / (efGeodesic M v_H τ).2 ^ 2) * (efGeodesicDeriv M τ).1 *
            (efGeodesicDeriv M τ).2)) τ ∧
      efMetric11 M (efGeodesic M v_H τ).2 (efGeodesicDeriv M τ) (efGeodesicDeriv M τ) = -1 ∧
      -efMetric11 M (efGeodesic M v_H τ).2 (1, 0) (efGeodesicDeriv M τ) = 1 ∧
      (3 / 2 : ℝ) * M < (efGeodesic M v_H τ).2 ∧
      (efGeodesic M v_H τ).2 ≤ 2 * M ∧
      (6 : ℝ) / 13 < (efGeodesicDeriv M τ).1 ∧
      (efGeodesicDeriv M τ).1 ≤ 1 / 2 ∧
      ∃ s', HasDerivAt (efOutgoingNull M v_H) s' τ ∧ (1 : ℝ) / 8 < s' := by
    intro τ hτ0 hτ_hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hgeo_base τ hτ0 hτ_hi
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      _, hasDerivAt_efOutgoingNull (v_H := v_H) hM hτ_hi, hs_deriv_gt τ hτ0 hτ_hi⟩
  have hs_M5_gt : M / 40 < efOutgoingNull M v_H (M / 5) := by
    have hpos : (0 : ℝ) < M / 5 := by linarith
    have hle3 : M / 5 ≤ M / 3 := by linarith
    have hs_cont : ContinuousOn (efOutgoingNull M v_H) (Set.Icc 0 (M / 5)) := fun t ht =>
      (hasDerivAt_efOutgoingNull (v_H := v_H) hM (ht.2.trans hle3)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (efOutgoingNull M v_H)
      (fun t => efQ M t * (1 + efQ M t) *
        Real.exp ((v_H - 8 * M - (efGeodesic M v_H t).1) / (4 * M) +
          (efGeodesic M v_H t).2 / (2 * M) - 1))
      hpos hs_cont (fun t ht => hasDerivAt_efOutgoingNull hM ((le_of_lt ht.2).trans hle3))
    rw [hinit.2, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hmv
    have hgt := hs_deriv_gt c (le_of_lt hc.1) ((le_of_lt hc.2).trans hle3)
    nlinarith
  have hτA_ex : ∃ τ_A, 0 ≤ τ_A ∧ τ_A < M / 5 ∧ efOutgoingNull M v_H τ_A = T_A := by
    have hle3 : M / 5 ≤ M / 3 := by linarith
    have hs_cont : ContinuousOn (efOutgoingNull M v_H) (Set.Icc 0 (M / 5)) := fun t ht =>
      (hasDerivAt_efOutgoingNull (v_H := v_H) hM (ht.2.trans hle3)).continuousAt.continuousWithinAt
    have hmem : T_A ∈ Set.Icc (efOutgoingNull M v_H 0) (efOutgoingNull M v_H (M / 5)) :=
      ⟨by rw [hinit.2]; exact hTA0, le_of_lt (lt_trans hTA hs_M5_gt)⟩
    obtain ⟨τ_A, hτA_mem, hτA_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ M / 5) hs_cont hmem
    have hτA_lt : τ_A < M / 5 := lt_of_le_of_ne hτA_mem.2 fun heq => by
      rw [heq] at hτA_eq; linarith
    exact ⟨τ_A, hτA_mem.1, hτA_lt, hτA_eq⟩
  have hτB_ex : ∃ τ_B, 0 ≤ τ_B ∧ τ_B < 13 * M / 2400 ∧ (efGeodesic M v_H τ_B).1 = v_B := by
    have hle3 : 13 * M / 2400 ≤ M / 3 := by linarith
    have hv_cont : ContinuousOn (fun t => (efGeodesic M v_H t).1) (Set.Icc 0 (13 * M / 2400)) :=
      fun t ht => ((hgeo_base t ht.1 (ht.2.trans hle3)).1).continuousAt.continuousWithinAt
    have hv_hi_val : v_H + M / 400 ≤ (efGeodesic M v_H (13 * M / 2400)).1 := by
      have h := (hv_mvt (13 * M / 2400) (by linarith) hle3).1
      linarith
    have hmem : v_B ∈ Set.Icc (efGeodesic M v_H 0).1 (efGeodesic M v_H (13 * M / 2400)).1 :=
      ⟨by rw [hinit.1]; exact hvB0, le_of_lt (lt_of_lt_of_le hvB hv_hi_val)⟩
    obtain ⟨τ_B, hτB_mem, hτB_eq⟩ :=
      intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 13 * M / 2400) hv_cont hmem
    have hτB_lt : τ_B < 13 * M / 2400 := lt_of_le_of_ne hτB_mem.2 fun heq => by
      rw [heq] at hτB_eq; linarith
    exact ⟨τ_B, hτB_mem.1, hτB_lt, hτB_eq⟩
  obtain ⟨τ_A, hτA0, hτA_lt, hτA_eq⟩ := hτA_ex
  obtain ⟨τ_B, hτB0, hτB_lt, hτB_eq⟩ := hτB_ex
  let τ_complete : ℝ := max τ_A τ_B + τ_proc
  have hmax_lt : max τ_A τ_B < M / 5 := max_lt hτA_lt (by linarith)
  have hcomp_nn : 0 ≤ τ_complete := by
    dsimp only [τ_complete]
    have : 0 ≤ max τ_A τ_B := le_trans hτA0 (le_max_left _ _)
    linarith
  have hcomp_lt : τ_complete < (21 / 100 : ℝ) * M := by
    dsimp only [τ_complete]; linarith
  have hcomp_le3 : τ_complete ≤ M / 3 := by linarith
  have hint : (∫ u in (0 : ℝ)..τ_complete,
      Real.sqrt (-efMetric11 M (efGeodesic M v_H u).2
        (efGeodesicDeriv M u) (efGeodesicDeriv M u))) = τ_complete := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) τ_complete,
        Real.sqrt (-efMetric11 M (efGeodesic M v_H u).2
          (efGeodesicDeriv M u) (efGeodesicDeriv M u)) = 1 := by
      intro u hu
      rw [Set.uIcc_of_le hcomp_nn] at hu
      have hunit := (efMetric11_unit_timelike_and_energy (v_H := v_H) hM
        (hu.2.trans hcomp_le3)).1
      rw [hunit]; norm_num
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one]
  have hnorm_lt : τ_complete / M < 21 / 100 := by
    rw [div_lt_iff₀ hM]; linarith
  have hk10 := fourD_early_bell_k10_and_proper_time ρ E_yes hE0 hE1 e_cap e_impl hcap himpl hp_yes
    M (τ_complete / M) hM hnorm_lt
  refine ⟨hinit, hgeo_props, τ_A, τ_B, hτA0, hτA_lt, hτA_eq, hτB0, hτB_lt, hτB_eq,
    hcomp_nn, hcomp_lt, hint, by rw [hint]; exact hcomp_lt,
    hk10.1.2.2, hk10.2.1.1, hk10.2.1.2.1, hk10.2.1.2.2.2, hk10.2.2.1⟩

/-! ============================================================================
### Part A2: Concrete 6-Wire Physical Protocol (`Fin 6`) & Comparison Returns
============================================================================ -/

/-- Named wire indices on the 6-wire physical carrier `Fin 6`:
`0 = B`, `1 = flagB`, `2 = F` (formation qubit), `3 = D` (diary), `4 = A`, `5 = flagA`. -/
def wire6B : Fin 6 := 0
def wire6FlagB : Fin 6 := 1
def wire6F : Fin 6 := 2
def wire6D : Fin 6 := 3
def wire6A : Fin 6 := 4
def wire6FlagA : Fin 6 := 5

/-- Single-qubit native gates used in the 6-wire physical protocol (`Z` and Hadamard `H`). -/
inductive SixWireGate
  | pauliZ
  | hadamard
  deriving DecidableEq

/-- Elementary operations of the bounded 6-wire + 1-ancilla physical protocol
(`prop:realizations` (i), `app_j.tex:154-161`):
`freshAncillaReset`, `nativeGateAnc`, and `nativeMeasureAnc` act EXCLUSIVELY on the distinct
fresh native ancilla qubit `Anc` (never resetting or disturbing logical wire `D` or its
entanglement with an external reference `Ref`). -/
inductive SixWireOp
  | releasePort (w : Fin 6)
  | nativeGate (g : SixWireGate) (target : Fin 6)
  | nativeMeasure (target : Fin 6)
  | freshAncillaReset
  | nativeGateAnc (g : SixWireGate)
  | nativeMeasureAnc
  | infallerParityCheck
  deriving DecidableEq

/-- First 13 chronological operations of the Realization 1 protocol on the 6 logical ports plus
1 distinct fresh native ancilla wire, preceding the final infaller Pauli-parity check:
releases all six logical ports in order `B, flagB, F, D, A, flagA`, resets and processes ONLY
the distinct scratch ancilla `Anc` (`freshAncillaReset`, `H_Anc`, `measure_Anc`), applies
`Z_B`, `Z_F`, `measure_F`, `Z_A`, and leaves the diary wire `D` (and any external reference `Ref`
entangled with `D`) completely untouched. -/
def realization1PreCheckWord : List SixWireOp :=
  [ .releasePort wire6B,
    .releasePort wire6FlagB,
    .freshAncillaReset,
    .nativeGate .pauliZ wire6B,
    .releasePort wire6F,
    .nativeGate .pauliZ wire6F,
    .releasePort wire6D,
    .nativeGateAnc .hadamard,
    .nativeMeasure wire6F,
    .releasePort wire6A,
    .releasePort wire6FlagA,
    .nativeGate .pauliZ wire6A,
    .nativeMeasureAnc ]

/-- Concrete 14-step admitted word on `Fin 6` wires (`length = 14 ≤ 16`): executes all 13
pre-check operations in chronological order followed by `.infallerParityCheck`. -/
def realization1ProtocolWord : List SixWireOp :=
  realization1PreCheckWord ++ [.infallerParityCheck]

/-- Resource summary of a bounded 6-wire physical protocol. -/
structure BoundedSixWireProtocol where
  formationQubits : ℕ
  word : List SixWireOp

/-- Concrete bounded 6-wire protocol instance for Realization 1 (`1` formation qubit,
`1` fresh native ancilla, `14 ≤ 16` steps). -/
def realization1Protocol : BoundedSixWireProtocol where
  formationQubits := 1
  word := realization1ProtocolWord

/-- Literal coordinate equivalence `Basis (Fin 6) ≃ FilteredPortSource.Ports × (Qubit × Qubit)`
mapping `b ↦ (((b A, b B), (b flagA, b flagB)), (b F, b D))` with no basis change. -/
def sixWireEquiv : Basis (Fin 6) ≃ FilteredPortSource.Ports × (Qubit × Qubit) where
  toFun b := (((b wire6A, b wire6B), (b wire6FlagA, b wire6FlagB)), (b wire6F, b wire6D))
  invFun p i :=
    match i with
    | ⟨0, _⟩ => p.1.1.2
    | ⟨1, _⟩ => p.1.2.2
    | ⟨2, _⟩ => p.2.1
    | ⟨3, _⟩ => p.2.2
    | ⟨4, _⟩ => p.1.1.1
    | ⟨5, _⟩ => p.1.2.1
  left_inv b := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, ⟨fa, fb⟩⟩, ⟨f, d⟩⟩
    rfl

/-- Product density on `Basis (Fin 6)` placing `ρ_P` on `(A, B, flagA, flagB)`, `ρ_F` on `F`,
and `ρ_D` on `D` in `sixWireEquiv` coordinates. -/
def sixWireProdDensity (ρ_P : Density FilteredPortSource.Ports)
    (ρ_F ρ_D : Density Qubit) : Density (Basis (Fin 6)) :=
  (ρ_P.tensor (ρ_F.tensor ρ_D)).reindex sixWireEquiv.symm

/-- Concrete 6-wire comparison density on `Basis (Fin 6)` carrying `FilteredPortSource.source`
on `(A, B, flagA, flagB)`, an arbitrary formation density `ρ_F` on `F`, and the Choi-diary
marginal `(bellDensity Qubit).marginalRight` on `D`. -/
def sixWireComparisonDensity (ρ_F : Density Qubit) : Density (Basis (Fin 6)) :=
  sixWireProdDensity FilteredPortSource.source ρ_F (Evaporation.bellDensity Qubit).marginalRight

/-- Failed-flag Bell control density on `Basis (Fin 6)`: exact Bell pair `|Φ⁺⟩⟨Φ⁺|` on `(A, B)`
paired with failed flags `|11⟩⟨11|` on `(flagA, flagB)` (`0 = success, 1 = failure` matching
`FilteredPortSource.source`), arbitrary `ρ_F` on `F`, and maximally mixed diary on `D`. -/
def sixWireFailedFlagBellDensity (ρ_F : Density Qubit) : Density (Basis (Fin 6)) :=
  sixWireProdDensity
    ((Evaporation.bellDensity Qubit).tensor (basisState ((1, 1) : FilteredPortSource.Flags)))
    ρ_F (Evaporation.bellDensity Qubit).marginalRight

/-- Literal chart isolating `(A, B)` from the remaining four wires `(flagA, flagB, F, D)`. -/
def sixWireABChart :
    Basis (Fin 6) ≃ (Qubit × Qubit) × ((Qubit × Qubit) × (Qubit × Qubit)) :=
  sixWireEquiv.trans (Equiv.prodAssoc _ _ _)

/-- Literal chart isolating `(B, flagB)` from `(A, flagA, F, D)`. -/
def sixWireEarlyBChart :
    Basis (Fin 6) ≃ (Qubit × Qubit) × ((Qubit × Qubit) × (Qubit × Qubit)) :=
  sixWireEquiv.trans ((Equiv.prodCongr FilteredPortSource.bChart (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

/-- Literal chart isolating `((B, flagB), D)` from `((A, flagA), F)`. -/
def sixWireLateBChart :
    Basis (Fin 6) ≃ ((Qubit × Qubit) × Qubit) × ((Qubit × Qubit) × Qubit) :=
  sixWireEquiv.trans ((Equiv.prodCongr FilteredPortSource.bChart (Equiv.prodComm Qubit Qubit)).trans
    (Equiv.prodProdProdComm _ _ _ _))

/-- Apply any trace-preserving finite Kraus family `K : ι → Matrix α α ℂ` (`∑ i, (K i)ᴴ * K i = 1`)
to a normalized density `ρ : Density α`, producing a normalized density on `α`. -/
def applyKrausChannel {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (K : ι → Matrix α α ℂ) (hK : ∑ i : ι, (K i)ᴴ * K i = 1) (ρ : Density α) : Density α where
  matrix := ∑ i : ι, K i * ρ.matrix * (K i)ᴴ
  positive := Matrix.posSemidef_sum Finset.univ fun i _ =>
    ρ.positive.mul_mul_conjTranspose_same (K i)
  trace_one := by
    have hstep : ∀ i : ι, (K i * ρ.matrix * (K i)ᴴ).trace = ((K i)ᴴ * K i * ρ.matrix).trace :=
      fun i => Matrix.trace_mul_cycle _ _ _
    rw [Matrix.trace_sum]
    simp_rw [hstep, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]
    exact ρ.trace_one

/-- Single-qubit Pauli `Z`, Hadamard `H`, computational projectors, reset Kraus family,
and non-selective `Z`-measurement Kraus family on `Qubit`. -/
def qubitZ : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal fun a => if a = 0 then (1 : ℂ) else -1

def qubitH : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a b =>
    if a = 1 ∧ b = 1 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

def qubitGateMatrix : SixWireGate → Matrix Qubit Qubit ℂ
  | .pauliZ => qubitZ
  | .hadamard => qubitH

def qubitProj0 : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a b => if a = 0 ∧ b = 0 then 1 else 0

def qubitProj1 : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a b => if a = 1 ∧ b = 1 then 1 else 0

def qubitResetKraus : Fin 2 → Matrix Qubit Qubit ℂ
  | ⟨0, _⟩ => qubitProj0
  | ⟨1, _⟩ => Matrix.of fun a b => if a = 0 ∧ b = 1 then 1 else 0

def qubitMeasKraus : Fin 2 → Matrix Qubit Qubit ℂ
  | ⟨0, _⟩ => qubitProj0
  | ⟨1, _⟩ => qubitProj1

private theorem inv_sqrt_two_mul_self_c :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem qubitZ_unitary : qubitZᴴ * qubitZ = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [qubitZ, Matrix.mul_apply, Matrix.diagonal]

private theorem qubitH_unitary : qubitHᴴ * qubitH = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    norm_num [qubitH, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      inv_sqrt_two_mul_self_c]

private theorem qubitGateMatrix_unitary (g : SixWireGate) :
    (qubitGateMatrix g)ᴴ * qubitGateMatrix g = 1 := by
  cases g
  · exact qubitZ_unitary
  · exact qubitH_unitary

private theorem qubitResetKraus_complete :
    ∑ k : Fin 2, (qubitResetKraus k)ᴴ * qubitResetKraus k = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [qubitResetKraus, qubitProj0, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

private theorem qubitMeasKraus_complete :
    ∑ k : Fin 2, (qubitMeasKraus k)ᴴ * qubitMeasKraus k = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [qubitMeasKraus, qubitProj0, qubitProj1, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

/-- Non-selective computational `Z`-measurement CPTP channel on a single qubit. -/
def qubitDephaseZ (ρ : Density Qubit) : Density Qubit :=
  applyKrausChannel qubitMeasKraus qubitMeasKraus_complete ρ

private theorem qubitReset_eq_zero (ρ : Density Qubit) :
    applyKrausChannel qubitResetKraus qubitResetKraus_complete ρ = basisState (0 : Qubit) := by
  apply density_ext
  ext a b
  have htr : ρ.matrix 0 0 + ρ.matrix 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using ρ.trace_one
  fin_cases a <;> fin_cases b <;>
    simp [applyKrausChannel, qubitResetKraus, qubitProj0, basisState, Density.pure,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, htr]

private theorem qubitMeas_hadamard_zero :
    qubitDephaseZ (applyKrausChannel (fun _ : Unit => qubitH)
      (by simpa using qubitH_unitary) (basisState (0 : Qubit))) =
      (Evaporation.bellDensity Qubit).marginalRight := by
  apply density_ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qubitDephaseZ, applyKrausChannel, qubitMeasKraus, qubitProj0, qubitProj1, qubitH,
      basisState, Density.pure, Density.marginalRight, partialTraceRight,
      Evaporation.bellDensity, Evaporation.bellKet, Evaporation.bellCoefficient,
      Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, inv_sqrt_two_mul_self_c]

private theorem qubitDephaseZ_conj_Z (ρ : Density Qubit) :
    qubitDephaseZ (applyKrausChannel (fun _ : Unit => qubitZ)
      (by simpa using qubitZ_unitary) ρ) = qubitDephaseZ ρ := by
  apply density_ext
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [qubitDephaseZ, applyKrausChannel, qubitMeasKraus, qubitProj0, qubitProj1, qubitZ,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal, Fin.sum_univ_two]

/-- Lift a single-qubit matrix `A` onto wire `w : Fin 6` of `Basis (Fin 6)` (acting as identity
on the other five wires). -/
def liftWireOp (w : Fin 6) (A : Matrix Qubit Qubit ℂ) :
    Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ :=
  Matrix.of fun x y => if ∀ i, i ≠ w → x i = y i then A (x w) (y w) else 0

private theorem sum_eq_add_two {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a b : α) (hab : a ≠ b) (f : α → β) (h0 : ∀ x, x ≠ a → x ≠ b → f x = 0) :
    ∑ x : α, f x = f a + f b := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset α))]
  · rw [Finset.sum_pair hab]
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact h0 x hx.1 hx.2

private theorem liftWireOp_conjTranspose (w : Fin 6) (A : Matrix Qubit Qubit ℂ) :
    (liftWireOp w A)ᴴ = liftWireOp w Aᴴ := by
  ext x y
  simp only [liftWireOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ i, i ≠ w → y i = x i) ↔ (∀ i, i ≠ w → x i = y i) :=
    ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
  by_cases h : ∀ i, i ≠ w → x i = y i
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private theorem qubit_eq_zero_or_one (q : Qubit) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private theorem liftWireOp_mul (w : Fin 6) (A B : Matrix Qubit Qubit ℂ) :
    liftWireOp w A * liftWireOp w B = liftWireOp w (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, liftWireOp, Matrix.of_apply]
  by_cases hxy : ∀ i, i ≠ w → x i = y i
  · rw [if_pos hxy]
    let z0 : Basis (Fin 6) := Function.update x w 0
    let z1 : Basis (Fin 6) := Function.update x w 1
    have hne : z0 ≠ z1 := fun h => by
      have hval := congrFun h w
      simp [z0, z1] at hval
    have hzero : ∀ z : Basis (Fin 6), z ≠ z0 → z ≠ z1 →
        (if ∀ i, i ≠ w → x i = z i then A (x w) (z w) else 0) *
          (if ∀ i, i ≠ w → z i = y i then B (z w) (y w) else 0) = 0 := by
      intro z hz0 hz1
      by_cases hxz : ∀ i, i ≠ w → x i = z i
      · exfalso
        rcases qubit_eq_zero_or_one (z w) with h0 | h1
        · apply hz0; funext i; by_cases hi : i = w
          · subst hi; simp [z0, h0]
          · simp [z0, hi, (hxz i hi).symm]
        · apply hz1; funext i; by_cases hi : i = w
          · subst hi; simp [z1, h1]
          · simp [z1, hi, (hxz i hi).symm]
      · rw [if_neg hxz, zero_mul]
    rw [sum_eq_add_two z0 z1 hne _ hzero]
    have hx0 : ∀ i, i ≠ w → x i = z0 i := fun i hi => by simp [z0, hi]
    have h0y : ∀ i, i ≠ w → z0 i = y i := fun i hi => by simp [z0, hi, hxy i hi]
    have hx1 : ∀ i, i ≠ w → x i = z1 i := fun i hi => by simp [z1, hi]
    have h1y : ∀ i, i ≠ w → z1 i = y i := fun i hi => by simp [z1, hi, hxy i hi]
    rw [if_pos hx0, if_pos h0y, if_pos hx1, if_pos h1y]
    simp [z0, z1, Fin.sum_univ_two]
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ i, i ≠ w → x i = z i
    · have hzy : ¬(∀ i, i ≠ w → z i = y i) := fun hzy =>
        hxy fun i hi => (hxz i hi).trans (hzy i hi)
      rw [if_neg hzy, mul_zero]
    · rw [if_neg hxz, zero_mul]

private theorem liftWireOp_one (w : Fin 6) : liftWireOp w (1 : Matrix Qubit Qubit ℂ) = 1 := by
  ext x y
  simp only [liftWireOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    by_cases hoth : ∀ i, i ≠ w → x i = y i
    · rw [if_pos hoth]
      have hne : x w ≠ y w := fun hw => hxy (funext fun i => by
        by_cases hi : i = w
        · subst hi; exact hw
        · exact hoth i hi)
      rw [if_neg hne]
    · rw [if_neg hoth]

private theorem liftWireOp_kraus_complete {ι : Type*} [Fintype ι] (w : Fin 6)
    (K : ι → Matrix Qubit Qubit ℂ) (hK : ∑ k : ι, (K k)ᴴ * K k = 1) :
    ∑ k : ι, (liftWireOp w (K k))ᴴ * liftWireOp w (K k) = 1 := by
  simp_rw [liftWireOp_conjTranspose, liftWireOp_mul]
  rw [← liftWireOp_one w, ← hK]
  ext x y
  simp only [Matrix.sum_apply, liftWireOp, Matrix.of_apply]
  by_cases h : ∀ i, i ≠ w → x i = y i
  · simp only [if_pos h]
  · simp only [if_neg h, Finset.sum_const_zero]

private theorem liftWireOp_unitary_complete (w : Fin 6) (U : Matrix Qubit Qubit ℂ)
    (hU : Uᴴ * U = 1) :
    ∑ _ : Unit, (liftWireOp w U)ᴴ * liftWireOp w U = 1 := by
  simpa using liftWireOp_kraus_complete w (fun _ : Unit => U) (by simpa using hU)

/-- Lift of the 16-outcome private-bank Pauli-parity Kraus operator `privateBankParityKraus idx`
onto wires `(wire6A, wire6B)` of the full 6-wire space `Basis (Fin 6)` via `sixWireABChart`
as `K_idx ⊗ I_4`. -/
def sixWireParityKraus (idx : (Qubit × Qubit) × (Qubit × Qubit)) :
    Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ :=
  (privateBankParityKraus idx ⊗ₖ
    (1 : Matrix ((Qubit × Qubit) × (Qubit × Qubit))
      ((Qubit × Qubit) × (Qubit × Qubit)) ℂ)).submatrix
    sixWireABChart sixWireABChart

/-- Post-measurement unnormalized branch density `K_lift(idx) * ρ * K_lift(idx)ᴴ` of the lifted
16-outcome infaller Pauli-parity check acting on `Basis (Fin 6)`. -/
def sixWireParityCheckBranch (idx : (Qubit × Qubit) × (Qubit × Qubit))
    (ρ : Density (Basis (Fin 6))) : Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ :=
  sixWireParityKraus idx * ρ.matrix * (sixWireParityKraus idx)ᴴ

/-- Flag-gated 4-branch YES Kraus operators (`s = (0, 0)`, `flagA = 0, flagB = 0`, matching
`FilteredPortSource.source`'s convention `0 = success, 1 = failure` and `s04.tex:354-356`) on
`Basis (Fin 6)`. -/
def sixWireFlagGatedYesKraus (r : Qubit × Qubit) :
    Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ :=
  ((privateBankParityKraus ((0, 0), r) ⊗ₖ
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix) ⊗ₖ
    (1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)).submatrix
    sixWireEquiv sixWireEquiv

/-- Flag-gated completed early Bell-YES effect on `Basis (Fin 6)`:
`Π_{0,0}^{AB} ⊗ |00⟩⟨00|_{flagA,flagB} ⊗ I_{FD}` in `sixWireEquiv` coordinates
(`0 = success, 1 = failure` matching `FilteredPortSource.source` and `s04.tex:354-356`). -/
def sixWireFlagGatedBellYes : Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ :=
  (((Evaporation.bellDensity Qubit).matrix ⊗ₖ
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix) ⊗ₖ
    (1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)).submatrix
    sixWireEquiv sixWireEquiv

/-- Semantic binding of `SixWireOp.infallerParityCheck` to the lifted 16-outcome Pauli-parity
Kraus instrument `sixWireParityKraus` on `Basis (Fin 6)`. -/
def sixWireParityInstrument (op : SixWireOp) :
    Option (((Qubit × Qubit) × (Qubit × Qubit)) → Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ) :=
  match op with
  | .infallerParityCheck => some sixWireParityKraus
  | _ => none

private theorem submatrix_mul_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun w => A (e x) w * B w (e y)

private theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun w => A w w

private theorem trace_kronecker_one_mul {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (X : Matrix A A ℂ) (M : Matrix (A × B) (A × B) ℂ) :
    ((X ⊗ₖ (1 : Matrix B B ℂ)) * M).trace = (X * partialTraceRight M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, partialTraceRight, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Finset.sum_ite_eq, Finset.mem_univ]

private theorem sixWireParityKraus_herm (idx : (Qubit × Qubit) × (Qubit × Qubit)) :
    (sixWireParityKraus idx)ᴴ = sixWireParityKraus idx := by
  have hkraus := realization1_pauli_parity_kraus_complete
  ext x y
  simp only [sixWireParityKraus, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
  have hK : star (privateBankParityKraus idx (sixWireABChart y).1 (sixWireABChart x).1) =
      privateBankParityKraus idx (sixWireABChart x).1 (sixWireABChart y).1 := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (hkraus.2.2.2.2.2.1 idx) (sixWireABChart x).1) (sixWireABChart y).1
  rw [hK]
  by_cases h2 : (sixWireABChart x).2 = (sixWireABChart y).2
  · simp [h2, mul_comm]
  · have h2' : (sixWireABChart y).2 ≠ (sixWireABChart x).2 := Ne.symm h2
    simp [h2, h2']

private theorem sixWireParityKraus_mul (idx : (Qubit × Qubit) × (Qubit × Qubit)) :
    (sixWireParityKraus idx)ᴴ * sixWireParityKraus idx =
      (((privateBankParityKraus idx)ᴴ * privateBankParityKraus idx) ⊗ₖ
        (1 : Matrix ((Qubit × Qubit) × (Qubit × Qubit))
          ((Qubit × Qubit) × (Qubit × Qubit)) ℂ)).submatrix
        sixWireABChart sixWireABChart := by
  have hkraus := realization1_pauli_parity_kraus_complete
  rw [sixWireParityKraus_herm idx]
  unfold sixWireParityKraus
  rw [submatrix_mul_submatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hkraus.2.2.2.2.2.1 idx]

private theorem sixWireParityKraus_complete :
    ∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      (sixWireParityKraus idx)ᴴ * sixWireParityKraus idx = 1 := by
  have hkraus := realization1_pauli_parity_kraus_complete
  simp_rw [sixWireParityKraus_mul]
  ext x y
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [← Finset.sum_mul]
  have hsum : (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      ((privateBankParityKraus idx)ᴴ * privateBankParityKraus idx)
        (sixWireABChart x).1 (sixWireABChart y).1) =
      if (sixWireABChart x).1 = (sixWireABChart y).1 then 1 else 0 := by
    have h := congrFun (congrFun hkraus.2.2.2.2.2.2.1 (sixWireABChart x).1) (sixWireABChart y).1
    simpa [Matrix.sum_apply, Matrix.one_apply] using h
  rw [hsum]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : sixWireABChart x ≠ sixWireABChart y := fun h => hxy (sixWireABChart.injective h)
    rw [if_neg hxy]
    by_cases h1 : (sixWireABChart x).1 = (sixWireABChart y).1
    · have h2 : (sixWireABChart x).2 ≠ (sixWireABChart y).2 := fun h2 =>
        hne (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

/-- Enlarged physical execution carrier `(Basis (Fin 6) × Qubit) × Qubit`:
the 6 logical ports (`B, flagB, F, D, A, flagA`), PLUS 1 distinct fresh native ancilla qubit `Anc`
(`app_j.tex:155`), PLUS 1 untouched external diary reference qubit `Ref` (allowing arbitrary
entanglement `ρ_DR` between `D` and `Ref`). -/
abbrev SixWireAncRef := (Basis (Fin 6) × Qubit) × Qubit

/-- Literal coordinate equivalence rearranging `SixWireAncRef = ((Fin 6 → Qubit) × Anc) × Ref` into
`(Ports × F) × ((D × Ref) × Anc)` with no basis change. -/
def sixWireAncRefEquiv :
    SixWireAncRef ≃ (FilteredPortSource.Ports × Qubit) × ((Qubit × Qubit) × Qubit) where
  toFun x :=
    ((((x.1.1 wire6A, x.1.1 wire6B), (x.1.1 wire6FlagA, x.1.1 wire6FlagB)), x.1.1 wire6F),
      ((x.1.1 wire6D, x.2), x.1.2))
  invFun p :=
    ((fun i =>
      match i with
      | ⟨0, _⟩ => p.1.1.1.2
      | ⟨1, _⟩ => p.1.1.2.2
      | ⟨2, _⟩ => p.1.2
      | ⟨3, _⟩ => p.2.1.1
      | ⟨4, _⟩ => p.1.1.1.1
      | ⟨5, _⟩ => p.1.1.2.1, p.2.2), p.2.1.2)
  left_inv x := by
    rcases x with ⟨⟨b, anc⟩, ref⟩
    dsimp only
    congr 1
    congr 1
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨⟨a, b⟩, ⟨fa, fb⟩⟩, f⟩, ⟨⟨d, ref⟩, anc⟩⟩
    rfl

/-- Literal chart isolating the 6 logical ports `Basis (Fin 6)` from `(Anc, Ref)`. -/
def sixWirePortsChart : SixWireAncRef ≃ Basis (Fin 6) × (Qubit × Qubit) :=
  Equiv.prodAssoc (Basis (Fin 6)) Qubit Qubit

/-- Literal chart isolating the entangled diary-reference pair `(D, Ref)` from `((Ports, F), Anc)`. -/
def sixWireDRChart :
    SixWireAncRef ≃ (Qubit × Qubit) × (Qubit × (FilteredPortSource.Ports × Qubit)) :=
  sixWireAncRefEquiv.trans ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _))

/-- Product density on `SixWireAncRef` carrying `ρ_P` on `(A, B, flagA, flagB)`, `ρ_F` on `F`,
an arbitrary (possibly maximally entangled) diary-reference density `ρ_DR` on `(D, Ref)`, and
`ρ_Anc` on the distinct scratch ancilla `Anc`. -/
def sixWireFullDensity (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) : Density SixWireAncRef :=
  ((ρ_P.tensor ρ_F).tensor (ρ_DR.tensor ρ_Anc)).reindex sixWireAncRefEquiv.symm

/-- Lift an operator on the 6 logical ports `Basis (Fin 6)` to `SixWireAncRef`, acting as identity
on both the distinct scratch ancilla `Anc` and the external diary reference `Ref`. -/
def liftPort6Op (M : Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ) :
    Matrix SixWireAncRef SixWireAncRef ℂ :=
  (M ⊗ₖ (1 : Matrix Qubit Qubit ℂ)) ⊗ₖ (1 : Matrix Qubit Qubit ℂ)

/-- Lift a single-qubit operator onto the distinct fresh native ancilla `Anc` of `SixWireAncRef`,
acting as identity on ALL 6 logical ports (including `wire6D`) and on the external reference `Ref`. -/
def liftAncOp (A : Matrix Qubit Qubit ℂ) : Matrix SixWireAncRef SixWireAncRef ℂ :=
  ((1 : Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ) ⊗ₖ A) ⊗ₖ (1 : Matrix Qubit Qubit ℂ)

private theorem kronecker_conjTranspose {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    (M ⊗ₖ N)ᴴ = Mᴴ ⊗ₖ Nᴴ := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

private theorem liftPort6Op_kraus_complete {ι : Type*} [Fintype ι]
    (K : ι → Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ)
    (hK : ∑ i : ι, (K i)ᴴ * K i = 1) :
    ∑ i : ι, (liftPort6Op (K i))ᴴ * liftPort6Op (K i) = 1 := by
  have hmul : ∀ i : ι, (liftPort6Op (K i))ᴴ * liftPort6Op (K i) =
      (((K i)ᴴ * K i) ⊗ₖ (1 : Matrix Qubit Qubit ℂ)) ⊗ₖ (1 : Matrix Qubit Qubit ℂ) := by
    intro i
    unfold liftPort6Op
    rw [kronecker_conjTranspose, kronecker_conjTranspose,
      Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  simp_rw [hmul]
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hsum : (∑ i : ι, ((K i)ᴴ * K i) x y) = if x = y then 1 else 0 := by
    simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun (congrFun hK x) y
  rw [hsum]
  by_cases hxy : x = y <;> by_cases ha : a1 = a2 <;> by_cases hr : r1 = r2 <;> simp [hxy, ha, hr]

private theorem liftAncOp_kraus_complete {ι : Type*} [Fintype ι]
    (K : ι → Matrix Qubit Qubit ℂ) (hK : ∑ i : ι, (K i)ᴴ * K i = 1) :
    ∑ i : ι, (liftAncOp (K i))ᴴ * liftAncOp (K i) = 1 := by
  have hmul : ∀ i : ι, (liftAncOp (K i))ᴴ * liftAncOp (K i) =
      ((1 : Matrix (Basis (Fin 6)) (Basis (Fin 6)) ℂ) ⊗ₖ ((K i)ᴴ * K i)) ⊗ₖ
        (1 : Matrix Qubit Qubit ℂ) := by
    intro i
    unfold liftAncOp
    rw [kronecker_conjTranspose, kronecker_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one]
  simp_rw [hmul]
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : (∑ i : ι, ((K i)ᴴ * K i) a1 a2) = if a1 = a2 then 1 else 0 := by
    simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun (congrFun hK a1) a2
  rw [hsum]
  by_cases hxy : x = y <;> by_cases ha : a1 = a2 <;> by_cases hr : r1 = r2 <;> simp [hxy, ha, hr]

/-- Full chronological execution state of the 6-wire + 1-ancilla physical protocol on the common
carrier `SixWireAncRef = (Basis (Fin 6) × Qubit) × Qubit` (with untouched external reference `Ref`). -/
structure SixWireExecState where
  activePorts : Finset (Fin 6)
  ancillaUsed : ℕ
  density : Density SixWireAncRef

/-- Initial state before executing `realization1ProtocolWord`: no released ports yet, zero ancillas
used, and initial joint state `source ⊗ ρ_F ⊗ ρ_DR ⊗ ρ_Anc` for arbitrary formation density `ρ_F`,
arbitrary (possibly maximally entangled) diary-reference state `ρ_DR`, and arbitrary scratch ancilla
state `ρ_Anc`. -/
def sixWireInitState (ρ_F : Density Qubit) (ρ_DR : Density (Qubit × Qubit))
    (ρ_Anc : Density Qubit) : SixWireExecState where
  activePorts := ∅
  ancillaUsed := 0
  density := sixWireFullDensity FilteredPortSource.source ρ_F ρ_DR ρ_Anc

/-- Chronological CPTP/unitary step interpreter executing EVERY `SixWireOp` directly on
`SixWireAncRef = (Basis (Fin 6) × Qubit) × Qubit` with zero skipped steps and zero list-membership
shortcuts:
- `releasePort w`: activates port `w` (logical identity on density, `app_j.tex:160-161`);
- `freshAncillaReset`: increments `ancillaUsed` and executes the 2-Kraus reset channel EXCLUSIVELY
  on the distinct scratch ancilla `Anc` (never touching `wire6D` or `Ref`);
- `nativeGateAnc g`: conjugates `Anc` by `qubitGateMatrix g` (leaving all 6 logical ports and `Ref`
  untouched);
- `nativeMeasureAnc`: executes non-selective projective `Z`-measurement EXCLUSIVELY on `Anc`;
- `nativeGate g w`: conjugates logical wire `w` by `liftWireOp w (qubitGateMatrix g)`;
- `nativeMeasure w`: executes non-selective projective `Z`-measurement on logical wire `w`;
- `infallerParityCheck`: executes the 16-Kraus lifted Pauli-parity channel `sixWireParityKraus`
  on `(wire6A, wire6B)` (leaving `F`, `D`, `Ref`, `Anc` untouched). -/
def execSixWireOp (st : SixWireExecState) : SixWireOp → SixWireExecState
  | .releasePort w =>
      { st with activePorts := insert w st.activePorts }
  | .freshAncillaReset =>
      { st with
        ancillaUsed := st.ancillaUsed + 1
        density := applyKrausChannel (fun k => liftAncOp (qubitResetKraus k))
          (liftAncOp_kraus_complete qubitResetKraus qubitResetKraus_complete) st.density }
  | .nativeGateAnc g =>
      { st with
        density := applyKrausChannel (fun _ : Unit => liftAncOp (qubitGateMatrix g))
          (liftAncOp_kraus_complete (fun _ : Unit => qubitGateMatrix g)
            (by simpa using qubitGateMatrix_unitary g)) st.density }
  | .nativeMeasureAnc =>
      { st with
        density := applyKrausChannel (fun k => liftAncOp (qubitMeasKraus k))
          (liftAncOp_kraus_complete qubitMeasKraus qubitMeasKraus_complete) st.density }
  | .nativeGate g w =>
      { st with
        density := applyKrausChannel (fun _ : Unit => liftPort6Op (liftWireOp w (qubitGateMatrix g)))
          (liftPort6Op_kraus_complete (fun _ : Unit => liftWireOp w (qubitGateMatrix g))
            (liftWireOp_unitary_complete w (qubitGateMatrix g) (qubitGateMatrix_unitary g)))
          st.density }
  | .nativeMeasure w =>
      { st with
        density := applyKrausChannel (fun k => liftPort6Op (liftWireOp w (qubitMeasKraus k)))
          (liftPort6Op_kraus_complete (fun k => liftWireOp w (qubitMeasKraus k))
            (liftWireOp_kraus_complete w qubitMeasKraus qubitMeasKraus_complete)) st.density }
  | .infallerParityCheck =>
      { st with
        density := applyKrausChannel (fun idx => liftPort6Op (sixWireParityKraus idx))
          (liftPort6Op_kraus_complete sixWireParityKraus sixWireParityKraus_complete) st.density }

/-- Chronological execution of an entire `List SixWireOp` word on `SixWireAncRef`. -/
def execSixWireWord (word : List SixWireOp) (init : SixWireExecState) : SixWireExecState :=
  word.foldl execSixWireOp init

private theorem submatrix_kronecker_conj4
    {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {X : Type*} [Fintype X] [DecidableEq X]
    (e : X ≃ (A × B) × (C × D))
    (M1 : Matrix A A ℂ) (M2 : Matrix B B ℂ) (M3 : Matrix C C ℂ) (M4 : Matrix D D ℂ)
    (ρ1 : Density A) (ρ2 : Density B) (ρ3 : Density C) (ρ4 : Density D) :
    (((M1 ⊗ₖ M2) ⊗ₖ (M3 ⊗ₖ M4)).submatrix e e) *
        (((ρ1.tensor ρ2).tensor (ρ3.tensor ρ4)).reindex e.symm).matrix *
        ((((M1 ⊗ₖ M2) ⊗ₖ (M3 ⊗ₖ M4)).submatrix e e))ᴴ =
      (((M1 * ρ1.matrix * M1ᴴ) ⊗ₖ (M2 * ρ2.matrix * M2ᴴ)) ⊗ₖ
        ((M3 * ρ3.matrix * M3ᴴ) ⊗ₖ (M4 * ρ4.matrix * M4ᴴ))).submatrix e e := by
  have hH : (((M1 ⊗ₖ M2) ⊗ₖ (M3 ⊗ₖ M4)).submatrix e e)ᴴ =
      ((M1ᴴ ⊗ₖ M2ᴴ) ⊗ₖ (M3ᴴ ⊗ₖ M4ᴴ)).submatrix e e := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      star_mul']
  have hρ : (((ρ1.tensor ρ2).tensor (ρ3.tensor ρ4)).reindex e.symm).matrix =
      ((ρ1.matrix ⊗ₖ ρ2.matrix) ⊗ₖ (ρ3.matrix ⊗ₖ ρ4.matrix)).submatrix e e := by
    ext x y
    simp [Density.reindex, Density.tensor, Matrix.submatrix_apply]
  rw [hH, hρ, submatrix_mul_submatrix, submatrix_mul_submatrix,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private theorem liftAncOp_eq_submatrix (A : Matrix Qubit Qubit ℂ) :
    liftAncOp A =
      (((1 : Matrix FilteredPortSource.Ports FilteredPortSource.Ports ℂ) ⊗ₖ
          (1 : Matrix Qubit Qubit ℂ)) ⊗ₖ
        ((1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) ⊗ₖ A)).submatrix
        sixWireAncRefEquiv sixWireAncRefEquiv := by
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [liftAncOp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    sixWireAncRefEquiv, Equiv.coe_fn_mk]
  by_cases hxy : x = y
  · subst hxy; by_cases hr : r1 = r2 <;> simp [hr]
  · rw [if_neg hxy, zero_mul, zero_mul]
    have hne : sixWireEquiv x ≠ sixWireEquiv y := fun h => hxy (sixWireEquiv.injective h)
    by_cases hp : ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB)) =
        ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB))
    · by_cases hF : x wire6F = y wire6F
      · have hD : x wire6D ≠ y wire6D := fun hD => by
          apply hne
          simp only [sixWireEquiv, Equiv.coe_fn_mk]
          exact Prod.ext hp (Prod.ext hF hD)
        have hDR : (x wire6D, r1) ≠ (y wire6D, r2) := fun h => hD (congrArg Prod.fst h)
        simp [hp, hF, hDR]
      · simp [hp, hF]
    · simp [hp]

private theorem liftPort6F_eq_submatrix (A : Matrix Qubit Qubit ℂ) :
    liftPort6Op (liftWireOp wire6F A) =
      (((1 : Matrix FilteredPortSource.Ports FilteredPortSource.Ports ℂ) ⊗ₖ A) ⊗ₖ
        ((1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) ⊗ₖ
          (1 : Matrix Qubit Qubit ℂ))).submatrix
        sixWireAncRefEquiv sixWireAncRefEquiv := by
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [liftPort6Op, liftWireOp, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, sixWireAncRefEquiv, Equiv.coe_fn_mk]
  have hiff : (∀ i, i ≠ wire6F → x i = y i) ↔
      (((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB)) =
        ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB)) ∧ x wire6D = y wire6D) := by
    constructor
    · intro h
      refine ⟨Prod.ext (Prod.ext (h wire6A (by decide)) (h wire6B (by decide)))
        (Prod.ext (h wire6FlagA (by decide)) (h wire6FlagB (by decide))),
        h wire6D (by decide)⟩
    · rintro ⟨hp, hD⟩ i hi
      fin_cases i
      · exact congrArg (fun q => q.1.2) hp
      · exact congrArg (fun q => q.2.2) hp
      · exact absurd rfl hi
      · exact hD
      · exact congrArg (fun q => q.1.1) hp
      · exact congrArg (fun q => q.2.1) hp
  by_cases hoth : ∀ i, i ≠ wire6F → x i = y i
  · obtain ⟨hp, hD⟩ := hiff.mp hoth
    rw [if_pos hoth, if_pos hp]
    by_cases ha : a1 = a2 <;> by_cases hr : r1 = r2 <;> simp [hD, ha, hr]
  · rw [if_neg hoth, zero_mul, zero_mul]
    by_cases hp : ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB)) =
        ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB))
    · have hD : x wire6D ≠ y wire6D := fun hD => hoth (hiff.mpr ⟨hp, hD⟩)
      have hDR : (x wire6D, r1) ≠ (y wire6D, r2) := fun h => hD (congrArg Prod.fst h)
      simp [hp, hDR]
    · simp [hp]

private theorem diag_conj_apply {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (M : Matrix α α ℂ) (x y : α) :
    (Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ) x y = d x * M x y * star (d y) := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose]

/-- Pauli `Z` on port `B` and port `A` within `FilteredPortSource.Ports`. -/
def portsZB : Matrix FilteredPortSource.Ports FilteredPortSource.Ports ℂ :=
  Matrix.diagonal fun p => if p.1.2 = 0 then (1 : ℂ) else -1

def portsZA : Matrix FilteredPortSource.Ports FilteredPortSource.Ports ℂ :=
  Matrix.diagonal fun p => if p.1.1 = 0 then (1 : ℂ) else -1

/-- Lifted 16-outcome Pauli-parity Kraus operator on `FilteredPortSource.Ports = AB × Flags`
acting as `privateBankParityKraus idx ⊗ I_Flags`. -/
def portsParityKraus (idx : (Qubit × Qubit) × (Qubit × Qubit)) :
    Matrix FilteredPortSource.Ports FilteredPortSource.Ports ℂ :=
  privateBankParityKraus idx ⊗ₖ (1 : Matrix FilteredPortSource.Flags FilteredPortSource.Flags ℂ)

private theorem portsZB_unitary : portsZBᴴ * portsZB = 1 := by
  unfold portsZB
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal, Matrix.one_apply, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem portsZA_unitary : portsZAᴴ * portsZA = 1 := by
  unfold portsZA
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal, Matrix.one_apply, Matrix.of_apply]
  split_ifs <;> simp_all

private theorem portsParityKraus_complete :
    ∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      (portsParityKraus idx)ᴴ * portsParityKraus idx = 1 := by
  have hkraus := realization1_pauli_parity_kraus_complete
  have hmul : ∀ idx, (portsParityKraus idx)ᴴ * portsParityKraus idx =
      ((privateBankParityKraus idx)ᴴ * privateBankParityKraus idx) ⊗ₖ
        (1 : Matrix FilteredPortSource.Flags FilteredPortSource.Flags ℂ) := by
    intro idx
    unfold portsParityKraus
    rw [kronecker_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]
  simp_rw [hmul]
  ext ⟨a1, f1⟩ ⟨a2, f2⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [← Finset.sum_mul]
  have hsum : (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      ((privateBankParityKraus idx)ᴴ * privateBankParityKraus idx) a1 a2) =
      if a1 = a2 then 1 else 0 := by
    simpa [Matrix.sum_apply, Matrix.one_apply] using congrFun (congrFun hkraus.2.2.2.2.2.2.1 a1) a2
  rw [hsum]
  by_cases ha : a1 = a2 <;> by_cases hf : f1 = f2 <;> simp [ha, hf]

/-- Intermediate port density after executing step 4 (`.nativeGate .pauliZ wire6B`): flips the
sign of the `AB` off-diagonal coherence `8/27 ↦ -8/27`. -/
def sourceAfterZB : Density FilteredPortSource.Ports :=
  applyKrausChannel (fun _ : Unit => portsZB) (by simpa using portsZB_unitary)
    FilteredPortSource.source

/-- Nonselective post-step-14 port density after applying `.infallerParityCheck` to
`FilteredPortSource.source`: its `AB` `|00⟩` population drops from `72/81` to `40/81`. -/
def sourceAfterParity : Density FilteredPortSource.Ports :=
  applyKrausChannel portsParityKraus portsParityKraus_complete FilteredPortSource.source

private theorem sourceAfterZB_coherence_flipped :
    sourceAfterZB.matrix ((0, 0), (0, 0)) ((1, 1), (0, 0)) = -(8 / 27 : ℂ) := by
  simp only [sourceAfterZB, applyKrausChannel, Finset.univ_unique, Finset.sum_singleton]
  rw [portsZB, diag_conj_apply, source_entry]
  norm_num [FilteredPortSource.successZero, FilteredPortSource.successOne, FilteredPortSource.failure]

private theorem portsZA_restores_source :
    applyKrausChannel (fun _ : Unit => portsZA) (by simpa using portsZA_unitary) sourceAfterZB =
      FilteredPortSource.source := by
  apply density_ext
  ext p q
  simp only [applyKrausChannel, sourceAfterZB, Finset.univ_unique, Finset.sum_singleton]
  rw [portsZA, diag_conj_apply, portsZB, diag_conj_apply, source_entry]
  rcases p with ⟨⟨a, b⟩, ⟨fa, fb⟩⟩
  rcases q with ⟨⟨c, d⟩, ⟨fc, fd⟩⟩
  fin_cases a <;> fin_cases b <;> fin_cases fa <;> fin_cases fb <;>
    fin_cases c <;> fin_cases d <;> fin_cases fc <;> fin_cases fd <;>
    simp [FilteredPortSource.successZero, FilteredPortSource.successOne, FilteredPortSource.failure]

private theorem sourceAfterParity_ab_zero_zero :
    (sourceAfterParity.marginalRight.matrix (0, 0) (0, 0)).re = 40 / 81 := by
  have hterm : ∀ idx : (Qubit × Qubit) × (Qubit × Qubit),
      partialTraceRight (portsParityKraus idx * FilteredPortSource.source.matrix *
        (portsParityKraus idx)ᴴ) =
        privateBankParityKraus idx * FilteredPortSource.abData.matrix *
          (privateBankParityKraus idx)ᴴ := by
    intro idx
    ext a1 a2
    simp only [partialTraceRight, portsParityKraus, FilteredPortSource.abData, Density.marginalRight]
    have hH : (privateBankParityKraus idx ⊗ₖ
        (1 : Matrix FilteredPortSource.Flags FilteredPortSource.Flags ℂ))ᴴ =
        (privateBankParityKraus idx)ᴴ ⊗ₖ
          (1 : Matrix FilteredPortSource.Flags FilteredPortSource.Flags ℂ) := by
      rw [kronecker_conjTranspose, Matrix.conjTranspose_one]
    rw [hH]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hinner : ∀ (f g : FilteredPortSource.Flags) (c : Qubit × Qubit),
        (∑ p : (Qubit × Qubit) × FilteredPortSource.Flags,
          (privateBankParityKraus idx a1 p.1 * (if f = p.2 then 1 else 0)) *
            FilteredPortSource.source.matrix p (c, g)) =
        ∑ b : Qubit × Qubit,
          privateBankParityKraus idx a1 b * FilteredPortSource.source.matrix (b, f) (c, g) := by
      intro f g c
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    trans ∑ f : FilteredPortSource.Flags, ∑ c : Qubit × Qubit,
      (∑ b : Qubit × Qubit,
        privateBankParityKraus idx a1 b * FilteredPortSource.source.matrix (b, f) (c, f)) *
        (privateBankParityKraus idx)ᴴ c a2
    · refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [hinner]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
      rfl
  have hmarg : sourceAfterParity.marginalRight.matrix =
      ∑ s : Qubit × Qubit,
        pauliParityProj s * FilteredPortSource.abData.matrix * pauliParityProj s := by
    have hlin : sourceAfterParity.marginalRight.matrix =
        ∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
          partialTraceRight (portsParityKraus idx * FilteredPortSource.source.matrix *
            (portsParityKraus idx)ᴴ) := by
      ext a1 a2
      simp only [sourceAfterParity, applyKrausChannel, Density.marginalRight, partialTraceRight,
        Matrix.sum_apply]
      exact Finset.sum_comm
    rw [hlin]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hkraus := realization1_pauli_parity_kraus_complete
    have hr : ∀ r : Qubit × Qubit,
        privateBankParityKraus (s, r) * FilteredPortSource.abData.matrix *
          (privateBankParityKraus (s, r))ᴴ =
        ((1 / 4 : ℝ) : ℂ) • (pauliParityProj s * FilteredPortSource.abData.matrix * pauliParityProj s) := by
      intro r
      rw [hkraus.2.2.2.2.2.1 (s, r)]
      unfold privateBankParityKraus
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      norm_num
    simp_rw [hr]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ext p q
    simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [hmarg]
  have hval : (∑ s : Qubit × Qubit,
      pauliParityProj s * FilteredPortSource.abData.matrix * pauliParityProj s) (0, 0) (0, 0) =
      (40 / 81 : ℂ) := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      pauliParityProj, ab_data_entry, Qubit]
    norm_num
  rw [hval]
  norm_num

private theorem liftPort6ZB_eq_submatrix :
    liftPort6Op (liftWireOp wire6B qubitZ) =
      ((portsZB ⊗ₖ (1 : Matrix Qubit Qubit ℂ)) ⊗ₖ
        ((1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) ⊗ₖ
          (1 : Matrix Qubit Qubit ℂ))).submatrix
        sixWireAncRefEquiv sixWireAncRefEquiv := by
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [liftPort6Op, liftWireOp, qubitZ, portsZB, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal, sixWireAncRefEquiv,
    Equiv.coe_fn_mk]
  by_cases hxy : x = y
  · subst hxy; by_cases ha : a1 = a2 <;> by_cases hr : r1 = r2 <;> simp [ha, hr]
  · have hnot : ¬((∀ i, i ≠ wire6B → x i = y i) ∧ x wire6B = y wire6B) := by
      rintro ⟨h1, h2⟩
      apply hxy
      funext i
      by_cases hi : i = wire6B
      · subst hi; exact h2
      · exact h1 i hi
    have hL : (if ∀ i, i ≠ wire6B → x i = y i then
        if x wire6B = y wire6B then (if x wire6B = 0 then (1 : ℂ) else -1) else 0 else 0) = 0 := by
      by_cases h1 : ∀ i, i ≠ wire6B → x i = y i
      · have h2 : x wire6B ≠ y wire6B := fun h2 => hnot ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2]
      · rw [if_neg h1]
    rw [hL, zero_mul, zero_mul]
    have hne : sixWireEquiv x ≠ sixWireEquiv y := fun h => hxy (sixWireEquiv.injective h)
    by_cases hp : ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB)) =
        ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB))
    · by_cases hF : x wire6F = y wire6F
      · have hD : x wire6D ≠ y wire6D := fun hD => by
          apply hne
          simp only [sixWireEquiv, Equiv.coe_fn_mk]
          exact Prod.ext hp (Prod.ext hF hD)
        have hDR : (x wire6D, r1) ≠ (y wire6D, r2) := fun h => hD (congrArg Prod.fst h)
        simp [hp, hF, hDR]
      · simp [hp, hF]
    · simp [hp]

private theorem liftPort6ZA_eq_submatrix :
    liftPort6Op (liftWireOp wire6A qubitZ) =
      ((portsZA ⊗ₖ (1 : Matrix Qubit Qubit ℂ)) ⊗ₖ
        ((1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) ⊗ₖ
          (1 : Matrix Qubit Qubit ℂ))).submatrix
        sixWireAncRefEquiv sixWireAncRefEquiv := by
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [liftPort6Op, liftWireOp, qubitZ, portsZA, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal, sixWireAncRefEquiv,
    Equiv.coe_fn_mk]
  by_cases hxy : x = y
  · subst hxy; by_cases ha : a1 = a2 <;> by_cases hr : r1 = r2 <;> simp [ha, hr]
  · have hnot : ¬((∀ i, i ≠ wire6A → x i = y i) ∧ x wire6A = y wire6A) := by
      rintro ⟨h1, h2⟩
      apply hxy
      funext i
      by_cases hi : i = wire6A
      · subst hi; exact h2
      · exact h1 i hi
    have hL : (if ∀ i, i ≠ wire6A → x i = y i then
        if x wire6A = y wire6A then (if x wire6A = 0 then (1 : ℂ) else -1) else 0 else 0) = 0 := by
      by_cases h1 : ∀ i, i ≠ wire6A → x i = y i
      · have h2 : x wire6A ≠ y wire6A := fun h2 => hnot ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2]
      · rw [if_neg h1]
    rw [hL, zero_mul, zero_mul]
    have hne : sixWireEquiv x ≠ sixWireEquiv y := fun h => hxy (sixWireEquiv.injective h)
    by_cases hp : ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB)) =
        ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB))
    · by_cases hF : x wire6F = y wire6F
      · have hD : x wire6D ≠ y wire6D := fun hD => by
          apply hne
          simp only [sixWireEquiv, Equiv.coe_fn_mk]
          exact Prod.ext hp (Prod.ext hF hD)
        have hDR : (x wire6D, r1) ≠ (y wire6D, r2) := fun h => hD (congrArg Prod.fst h)
        simp [hp, hF, hDR]
      · simp [hp, hF]
    · simp [hp]

private theorem liftPort6Parity_eq_submatrix (idx : (Qubit × Qubit) × (Qubit × Qubit)) :
    liftPort6Op (sixWireParityKraus idx) =
      ((portsParityKraus idx ⊗ₖ (1 : Matrix Qubit Qubit ℂ)) ⊗ₖ
        ((1 : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ) ⊗ₖ
          (1 : Matrix Qubit Qubit ℂ))).submatrix
        sixWireAncRefEquiv sixWireAncRefEquiv := by
  ext ⟨⟨x, a1⟩, r1⟩ ⟨⟨y, a2⟩, r2⟩
  simp only [liftPort6Op, sixWireParityKraus, portsParityKraus, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, sixWireABChart, sixWireEquiv,
    sixWireAncRefEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.coe_fn_mk]
  by_cases hfl : (x wire6FlagA, x wire6FlagB) = (y wire6FlagA, y wire6FlagB) <;>
    by_cases hF : x wire6F = y wire6F <;>
    by_cases hD : x wire6D = y wire6D <;>
    by_cases ha : a1 = a2 <;>
    by_cases hr : r1 = r2 <;>
    simp [hfl, hF, hD, ha, hr]

private theorem liftAncChannel_action {ι : Type*} [Fintype ι]
    (K : ι → Matrix Qubit Qubit ℂ) (hK : ∑ k : ι, (K k)ᴴ * K k = 1)
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    applyKrausChannel (fun k => liftAncOp (K k)) (liftAncOp_kraus_complete K hK)
      (sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc) =
      sixWireFullDensity ρ_P ρ_F ρ_DR (applyKrausChannel K hK ρ_Anc) := by
  apply density_ext
  ext x y
  simp only [applyKrausChannel, Matrix.sum_apply, sixWireFullDensity]
  simp_rw [liftAncOp_eq_submatrix, submatrix_kronecker_conj4, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Density.reindex, Density.tensor,
    Equiv.symm_symm, Matrix.sum_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

private theorem liftPort6FChannel_action {ι : Type*} [Fintype ι]
    (K : ι → Matrix Qubit Qubit ℂ) (hK : ∑ k : ι, (K k)ᴴ * K k = 1)
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    applyKrausChannel (fun k => liftPort6Op (liftWireOp wire6F (K k)))
      (liftPort6Op_kraus_complete _ (liftWireOp_kraus_complete wire6F K hK))
      (sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc) =
      sixWireFullDensity ρ_P (applyKrausChannel K hK ρ_F) ρ_DR ρ_Anc := by
  apply density_ext
  ext x y
  simp only [applyKrausChannel, Matrix.sum_apply, sixWireFullDensity]
  simp_rw [liftPort6F_eq_submatrix, submatrix_kronecker_conj4, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Density.reindex, Density.tensor,
    Equiv.symm_symm, Matrix.sum_apply]
  rw [← Finset.sum_mul, ← Finset.mul_sum]

private theorem liftPort6ZB_action
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    applyKrausChannel (fun _ : Unit => liftPort6Op (liftWireOp wire6B qubitZ))
      (liftPort6Op_kraus_complete _ (liftWireOp_unitary_complete wire6B qubitZ qubitZ_unitary))
      (sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc) =
      sixWireFullDensity
        (applyKrausChannel (fun _ : Unit => portsZB) (by simpa using portsZB_unitary) ρ_P)
        ρ_F ρ_DR ρ_Anc := by
  apply density_ext
  ext x y
  simp only [applyKrausChannel, Finset.univ_unique, Finset.sum_singleton, sixWireFullDensity]
  rw [liftPort6ZB_eq_submatrix, submatrix_kronecker_conj4, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp [Density.reindex, Density.tensor, Matrix.submatrix_apply]

private theorem liftPort6ZA_action
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    applyKrausChannel (fun _ : Unit => liftPort6Op (liftWireOp wire6A qubitZ))
      (liftPort6Op_kraus_complete _ (liftWireOp_unitary_complete wire6A qubitZ qubitZ_unitary))
      (sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc) =
      sixWireFullDensity
        (applyKrausChannel (fun _ : Unit => portsZA) (by simpa using portsZA_unitary) ρ_P)
        ρ_F ρ_DR ρ_Anc := by
  apply density_ext
  ext x y
  simp only [applyKrausChannel, Finset.univ_unique, Finset.sum_singleton, sixWireFullDensity]
  rw [liftPort6ZA_eq_submatrix, submatrix_kronecker_conj4, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp [Density.reindex, Density.tensor, Matrix.submatrix_apply]

private theorem liftPort6Parity_action
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    applyKrausChannel (fun idx => liftPort6Op (sixWireParityKraus idx))
      (liftPort6Op_kraus_complete sixWireParityKraus sixWireParityKraus_complete)
      (sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc) =
      sixWireFullDensity
        (applyKrausChannel portsParityKraus portsParityKraus_complete ρ_P)
        ρ_F ρ_DR ρ_Anc := by
  apply density_ext
  ext x y
  simp only [applyKrausChannel, Matrix.sum_apply, sixWireFullDensity]
  simp_rw [liftPort6Parity_eq_submatrix, submatrix_kronecker_conj4, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Density.reindex, Density.tensor,
    Equiv.symm_symm, Matrix.sum_apply]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

private theorem exec_realization1PreCheckWord (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    execSixWireWord realization1PreCheckWord (sixWireInitState ρ_F ρ_DR ρ_Anc) =
      ⟨Finset.univ, 1,
        sixWireFullDensity FilteredPortSource.source (qubitDephaseZ ρ_F) ρ_DR
          (Evaporation.bellDensity Qubit).marginalRight⟩ := by
  unfold execSixWireWord realization1PreCheckWord sixWireInitState
  simp only [List.foldl_cons, List.foldl_nil, execSixWireOp, qubitGateMatrix]
  rw [liftAncChannel_action qubitResetKraus qubitResetKraus_complete, qubitReset_eq_zero,
      liftPort6ZB_action,
      liftPort6FChannel_action (fun _ : Unit => qubitZ) (by simpa using qubitZ_unitary),
      liftAncChannel_action (fun _ : Unit => qubitH) (by simpa using qubitH_unitary),
      liftPort6FChannel_action qubitMeasKraus qubitMeasKraus_complete]
  have hF_deph : applyKrausChannel qubitMeasKraus qubitMeasKraus_complete
      (applyKrausChannel (fun _ : Unit => qubitZ) (by simpa using qubitZ_unitary) ρ_F) =
      qubitDephaseZ ρ_F := qubitDephaseZ_conj_Z ρ_F
  rw [hF_deph,
      liftPort6ZA_action,
      show applyKrausChannel (fun _ : Unit => portsZB) (by simpa using portsZB_unitary)
          FilteredPortSource.source = sourceAfterZB from rfl,
      portsZA_restores_source,
      liftAncChannel_action qubitMeasKraus qubitMeasKraus_complete]
  have hAnc_meas : applyKrausChannel qubitMeasKraus qubitMeasKraus_complete
      (applyKrausChannel (fun _ : Unit => qubitH) (by simpa using qubitH_unitary)
        (basisState (0 : Qubit))) = (Evaporation.bellDensity Qubit).marginalRight :=
    qubitMeas_hadamard_zero
  rw [hAnc_meas]
  have hports : (insert wire6FlagA (insert wire6A (insert wire6D (insert wire6F
      (insert wire6FlagB (insert wire6B (∅ : Finset (Fin 6)))))))) = Finset.univ := by decide
  rw [hports]

private theorem exec_realization1ProtocolWord (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    execSixWireWord realization1ProtocolWord (sixWireInitState ρ_F ρ_DR ρ_Anc) =
      ⟨Finset.univ, 1,
        sixWireFullDensity sourceAfterParity (qubitDephaseZ ρ_F) ρ_DR
          (Evaporation.bellDensity Qubit).marginalRight⟩ := by
  rw [execSixWireWord, realization1ProtocolWord, List.foldl_append]
  change List.foldl execSixWireOp
    (execSixWireWord realization1PreCheckWord (sixWireInitState ρ_F ρ_DR ρ_Anc))
    [.infallerParityCheck] = _
  rw [exec_realization1PreCheckWord]
  simp only [List.foldl_cons, List.foldl_nil, execSixWireOp]
  rw [liftPort6Parity_action]
  rfl

private theorem sixWireFullDensity_portsMarginal
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    ((sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc).reindex sixWirePortsChart).marginalRight =
      sixWireProdDensity ρ_P ρ_F ρ_DR.marginalRight := by
  apply density_ext
  ext x y
  simp only [Density.marginalRight, partialTraceRight, Density.reindex, sixWireFullDensity,
    sixWirePortsChart, sixWireProdDensity, Density.tensor, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Equiv.symm_symm, Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type,
    sixWireAncRefEquiv, sixWireEquiv, Equiv.coe_fn_mk]
  have hAnc_tr : ∑ a : Qubit, ρ_Anc.matrix a a = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply] using ρ_Anc.trace_one
  calc ∑ anc : Qubit, ∑ ref : Qubit,
        ρ_P.matrix ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB))
            ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB)) *
          ρ_F.matrix (x wire6F) (y wire6F) *
          (ρ_DR.matrix (x wire6D, ref) (y wire6D, ref) * ρ_Anc.matrix anc anc)
      = ∑ anc : Qubit, (ρ_P.matrix ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB))
            ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB)) *
          (ρ_F.matrix (x wire6F) (y wire6F) *
            (∑ ref : Qubit, ρ_DR.matrix (x wire6D, ref) (y wire6D, ref)))) *
          ρ_Anc.matrix anc anc := by
        refine Finset.sum_congr rfl fun anc _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ref _ => by ring
    _ = (ρ_P.matrix ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB))
            ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB)) *
          (ρ_F.matrix (x wire6F) (y wire6F) *
            (∑ ref : Qubit, ρ_DR.matrix (x wire6D, ref) (y wire6D, ref)))) *
          (∑ anc : Qubit, ρ_Anc.matrix anc anc) := by
        rw [← Finset.mul_sum]
    _ = ρ_P.matrix ((x wire6A, x wire6B), (x wire6FlagA, x wire6FlagB))
            ((y wire6A, y wire6B), (y wire6FlagA, y wire6FlagB)) *
          (ρ_F.matrix (x wire6F) (y wire6F) *
            (∑ ref : Qubit, ρ_DR.matrix (x wire6D, ref) (y wire6D, ref))) := by
        rw [hAnc_tr, mul_one]

private theorem marginalRight_prodAssoc {A B C : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : Density ((A × B) × C)) :
    (ρ.reindex (Equiv.prodAssoc A B C)).marginalRight = ρ.marginalRight.marginalRight := by
  apply density_ext
  ext a₁ a₂
  simp only [Density.marginalRight, partialTraceRight, Density.reindex, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]

private theorem sixWireFullDensity_DRMarginal
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit)) (ρ_Anc : Density Qubit) :
    ((sixWireFullDensity ρ_P ρ_F ρ_DR ρ_Anc).reindex sixWireDRChart).marginalRight = ρ_DR := by
  unfold sixWireFullDensity sixWireDRChart
  rw [density_reindex_trans, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  have hcomm : ((ρ_P.tensor ρ_F).tensor (ρ_DR.tensor ρ_Anc)).reindex
      (Equiv.prodComm _ _) = (ρ_DR.tensor ρ_Anc).tensor (ρ_P.tensor ρ_F) := by
    apply density_ext
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    simp [Density.reindex, Density.tensor, Matrix.submatrix_apply, mul_comm]
  rw [← density_reindex_trans, hcomm, marginalRight_prodAssoc, density_tensor_marginal,
    density_tensor_marginal]

private theorem sixWireFlagGatedBellYes_proj :
    sixWireFlagGatedBellYesᴴ = sixWireFlagGatedBellYes ∧
      sixWireFlagGatedBellYes * sixWireFlagGatedBellYes = sixWireFlagGatedBellYes := by
  have hkraus := realization1_pauli_parity_kraus_complete
  have hB_H : (Evaporation.bellDensity Qubit).matrixᴴ = (Evaporation.bellDensity Qubit).matrix := by
    rw [← hkraus.2.2.2.1]; exact hkraus.1 (0, 0)
  have hB_sq : (Evaporation.bellDensity Qubit).matrix * (Evaporation.bellDensity Qubit).matrix =
      (Evaporation.bellDensity Qubit).matrix := by
    rw [← hkraus.2.2.2.1, hkraus.2.1 (0, 0) (0, 0)]; simp
  have hF_H : (basisState ((0, 0) : FilteredPortSource.Flags)).matrixᴴ =
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix := by
    ext p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [basisState, Density.pure, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
  have hF_sq : (basisState ((0, 0) : FilteredPortSource.Flags)).matrix *
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix =
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix := by
    ext p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [basisState, Density.pure, Matrix.vecMulVec_apply, Matrix.mul_apply]
  constructor
  · ext x y
    simp only [sixWireFlagGatedBellYes, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
    have h1 : star ((Evaporation.bellDensity Qubit).matrix (sixWireEquiv y).1.1 (sixWireEquiv x).1.1) =
        (Evaporation.bellDensity Qubit).matrix (sixWireEquiv x).1.1 (sixWireEquiv y).1.1 := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hB_H (sixWireEquiv x).1.1) (sixWireEquiv y).1.1
    have h2 : star ((basisState ((0, 0) : FilteredPortSource.Flags)).matrix
          (sixWireEquiv y).1.2 (sixWireEquiv x).1.2) =
        (basisState ((0, 0) : FilteredPortSource.Flags)).matrix
          (sixWireEquiv x).1.2 (sixWireEquiv y).1.2 := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hF_H (sixWireEquiv x).1.2) (sixWireEquiv y).1.2
    rw [h1, h2]
    by_cases h3 : (sixWireEquiv x).2 = (sixWireEquiv y).2
    · simp [h3]
    · have h3' : (sixWireEquiv y).2 ≠ (sixWireEquiv x).2 := Ne.symm h3
      simp [h3, h3']
  · unfold sixWireFlagGatedBellYes
    rw [submatrix_mul_submatrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hB_sq, hF_sq, Matrix.mul_one]

private theorem sixWireFlagGatedBellYes_effect_bounds :
    sixWireFlagGatedBellYes.PosSemidef ∧ (1 - sixWireFlagGatedBellYes).PosSemidef := by
  obtain ⟨hH, hsq⟩ := sixWireFlagGatedBellYes_proj
  constructor
  · have h : sixWireFlagGatedBellYesᴴ * sixWireFlagGatedBellYes = sixWireFlagGatedBellYes := by
      rw [hH, hsq]
    rw [← h]
    exact Matrix.posSemidef_conjTranspose_mul_self sixWireFlagGatedBellYes
  · have h : (1 - sixWireFlagGatedBellYes)ᴴ * (1 - sixWireFlagGatedBellYes) =
        1 - sixWireFlagGatedBellYes := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]
      abel
    rw [← h]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - sixWireFlagGatedBellYes)

private theorem sixWireFlagGatedYesKraus_sum_eq :
    ∑ r : Qubit × Qubit, (sixWireFlagGatedYesKraus r)ᴴ * sixWireFlagGatedYesKraus r =
      sixWireFlagGatedBellYes := by
  have hkraus := realization1_pauli_parity_kraus_complete
  have hF_H : (basisState ((0, 0) : FilteredPortSource.Flags)).matrixᴴ =
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix := by
    ext p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [basisState, Density.pure, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
  have hF_sq : (basisState ((0, 0) : FilteredPortSource.Flags)).matrix *
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix =
      (basisState ((0, 0) : FilteredPortSource.Flags)).matrix := by
    ext p q; rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [basisState, Density.pure, Matrix.vecMulVec_apply, Matrix.mul_apply]
  have hterm : ∀ r : Qubit × Qubit,
      (sixWireFlagGatedYesKraus r)ᴴ * sixWireFlagGatedYesKraus r =
        ((1 / 4 : ℝ) : ℂ) • sixWireFlagGatedBellYes := by
    intro r
    have hK_H : (sixWireFlagGatedYesKraus r)ᴴ = sixWireFlagGatedYesKraus r := by
      ext x y
      simp only [sixWireFlagGatedYesKraus, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul']
      have h1 : star (privateBankParityKraus ((0, 0), r) (sixWireEquiv y).1.1 (sixWireEquiv x).1.1) =
          privateBankParityKraus ((0, 0), r) (sixWireEquiv x).1.1 (sixWireEquiv y).1.1 := by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun (hkraus.2.2.2.2.2.1 ((0, 0), r)) (sixWireEquiv x).1.1) (sixWireEquiv y).1.1
      have h2 : star ((basisState ((0, 0) : FilteredPortSource.Flags)).matrix
            (sixWireEquiv y).1.2 (sixWireEquiv x).1.2) =
          (basisState ((0, 0) : FilteredPortSource.Flags)).matrix
            (sixWireEquiv x).1.2 (sixWireEquiv y).1.2 := by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun hF_H (sixWireEquiv x).1.2) (sixWireEquiv y).1.2
      rw [h1, h2]
      by_cases h3 : (sixWireEquiv x).2 = (sixWireEquiv y).2
      · simp [h3]
      · have h3' : (sixWireEquiv y).2 ≠ (sixWireEquiv x).2 := Ne.symm h3
        simp [h3, h3']
    have hKsq : privateBankParityKraus ((0, 0), r) * privateBankParityKraus ((0, 0), r) =
        ((1 / 4 : ℝ) : ℂ) • (Evaporation.bellDensity Qubit).matrix := by
      unfold privateBankParityKraus
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hkraus.2.1 (0, 0) (0, 0)]
      simp only [ite_true, hkraus.2.2.2.1]
      congr 1; norm_num
    rw [hK_H]
    unfold sixWireFlagGatedYesKraus sixWireFlagGatedBellYes
    rw [submatrix_mul_submatrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hKsq, hF_sq, Matrix.mul_one]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ext x y
  simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

private theorem trace_sixWireFlagGatedBellYes_prod
    (ρ_P : Density FilteredPortSource.Ports) (ρ_F ρ_D : Density Qubit) :
    Matrix.trace (sixWireFlagGatedBellYes * (sixWireProdDensity ρ_P ρ_F ρ_D).matrix) =
      Matrix.trace (((Evaporation.bellDensity Qubit).matrix ⊗ₖ
        (basisState ((0, 0) : FilteredPortSource.Flags)).matrix) * ρ_P.matrix) := by
  have hsub : (sixWireProdDensity ρ_P ρ_F ρ_D).matrix =
      (ρ_P.tensor (ρ_F.tensor ρ_D)).matrix.submatrix sixWireEquiv sixWireEquiv := by
    ext x y; simp [sixWireProdDensity, Density.reindex, Matrix.submatrix_apply]
  unfold sixWireFlagGatedBellYes
  rw [hsub, submatrix_mul_submatrix, trace_submatrix_equiv, trace_kronecker_one_mul]
  have hpt : partialTraceRight (ρ_P.tensor (ρ_F.tensor ρ_D)).matrix = ρ_P.matrix := by
    exact congrArg Density.matrix (density_tensor_marginal ρ_P (ρ_F.tensor ρ_D))
  rw [hpt]

private theorem trace_sixWireFlagGatedBellYes_comparison (ρ_F : Density Qubit) :
    (Matrix.trace (sixWireFlagGatedBellYes * (sixWireComparisonDensity ρ_F).matrix)).re =
      64 / 81 := by
  unfold sixWireComparisonDensity
  rw [trace_sixWireFlagGatedBellYes_prod]
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, source_entry, bell_density_entry,
    basisState, Density.pure, Matrix.vecMulVec_apply, FilteredPortSource.successZero,
    FilteredPortSource.successOne, FilteredPortSource.failure, Qubit]

private theorem trace_sixWireFlagGatedBellYes_failedFlag (ρ_F : Density Qubit) :
    (Matrix.trace (sixWireFlagGatedBellYes * (sixWireFailedFlagBellDensity ρ_F).matrix)).re = 0 := by
  unfold sixWireFailedFlagBellDensity
  rw [trace_sixWireFlagGatedBellYes_prod]
  norm_num [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Density.tensor, Fintype.sum_prod_type, Fin.sum_univ_two,
    basisState, Density.pure, Matrix.vecMulVec_apply, Qubit]

private theorem marginalRight_prodProdProdComm {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ₁ : Density (A × B)) (ρ₂ : Density (C × D)) :
    ((ρ₁.tensor ρ₂).reindex (Equiv.prodProdProdComm A B C D)).marginalRight =
      ρ₁.marginalRight.tensor ρ₂.marginalRight := by
  apply density_ext
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp only [Density.marginalRight, partialTraceRight, Density.reindex, Density.tensor,
    Matrix.submatrix_apply, Matrix.kronecker_apply, Equiv.prodProdProdComm, Equiv.coe_fn_symm_mk,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

/-- Theorem 2 (Part A2 — Concrete 6-wire + 1 distinct fresh native ancilla physical protocol with
chronological CPTP execution, entangled diary-reference preservation, flag-gated completed
Bell-YES effect + failed-flag negative control, & exact pre-check vs post-step-14 distinction):
1. `realization1Protocol` runs on `Fintype.card (Fin 6) = 6` logical ports plus 1 distinct fresh
   native ancilla qubit `Anc` (`app_j.tex:155`), with `formationQubits = 1`, fresh native ancilla
   count `= 1 ≤ 1`, word length `= 14 ≤ 16`, emits the six release ports in exact order
   `[B, flagB, F, D, A, flagA]`, includes `SixWireOp.infallerParityCheck`, and binds it via
   `sixWireParityInstrument` to the lifted 16-outcome Kraus instrument `sixWireParityKraus`;
2. **Genuine chronological step-by-step CPTP execution & exact entangled `(D, Ref)` preservation:**
   For EVERY normalized `ρ_F, ρ_Anc : Density Qubit` and EVERY (possibly maximally entangled)
   diary-reference state `ρ_DR : Density (Qubit × Qubit)`, executing the 13 pre-check steps
   `realization1PreCheckWord` and the full 14-step word `realization1ProtocolWord` from
   `sixWireInitState ρ_F ρ_DR ρ_Anc` via `execSixWireWord`:
   - activates all 6 ports (`activePorts = Finset.univ`) and uses `ancillaUsed = 1`;
   - acts with `freshAncillaReset`, `H_Anc`, and `measure_Anc` EXCLUSIVELY on the separate scratch
     ancilla `Anc`, leaving the entire entangled `(D, Ref)` reduced state **preserved identically**
     (`= ρ_DR`) through BOTH `preExec` (steps 1–13) AND `fullExec` (all 14 steps);
   - genuinely flips (`8/27 ↦ -8/27` via `Z_B` at step 4) and restores (`Z_A` at step 12) the `AB`
     coherence;
3. **Pre-check comparison density vs post-step-14 nonselective decoherence:**
   When `ρ_DR = Evaporation.bellDensity Qubit` (the Choi-diary Bell pair), tracing `(Anc, Ref)` from
   the 13-step **pre-check** state `preExec` produces literally
   `prePort6 = sixWireComparisonDensity (qubitDephaseZ ρ_F)` on `Basis (Fin 6)`, recovering exact
   `AB` (`|00⟩` population `72/81`, `|00⟩⟨11|` coherence `8/27`, failure mass `1/81`,
   `bellOverlap = 64/81`, `64/81 - 1/20 = 1199/1620`), early `{B, flagB}` (`5249/6561`), `{B}`
   (`65/81`), `{flagB}` (`6401/6561`), and late `{B, flagB, D}` (`5249/13122`) marginals;
   whereas step 14 (`.infallerParityCheck`) applied nonselectively to `preExec` produces `fullPort6`
   whose `AB` `|00⟩` population is `40/81 ≠ 72/81` (confirming that the comparison density is the
   13-step pre-check state on which step 14 is measured);
4. **Flag-gated completed Bell-YES effect & failed-flag negative control (`s04.tex:354-356`):**
   - `0 ≤ sixWireFlagGatedBellYes ≤ 1` (`PosSemidef` and `1 - E` `PosSemidef`), and
     `∑ r, (sixWireFlagGatedYesKraus r)ᴴ * sixWireFlagGatedYesKraus r = sixWireFlagGatedBellYes`;
   - Measuring `sixWireFlagGatedBellYes` on the executed pre-check state `prePort6` gives exact
     probability `64 / 81` (`64/81 - 1/20 = 1199/1620`), with lifted Kraus completeness `= 1` and
     total parity probability `= 1`;
   - **Failed-flag negative control:** on `sixWireFailedFlagBellDensity ρ_F`
     (`|Φ⁺⟩⟨Φ⁺|_{AB} ⊗ |11⟩⟨11|_{flagA,flagB}`), ungated lifted parity yields `1` while
     `sixWireFlagGatedBellYes` yields `0`;
5. Plugs directly into `ThreePhysicalRealizations.realization1_bell_yes_and_purity_return`
   (conditional on `hp_yes`, `he_lead`, and the prefix trace-norm bounds `≤ 1/256`). -/
theorem realization1_six_wire_protocol_and_comparison_return
    (ρ_F ρ_Anc : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit))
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
    let preExecAny := execSixWireWord realization1PreCheckWord (sixWireInitState ρ_F ρ_DR ρ_Anc)
    let fullExecAny := execSixWireWord realization1ProtocolWord (sixWireInitState ρ_F ρ_DR ρ_Anc)
    let preExecBell := execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)
    let fullExecBell := execSixWireWord realization1ProtocolWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)
    let prePort6 := (preExecBell.density.reindex sixWirePortsChart).marginalRight
    let fullPort6 := (fullExecBell.density.reindex sixWirePortsChart).marginalRight
    (Fintype.card (Fin 6) = 6 ∧
      realization1Protocol.formationQubits = 1 ∧
      (realization1Protocol.word.count SixWireOp.freshAncillaReset ≤ 1) ∧
      realization1Protocol.word.length ≤ 16 ∧
      (realization1Protocol.word.filterMap fun op =>
        match op with | SixWireOp.releasePort w => some w | _ => none) =
        [wire6B, wire6FlagB, wire6F, wire6D, wire6A, wire6FlagA] ∧
      SixWireOp.infallerParityCheck ∈ realization1Protocol.word ∧
      sixWireParityInstrument SixWireOp.infallerParityCheck = some sixWireParityKraus ∧
      preExecAny.activePorts = Finset.univ ∧
      preExecAny.ancillaUsed = 1 ∧
      fullExecAny.activePorts = Finset.univ ∧
      fullExecAny.ancillaUsed = 1 ∧
      ((preExecAny.density.reindex sixWireDRChart).marginalRight = ρ_DR ∧
        (fullExecAny.density.reindex sixWireDRChart).marginalRight = ρ_DR) ∧
      prePort6 = sixWireComparisonDensity (qubitDephaseZ ρ_F) ∧
      (((prePort6.reindex sixWireABChart).marginalRight.matrix (0, 0) (0, 0)).re = 72 / 81 ∧
        ((fullPort6.reindex sixWireABChart).marginalRight.matrix (0, 0) (0, 0)).re = 40 / 81) ∧
      sourceAfterZB.matrix ((0, 0), (0, 0)) ((1, 1), (0, 0)) = -(8 / 27 : ℂ)) ∧
    ((prePort6.reindex sixWireABChart).marginalRight = FilteredPortSource.abData ∧
      FilteredPortSource.abData.matrix (0, 0) (1, 1) = (8 / 27 : ℂ) ∧
      FilteredPortSource.abData.matrix (0, 1) (0, 1) = (1 / 81 : ℂ) ∧
      bellOverlap ((prePort6.reindex sixWireABChart).marginalRight) = 64 / 81 ∧
      (64 / 81 : ℝ) - 1 / 20 = 1199 / 1620) ∧
    ((prePort6.reindex sixWireEarlyBChart).marginalRight = FilteredPortSource.bBlock ∧
      purity ((prePort6.reindex sixWireEarlyBChart).marginalRight) = 5249 / 6561 ∧
      purity ((prePort6.reindex sixWireEarlyBChart).marginalRight.marginalRight) = 65 / 81 ∧
      purity (((prePort6.reindex sixWireEarlyBChart).marginalRight.reindex
        (Equiv.prodComm Qubit Qubit)).marginalRight) = 6401 / 6561 ∧
      (prePort6.reindex sixWireLateBChart).marginalRight = FilteredPortSource.lateB ∧
      purity ((prePort6.reindex sixWireLateBChart).marginalRight) = 5249 / 13122) ∧
    ((7 : ℝ) / 10 < bellOverlap ρ_AB ∧
      (2 : ℝ) / 3 < purity ρ_bBlock ∧ (2 : ℝ) / 3 < purity ρ_bData ∧
      (2 : ℝ) / 3 < purity ρ_bFlag ∧ purity ρ_late < 15 / 32 ∧
      (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
        (sixWireParityKraus idx)ᴴ * sixWireParityKraus idx = 1) ∧
      (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
        (Matrix.trace (sixWireParityCheckBranch idx prePort6)).re = 1) ∧
      (sixWireFlagGatedBellYes.PosSemidef ∧ (1 - sixWireFlagGatedBellYes).PosSemidef) ∧
      (∑ r : Qubit × Qubit, (sixWireFlagGatedYesKraus r)ᴴ * sixWireFlagGatedYesKraus r =
        sixWireFlagGatedBellYes) ∧
      ((Matrix.trace (sixWireFlagGatedBellYes * prePort6.matrix)).re = 64 / 81) ∧
      ((Matrix.trace (sixWireFlagGatedBellYes * prePort6.matrix)).re - 1 / 20 = 1199 / 1620) ∧
      ((∑ r : Qubit × Qubit,
        (Matrix.trace (sixWireParityCheckBranch ((0, 0), r) (sixWireFailedFlagBellDensity ρ_F))).re = 1) ∧
        (Matrix.trace (sixWireFlagGatedBellYes * (sixWireFailedFlagBellDensity ρ_F).matrix)).re = 0)) := by
  dsimp only
  have hpreAny := exec_realization1PreCheckWord ρ_F ρ_DR ρ_Anc
  have hfullAny := exec_realization1ProtocolWord ρ_F ρ_DR ρ_Anc
  have hpreBell := exec_realization1PreCheckWord ρ_F (Evaporation.bellDensity Qubit) ρ_Anc
  have hfullBell := exec_realization1ProtocolWord ρ_F (Evaporation.bellDensity Qubit) ρ_Anc
  have hDR_pres : ((execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F ρ_DR ρ_Anc)).density.reindex sixWireDRChart).marginalRight = ρ_DR ∧
      ((execSixWireWord realization1ProtocolWord
        (sixWireInitState ρ_F ρ_DR ρ_Anc)).density.reindex sixWireDRChart).marginalRight = ρ_DR := by
    rw [hpreAny, hfullAny]
    exact ⟨sixWireFullDensity_DRMarginal _ _ _ _, sixWireFullDensity_DRMarginal _ _ _ _⟩
  have hprePort6 : ((execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
        sixWirePortsChart).marginalRight = sixWireComparisonDensity (qubitDephaseZ ρ_F) := by
    rw [hpreBell]
    exact sixWireFullDensity_portsMarginal _ _ _ _
  have hfullPort6 : ((execSixWireWord realization1ProtocolWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
        sixWirePortsChart).marginalRight =
      sixWireProdDensity sourceAfterParity (qubitDephaseZ ρ_F)
        (Evaporation.bellDensity Qubit).marginalRight := by
    rw [hfullBell]
    exact sixWireFullDensity_portsMarginal _ _ _ _
  have hAB_prod : ∀ (ρ_P : Density FilteredPortSource.Ports) (σ_F σ_D : Density Qubit),
      ((sixWireProdDensity ρ_P σ_F σ_D).reindex sixWireABChart).marginalRight =
        ρ_P.marginalRight := by
    intro ρ_P σ_F σ_D
    unfold sixWireProdDensity sixWireABChart
    rw [density_reindex_trans, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans,
      marginalRight_prodAssoc, density_tensor_marginal]
  have hAB : (((execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
        sixWirePortsChart).marginalRight.reindex sixWireABChart).marginalRight =
      FilteredPortSource.abData := by
    rw [hprePort6]; exact hAB_prod _ _ _
  have hAB_full : (((execSixWireWord realization1ProtocolWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
        sixWirePortsChart).marginalRight.reindex sixWireABChart).marginalRight =
      sourceAfterParity.marginalRight := by
    rw [hfullPort6]; exact hAB_prod _ _ _
  have hpop_diff :
      ((((execSixWireWord realization1PreCheckWord
          (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
            sixWirePortsChart).marginalRight.reindex sixWireABChart).marginalRight.matrix
          (0, 0) (0, 0)).re = 72 / 81 ∧
      ((((execSixWireWord realization1ProtocolWord
          (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
            sixWirePortsChart).marginalRight.reindex sixWireABChart).marginalRight.matrix
          (0, 0) (0, 0)).re = 40 / 81 := by
    rw [hAB, hAB_full]
    exact ⟨by norm_num [ab_data_entry], sourceAfterParity_ab_zero_zero⟩
  have hcounts : Fintype.card (Fin 6) = 6 ∧
      realization1Protocol.formationQubits = 1 ∧
      realization1Protocol.word.count SixWireOp.freshAncillaReset ≤ 1 ∧
      realization1Protocol.word.length ≤ 16 ∧
      (realization1Protocol.word.filterMap fun op =>
        match op with | SixWireOp.releasePort w => some w | _ => none) =
        [wire6B, wire6FlagB, wire6F, wire6D, wire6A, wire6FlagA] ∧
      SixWireOp.infallerParityCheck ∈ realization1Protocol.word ∧
      sixWireParityInstrument SixWireOp.infallerParityCheck = some sixWireParityKraus ∧
      (execSixWireWord realization1PreCheckWord
        (sixWireInitState ρ_F ρ_DR ρ_Anc)).activePorts = Finset.univ ∧
      (execSixWireWord realization1PreCheckWord
        (sixWireInitState ρ_F ρ_DR ρ_Anc)).ancillaUsed = 1 ∧
      (execSixWireWord realization1ProtocolWord
        (sixWireInitState ρ_F ρ_DR ρ_Anc)).activePorts = Finset.univ ∧
      (execSixWireWord realization1ProtocolWord
        (sixWireInitState ρ_F ρ_DR ρ_Anc)).ancillaUsed = 1 ∧
      (((execSixWireWord realization1PreCheckWord
          (sixWireInitState ρ_F ρ_DR ρ_Anc)).density.reindex sixWireDRChart).marginalRight = ρ_DR ∧
        ((execSixWireWord realization1ProtocolWord
          (sixWireInitState ρ_F ρ_DR ρ_Anc)).density.reindex sixWireDRChart).marginalRight = ρ_DR) ∧
      ((execSixWireWord realization1PreCheckWord
        (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
          sixWirePortsChart).marginalRight = sixWireComparisonDensity (qubitDephaseZ ρ_F) ∧
      (((((execSixWireWord realization1PreCheckWord
          (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
            sixWirePortsChart).marginalRight.reindex sixWireABChart).marginalRight.matrix
          (0, 0) (0, 0)).re = 72 / 81 ∧
        ((((execSixWireWord realization1ProtocolWord
          (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
            sixWirePortsChart).marginalRight.reindex sixWireABChart).marginalRight.matrix
          (0, 0) (0, 0)).re = 40 / 81) ∧
      sourceAfterZB.matrix ((0, 0), (0, 0)) ((1, 1), (0, 0)) = -(8 / 27 : ℂ) := by
    refine ⟨by decide, rfl, by decide, by decide, rfl, by decide, rfl,
      by rw [hpreAny], by rw [hpreAny], by rw [hfullAny], by rw [hfullAny],
      hDR_pres, hprePort6, hpop_diff, sourceAfterZB_coherence_flipped⟩
  have hEarlyB_gen : ∀ σ_F : Density Qubit,
      ((sixWireComparisonDensity σ_F).reindex sixWireEarlyBChart).marginalRight =
        FilteredPortSource.bBlock := by
    intro σ_F
    unfold sixWireComparisonDensity sixWireProdDensity sixWireEarlyBChart
    rw [density_reindex_trans, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans,
      ← density_reindex_trans, marginalRight_prodAssoc]
    have hre : (FilteredPortSource.source.tensor
        (σ_F.tensor (Evaporation.bellDensity Qubit).marginalRight)).reindex
          (Equiv.prodCongr FilteredPortSource.bChart (Equiv.refl _)) =
        (FilteredPortSource.source.reindex FilteredPortSource.bChart).tensor
          (σ_F.tensor (Evaporation.bellDensity Qubit).marginalRight) := by
      apply density_ext
      ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      simp [Density.reindex, Density.tensor, Matrix.submatrix_apply]
    rw [hre, density_tensor_marginal]
    rfl
  have hLateB_gen : ∀ σ_F : Density Qubit,
      ((sixWireComparisonDensity σ_F).reindex sixWireLateBChart).marginalRight =
        FilteredPortSource.lateB := by
    intro σ_F
    unfold sixWireComparisonDensity sixWireProdDensity sixWireLateBChart
    rw [density_reindex_trans, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans,
      ← density_reindex_trans]
    have hre : (FilteredPortSource.source.tensor
        (σ_F.tensor (Evaporation.bellDensity Qubit).marginalRight)).reindex
          (Equiv.prodCongr FilteredPortSource.bChart (Equiv.prodComm Qubit Qubit)) =
        (FilteredPortSource.source.reindex FilteredPortSource.bChart).tensor
          ((σ_F.tensor (Evaporation.bellDensity Qubit).marginalRight).reindex
            (Equiv.prodComm Qubit Qubit)) := by
      apply density_ext
      ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      simp [Density.reindex, Density.tensor, Matrix.submatrix_apply]
    have hcomm : ((σ_F.tensor (Evaporation.bellDensity Qubit).marginalRight).reindex
        (Equiv.prodComm Qubit Qubit)).marginalRight =
        (Evaporation.bellDensity Qubit).marginalRight := by
      apply density_ext
      ext a b
      change (∑ k : Qubit, σ_F.matrix k k *
        (Evaporation.bellDensity Qubit).marginalRight.matrix a b) = _
      rw [← Finset.sum_mul]
      change σ_F.matrix.trace * (Evaporation.bellDensity Qubit).marginalRight.matrix a b = _
      rw [σ_F.trace_one, one_mul]
    rw [hre, marginalRight_prodProdProdComm, hcomm]
    rfl
  have hEarlyB : (((execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
        sixWirePortsChart).marginalRight.reindex sixWireEarlyBChart).marginalRight =
      FilteredPortSource.bBlock := by
    rw [hprePort6]; exact hEarlyB_gen (qubitDephaseZ ρ_F)
  have hLateB : (((execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
        sixWirePortsChart).marginalRight.reindex sixWireLateBChart).marginalRight =
      FilteredPortSource.lateB := by
    rw [hprePort6]; exact hLateB_gen (qubitDephaseZ ρ_F)
  have hcoh : FilteredPortSource.abData.matrix (0, 0) (1, 1) = (8 / 27 : ℂ) := by
    norm_num [ab_data_entry]
  have hfail : FilteredPortSource.abData.matrix (0, 1) (0, 1) = (1 / 81 : ℂ) := by
    norm_num [ab_data_entry]
  have hret := realization1_bell_yes_and_purity_return ρ_AB E_yes hE_le e_lead he_lead hp_yes
    ρ_bBlock ρ_bData ρ_bFlag ρ_late hB_dist hData_dist hFlag_dist hLate_dist
  have hkraus := realization1_pauli_parity_kraus_complete
  have htotal_prob : ∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
      (Matrix.trace (sixWireParityCheckBranch idx
        ((execSixWireWord realization1PreCheckWord
          (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
            sixWirePortsChart).marginalRight)).re = 1 := by
    have hsumC : (∑ idx : (Qubit × Qubit) × (Qubit × Qubit),
        Matrix.trace (sixWireParityCheckBranch idx
          ((execSixWireWord realization1PreCheckWord
            (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
              sixWirePortsChart).marginalRight)) = 1 := by
      have hstep : ∀ idx, Matrix.trace (sixWireParityCheckBranch idx
            ((execSixWireWord realization1PreCheckWord
              (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
                sixWirePortsChart).marginalRight) =
          Matrix.trace (((sixWireParityKraus idx)ᴴ * sixWireParityKraus idx) *
            ((execSixWireWord realization1PreCheckWord
              (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
                sixWirePortsChart).marginalRight.matrix) := by
        intro idx
        unfold sixWireParityCheckBranch
        rw [Matrix.trace_mul_cycle]
      simp_rw [hstep, ← Matrix.trace_sum, ← Finset.sum_mul, sixWireParityKraus_complete,
        Matrix.one_mul]
      exact ((execSixWireWord realization1PreCheckWord
        (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
          sixWirePortsChart).marginalRight.trace_one
    have hre := congrArg Complex.re hsumC
    simpa [Complex.re_sum] using hre
  have hgated_exec : (Matrix.trace (sixWireFlagGatedBellYes *
      ((execSixWireWord realization1PreCheckWord
        (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)).density.reindex
          sixWirePortsChart).marginalRight.matrix)).re = 64 / 81 := by
    rw [hprePort6]; exact trace_sixWireFlagGatedBellYes_comparison (qubitDephaseZ ρ_F)
  have hungated_failed : ∑ r : Qubit × Qubit,
      (Matrix.trace (sixWireParityCheckBranch ((0, 0), r) (sixWireFailedFlagBellDensity ρ_F))).re = 1 := by
    have hAB_fail : ((sixWireFailedFlagBellDensity ρ_F).reindex sixWireABChart).marginalRight =
        Evaporation.bellDensity Qubit := by
      unfold sixWireFailedFlagBellDensity sixWireProdDensity sixWireABChart
      rw [density_reindex_trans, ← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans,
        marginalRight_prodAssoc, density_tensor_marginal, density_tensor_marginal]
    have hρ_sub : (sixWireFailedFlagBellDensity ρ_F).matrix =
        ((sixWireFailedFlagBellDensity ρ_F).reindex sixWireABChart).matrix.submatrix
          sixWireABChart sixWireABChart := by
      ext x y; simp [Density.reindex, Matrix.submatrix_apply]
    have hbell1 : bellOverlap (Evaporation.bellDensity Qubit) = 1 := by
      norm_num [bellOverlap, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, bell_density_entry, Qubit]
    have hbranch : ∀ r : Qubit × Qubit,
        (Matrix.trace (sixWireParityCheckBranch ((0, 0), r) (sixWireFailedFlagBellDensity ρ_F))).re =
          1 / 4 := by
      intro r
      have hKsq : (privateBankParityKraus ((0, 0), r))ᴴ * privateBankParityKraus ((0, 0), r) =
          ((1 / 4 : ℝ) : ℂ) • (Evaporation.bellDensity Qubit).matrix := by
        rw [hkraus.2.2.2.2.2.1 ((0, 0), r)]
        unfold privateBankParityKraus
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hkraus.2.1 (0, 0) (0, 0)]
        simp only [ite_true, hkraus.2.2.2.1]
        congr 1; norm_num
      have htr : Matrix.trace (sixWireParityCheckBranch ((0, 0), r) (sixWireFailedFlagBellDensity ρ_F)) =
          ((1 / 4 : ℝ) : ℂ) * Matrix.trace ((Evaporation.bellDensity Qubit).matrix *
            (Evaporation.bellDensity Qubit).matrix) := by
        unfold sixWireParityCheckBranch
        rw [Matrix.trace_mul_cycle, sixWireParityKraus_mul ((0, 0), r), hKsq, hρ_sub,
          submatrix_mul_submatrix, trace_submatrix_equiv, trace_kronecker_one_mul]
        change Matrix.trace ((((1 / 4 : ℝ) : ℂ) • (Evaporation.bellDensity Qubit).matrix) *
          (((sixWireFailedFlagBellDensity ρ_F).reindex sixWireABChart).marginalRight).matrix) = _
        rw [hAB_fail, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      rw [htr]
      have hre_mul : (((1 / 4 : ℝ) : ℂ) * Matrix.trace ((Evaporation.bellDensity Qubit).matrix *
          (Evaporation.bellDensity Qubit).matrix)).re =
          (1 / 4 : ℝ) * bellOverlap (Evaporation.bellDensity Qubit) := by
        simp [bellOverlap]
      rw [hre_mul, hbell1]
      norm_num
    simp_rw [hbranch]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Qubit]
    norm_num
  refine ⟨hcounts,
    ⟨hAB, hcoh, hfail, by rw [hAB, ab_bell_overlap], by norm_num⟩,
    ⟨hEarlyB, by rw [hEarlyB, b_block_purity], by rw [hEarlyB]; exact b_data_purity,
      by rw [hEarlyB]; exact b_flag_purity, hLateB, by rw [hLateB, late_B_purity]⟩,
    ⟨hret.2.2.2.2.2.1, hret.2.2.2.2.2.2.2.2.1.1, hret.2.2.2.2.2.2.2.2.1.2.1,
      hret.2.2.2.2.2.2.2.2.1.2.2, hret.2.2.2.2.2.2.2.2.2.1, sixWireParityKraus_complete,
      htotal_prob, sixWireFlagGatedBellYes_effect_bounds, sixWireFlagGatedYesKraus_sum_eq,
      hgated_exec, by rw [hgated_exec]; norm_num,
      ⟨hungated_failed, trace_sixWireFlagGatedBellYes_failedFlag ρ_F⟩⟩⟩

/-! ============================================================================
### Part B: Global JT Dilaton Positivity, Permanent Shutdown Guard, & Chronology
============================================================================ -/

/-- Global JT strip metric `g_JT(L, σ)((dτ₁, dσ₁), (dτ₂, dσ₂)) = (L / cos σ)² (-dτ₁ dτ₂ + dσ₁ dσ₂)`
on `(-π/2, π/2) × ℝ`. -/
def jtStripMetric (L σ : ℝ) (u w : ℝ × ℝ) : ℝ :=
  (L / Real.cos σ) ^ 2 * (-u.1 * w.1 + u.2 * w.2)

/-- Spatial JT Green kernel `G_s(x)` on `[-π/2, π/2]` for a target point `s ∈ (-π/2, π/2)`. -/
def jtGreen (s x : ℝ) : ℝ :=
  if x ≤ s then (1 - Real.sin s) * (1 + Real.sin x) / 2
  else (1 + Real.sin s) * (1 - Real.sin x) / 2

/-- Explicit global static-base JT dilaton `φ_base(A_0, φ_0, σ, τ) = φ_0 + A_0 / cos σ`. -/
def jtExplicitDilaton (A_0 φ_0 σ _τ : ℝ) : ℝ :=
  φ_0 + A_0 / Real.cos σ

private theorem jtGreen_nonneg_and_le {s x : ℝ}
    (hs : s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hx : x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    0 ≤ jtGreen s x ∧ jtGreen s x ≤ (Real.cos s) ^ 2 / 2 := by
  have h1 : -1 ≤ Real.sin s ∧ Real.sin s ≤ 1 := ⟨Real.neg_one_le_sin s, Real.sin_le_one s⟩
  have h2 : -1 ≤ Real.sin x ∧ Real.sin x ≤ 1 := ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  have hs' : s ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hs.1], hs.2⟩
  have hx' : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [hx.1], hx.2⟩
  have hcos : (Real.cos s) ^ 2 = (1 - Real.sin s) * (1 + Real.sin s) := by
    nlinarith [Real.sin_sq_add_cos_sq s]
  unfold jtGreen
  split_ifs with h
  · constructor
    · have ha : 0 ≤ 1 - Real.sin s := by linarith
      have hb : 0 ≤ 1 + Real.sin x := by linarith
      positivity
    · have hsin : Real.sin x ≤ Real.sin s :=
        Real.strictMonoOn_sin.monotoneOn hx' hs' h
      rw [hcos]
      nlinarith
  · push_neg at h
    constructor
    · have ha : 0 ≤ 1 + Real.sin s := by linarith
      have hb : 0 ≤ 1 - Real.sin x := by linarith
      positivity
    · have hsin : Real.sin s ≤ Real.sin x :=
        Real.strictMonoOn_sin.monotoneOn hs' hx' (le_of_lt h)
      rw [hcos]
      nlinarith

private theorem jtGreen_integral {s : ℝ} (hs : s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    (∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen s x) =
      Real.pi / 2 - s * Real.sin s - Real.cos s := by
  have hL : (∫ x in (-Real.pi / 2)..s, jtGreen s x) =
      (1 - Real.sin s) / 2 * (s - Real.cos s + Real.pi / 2) := by
    have hcongr : ∀ x ∈ Set.uIcc (-Real.pi / 2) s,
        jtGreen s x = (1 - Real.sin s) * (1 + Real.sin x) / 2 := by
      intro x hx
      rw [Set.uIcc_of_le hs.1] at hx
      simp [jtGreen, hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun x => (1 - Real.sin s) / 2 * (x - Real.cos x)
    have hF : ∀ x ∈ Set.uIcc (-Real.pi / 2) s,
        HasDerivAt F ((1 - Real.sin s) * (1 + Real.sin x) / 2) x := fun x _ => by
      have hd := ((hasDerivAt_id x).sub (Real.hasDerivAt_cos x)).const_mul ((1 - Real.sin s) / 2)
      convert hd using 1; ring
    have hcont : ContinuousOn (fun x => (1 - Real.sin s) * (1 + Real.sin x) / 2)
        (Set.uIcc (-Real.pi / 2) s) :=
      ((continuous_const.mul (continuous_const.add Real.continuous_sin)).div_const 2).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp only [F, neg_div, Real.cos_neg, Real.cos_pi_div_two]
    ring
  have hR : (∫ x in s..(Real.pi / 2), jtGreen s x) =
      (1 + Real.sin s) / 2 * (Real.pi / 2 - s - Real.cos s) := by
    have hcongr : ∀ x ∈ Set.uIcc s (Real.pi / 2),
        jtGreen s x = (1 + Real.sin s) * (1 - Real.sin x) / 2 := by
      intro x hx
      rw [Set.uIcc_of_le hs.2] at hx
      unfold jtGreen
      split_ifs with hle
      · have heq : x = s := le_antisymm hle hx.1
        subst heq; ring
      · rfl
    rw [intervalIntegral.integral_congr hcongr]
    let F : ℝ → ℝ := fun x => (1 + Real.sin s) / 2 * (x + Real.cos x)
    have hF : ∀ x ∈ Set.uIcc s (Real.pi / 2),
        HasDerivAt F ((1 + Real.sin s) * (1 - Real.sin x) / 2) x := fun x _ => by
      have hd := ((hasDerivAt_id x).add (Real.hasDerivAt_cos x)).const_mul ((1 + Real.sin s) / 2)
      convert hd using 1; ring
    have hcont : ContinuousOn (fun x => (1 + Real.sin s) * (1 - Real.sin x) / 2)
        (Set.uIcc s (Real.pi / 2)) :=
      ((continuous_const.mul (continuous_const.sub Real.continuous_sin)).div_const 2).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp only [F, Real.cos_pi_div_two]
    ring
  have hintL : IntervalIntegrable (jtGreen s) MeasureTheory.volume (-Real.pi / 2) s := by
    have hcont : ContinuousOn (fun x => (1 - Real.sin s) * (1 + Real.sin x) / 2)
        (Set.uIcc (-Real.pi / 2) s) :=
      ((continuous_const.mul (continuous_const.add Real.continuous_sin)).div_const 2).continuousOn
    exact hcont.intervalIntegrable.congr fun x hx => by
      rw [Set.uIoc_of_le hs.1] at hx
      simp [jtGreen, hx.2]
  have hintR : IntervalIntegrable (jtGreen s) MeasureTheory.volume s (Real.pi / 2) := by
    have hcont : ContinuousOn (fun x => (1 + Real.sin s) * (1 - Real.sin x) / 2)
        (Set.uIcc s (Real.pi / 2)) :=
      ((continuous_const.mul (continuous_const.sub Real.continuous_sin)).div_const 2).continuousOn
    exact hcont.intervalIntegrable.congr fun x hx => by
      rw [Set.uIoc_of_le hs.2] at hx
      have hnot : ¬(x ≤ s) := not_le.mpr hx.1
      simp [jtGreen, hnot]
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hL, hR]
  ring

private theorem jtGreen_integral_le_quarter_pi_cos_sq {s : ℝ}
    (hs : s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    Real.pi / 2 - s * Real.sin s - Real.cos s ≤ (Real.pi / 4) * (Real.cos s) ^ 2 := by
  let h : ℝ → ℝ := fun t => (Real.pi / 4) * (Real.cos t) ^ 2 - (Real.pi / 2 - t * Real.sin t - Real.cos t)
  have hnonneg_pos : ∀ t ∈ Set.Icc 0 (Real.pi / 2), 0 ≤ h t := by
    intro t ht
    have hderiv : ∀ x ∈ Set.Icc 0 (Real.pi / 2),
        HasDerivAt h (Real.cos x * (x - (Real.pi / 2) * Real.sin x)) x := fun x _ => by
      have hd1 : HasDerivAt (fun u => (Real.pi / 4) * (Real.cos u) ^ 2)
          ((Real.pi / 4) * (2 * Real.cos x * (-Real.sin x))) x := by
        have hp := (Real.hasDerivAt_cos x).pow 2
        convert hp.const_mul (Real.pi / 4) using 1; ring
      have hd2 : HasDerivAt (fun u => Real.pi / 2 - u * Real.sin u - Real.cos u)
          (-(Real.sin x + x * Real.cos x) - (-Real.sin x)) x := by
        have hmul := (hasDerivAt_id x).mul (Real.hasDerivAt_sin x)
        have hsub := ((hasDerivAt_const x (Real.pi / 2)).sub hmul).sub (Real.hasDerivAt_cos x)
        convert hsub using 1; simp
      convert hd1.sub hd2 using 1; ring
    have hanti : AntitoneOn h (Set.Icc 0 (Real.pi / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc 0 (Real.pi / 2) := interior_subset hx
        rw [(hderiv x hx').deriv]
        have hcos_nn : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx'.1, Real.pi_pos], hx'.2⟩
        have hsin_ge : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx'.1 hx'.2
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hle0 : x - (Real.pi / 2) * Real.sin x ≤ 0 := by
          have h1 : (Real.pi / 2) * (2 / Real.pi * x) ≤ (Real.pi / 2) * Real.sin x :=
            mul_le_mul_of_nonneg_left hsin_ge (by positivity)
          have h2 : (Real.pi / 2) * (2 / Real.pi * x) = x := by
            field_simp [ne_of_gt hpi_pos]
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hcos_nn hle0
    have htop : h (Real.pi / 2) = 0 := by
      simp [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hle := hanti ht ⟨by linarith [Real.pi_pos], le_rfl⟩ ht.2
    linarith
  by_cases hs0 : 0 ≤ s
  · have := hnonneg_pos s ⟨hs0, hs.2⟩; dsimp only [h] at this; linarith
  · push_neg at hs0
    have hmem : -s ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith [hs.1]⟩
    have := hnonneg_pos (-s) hmem
    dsimp only [h] at this
    rw [Real.cos_neg, Real.sin_neg] at this
    linarith

private theorem jtGreen_ftc_identity
    (κ w_bdy s : ℝ) (hs : s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (w w' J T : ℝ → ℝ)
    (hw_L : w (-Real.pi / 2) = w_bdy) (hw_R : w (Real.pi / 2) = w_bdy)
    (hw_deriv : ∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), HasDerivAt w (w' x) x)
    (hJw : ∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), Real.cos x * J x = w' x)
    (hJ_deriv : ∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), HasDerivAt J (-κ * T x) x)
    (hT_cont : ContinuousOn T (Set.Icc (-Real.pi / 2) (Real.pi / 2))) :
    w s = w_bdy + κ * ∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen s x * T x := by
  have hsubL : Set.uIcc (-Real.pi / 2) s ⊆ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
    rw [Set.uIcc_of_le hs.1]; exact fun x hx => ⟨hx.1, hx.2.trans hs.2⟩
  have hsubR : Set.uIcc s (Real.pi / 2) ⊆ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
    rw [Set.uIcc_of_le hs.2]; exact fun x hx => ⟨hs.1.trans hx.1, hx.2⟩
  let F1 : ℝ → ℝ := fun x =>
    -((1 - Real.sin s) * (1 + Real.sin x) / 2) * J x + (1 - Real.sin s) / 2 * w x
  have hF1 : ∀ x ∈ Set.uIcc (-Real.pi / 2) s,
      HasDerivAt F1 (κ * ((1 - Real.sin s) * (1 + Real.sin x) / 2 * T x)) x := by
    intro x hx
    have hxm := hsubL hx
    have hG : HasDerivAt (fun u => (1 - Real.sin s) * (1 + Real.sin u) / 2)
        ((1 - Real.sin s) * Real.cos x / 2) x := by
      have hd := (((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_sin x)).const_mul
        (1 - Real.sin s)).div_const 2
      convert hd using 1; ring
    have hprod := (hG.neg.mul (hJ_deriv x hxm)).add ((hw_deriv x hxm).const_mul ((1 - Real.sin s) / 2))
    convert hprod using 1
    simp only [Pi.neg_apply]
    have hcosJ := hJw x hxm
    linear_combination (1 - Real.sin s) / 2 * hcosJ
  let F2 : ℝ → ℝ := fun x =>
    -((1 + Real.sin s) * (1 - Real.sin x) / 2) * J x - (1 + Real.sin s) / 2 * w x
  have hF2 : ∀ x ∈ Set.uIcc s (Real.pi / 2),
      HasDerivAt F2 (κ * ((1 + Real.sin s) * (1 - Real.sin x) / 2 * T x)) x := by
    intro x hx
    have hxm := hsubR hx
    have hG : HasDerivAt (fun u => (1 + Real.sin s) * (1 - Real.sin u) / 2)
        (-(1 + Real.sin s) * Real.cos x / 2) x := by
      have hd := (((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_sin x)).const_mul
        (1 + Real.sin s)).div_const 2
      convert hd using 1; ring
    have hprod := (hG.neg.mul (hJ_deriv x hxm)).sub ((hw_deriv x hxm).const_mul ((1 + Real.sin s) / 2))
    convert hprod using 1
    simp only [Pi.neg_apply]
    have hcosJ := hJw x hxm
    linear_combination -((1 + Real.sin s) / 2) * hcosJ
  have hcontL : ContinuousOn (fun x => (1 - Real.sin s) * (1 + Real.sin x) / 2 * T x)
      (Set.uIcc (-Real.pi / 2) s) :=
    (((continuous_const.mul (continuous_const.add Real.continuous_sin)).div_const 2).continuousOn).mul
      (hT_cont.mono hsubL)
  have hcontR : ContinuousOn (fun x => (1 + Real.sin s) * (1 - Real.sin x) / 2 * T x)
      (Set.uIcc s (Real.pi / 2)) :=
    (((continuous_const.mul (continuous_const.sub Real.continuous_sin)).div_const 2).continuousOn).mul
      (hT_cont.mono hsubR)
  have hintL_eq : (∫ x in (-Real.pi / 2)..s, jtGreen s x * T x) =
      ∫ x in (-Real.pi / 2)..s, (1 - Real.sin s) * (1 + Real.sin x) / 2 * T x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hs.1] at hx; simp [jtGreen, hx.2]
  have hintR_eq : (∫ x in s..(Real.pi / 2), jtGreen s x * T x) =
      ∫ x in s..(Real.pi / 2), (1 + Real.sin s) * (1 - Real.sin x) / 2 * T x :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le hs.2] at hx
      unfold jtGreen
      split_ifs with hle
      · have heq : x = s := le_antisymm hle hx.1
        subst heq; ring
      · rfl
  have hintL : IntervalIntegrable (fun x => jtGreen s x * T x) MeasureTheory.volume (-Real.pi / 2) s :=
    hcontL.intervalIntegrable.congr fun x hx => by
      rw [Set.uIoc_of_le hs.1] at hx; simp [jtGreen, hx.2]
  have hintR : IntervalIntegrable (fun x => jtGreen s x * T x) MeasureTheory.volume s (Real.pi / 2) :=
    hcontR.intervalIntegrable.congr fun x hx => by
      rw [Set.uIoc_of_le hs.2] at hx
      have hnot : ¬(x ≤ s) := not_le.mpr hx.1
      simp [jtGreen, hnot]
  have hftcL := intervalIntegral.integral_eq_sub_of_hasDerivAt hF1
    (continuousOn_const.mul hcontL).intervalIntegrable
  have hftcR := intervalIntegral.integral_eq_sub_of_hasDerivAt hF2
    (continuousOn_const.mul hcontR).intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftcL hftcR
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hintL_eq, hintR_eq,
    mul_add, hftcL, hftcR]
  simp only [F1, F2, hw_L, hw_R, Real.sin_pi_div_two]
  rw [show Real.sin (-Real.pi / 2) = -1 by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]]
  ring

/-- Theorem 3 (Part B1 — Global JT strip metric, spatial Green identity, analytic elimination
laws, & strict interior dilaton positivity `φ(σ, τ) > 0`):
1. The global JT strip metric `(L / cos σ)² (-dτ² + dσ²)` has strictly positive conformal factor
   `(L / cos σ)² > 0` for all `L > 0` and `σ ∈ (-π/2, π/2)`;
2. The spatial JT Green kernel `jtGreen s x` is nonnegative, bounded by `(cos s)² / 2`, vanishes at
   `±π/2`, integrates exactly to `π/2 - s sin s - cos s ≤ (π/4) (cos s)²`, and satisfies the
   exact FTC spatial JT Green identity `w(s) = w_bdy + κ ∫_{-π/2}^{π/2} G_s(x) T(x) dx` for any
   `C²` dilaton profile solving `-(w'/cos)' = κ T`;
3. **Analytic elimination laws:**
   - Wire-length Hölder elimination: for `a, ℓ, v, S > 0` and `P * S² ≥ a * π³`,
     `(P + a * ℓ / v²) * (S + ℓ * v)² ≥ a * (π + ℓ)³`;
   - Opening elimination (`η = 41/50`): for every `η > 0` and `z > 0`,
     `η / z - 4 / (1 + z) ≥ -(2 - √η)²`;
4. **Strict interior dilaton positivity `φ(σ, τ) > 0`:**
   - Explicit closed-form positive global JT dilaton `jtExplicitDilaton A_0 φ_0 σ τ = φ_0 + A_0 / cos σ > 0`
     (and its Green-sourced extension `φ_0 + (A_0 + κ ∫ G_s T) / cos s > 0` for any `T ≥ 0`) on
     all of `(-π/2, π/2) × ℝ`;
   - `N`-last strict interior positivity: given `κ > 0`, `B_aux ≥ 1/10`, `N > 240 * π * (M_δ / 2 + B_vac)`,
     with `β = N / (24 * π)`, any dilaton obeying `Φ ≥ κ * (β * B_aux - M_δ / 2 - B_vac)` is
     strictly positive (`Φ > 0`). -/
theorem realization2_jt_strip_green_and_dilaton_positivity :
    (∀ (L σ : ℝ), 0 < L → σ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
      0 < (L / Real.cos σ) ^ 2 ∧ jtStripMetric L σ (1, 0) (1, 0) < 0 ∧
      0 < jtStripMetric L σ (0, 1) (0, 1)) ∧
    (∀ s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      (∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
        0 ≤ jtGreen s x ∧ jtGreen s x ≤ (Real.cos s) ^ 2 / 2) ∧
      jtGreen s (-Real.pi / 2) = 0 ∧ jtGreen s (Real.pi / 2) = 0 ∧
      (∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen s x) =
        Real.pi / 2 - s * Real.sin s - Real.cos s ∧
      Real.pi / 2 - s * Real.sin s - Real.cos s ≤ (Real.pi / 4) * (Real.cos s) ^ 2) ∧
    (∀ (κ w_bdy s : ℝ), s ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) →
      ∀ (w w' J T : ℝ → ℝ),
        w (-Real.pi / 2) = w_bdy → w (Real.pi / 2) = w_bdy →
        (∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), HasDerivAt w (w' x) x) →
        (∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), Real.cos x * J x = w' x) →
        (∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), HasDerivAt J (-κ * T x) x) →
        ContinuousOn T (Set.Icc (-Real.pi / 2) (Real.pi / 2)) →
        w s = w_bdy + κ * ∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen s x * T x) ∧
    (∀ (a ℓ v S P : ℝ), 0 < a → 0 < ℓ → 0 < v → 0 < S → a * Real.pi ^ 3 ≤ P * S ^ 2 →
      a * (Real.pi + ℓ) ^ 3 ≤ (P + a * ℓ / v ^ 2) * (S + ℓ * v) ^ 2) ∧
    (∀ (η z : ℝ), 0 < η → 0 < z →
      -(2 - Real.sqrt η) ^ 2 ≤ η / z - 4 / (1 + z)) ∧
    (∀ (A_0 φ_0 σ τ : ℝ), 0 < A_0 → 0 ≤ φ_0 →
      σ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
      0 < jtExplicitDilaton A_0 φ_0 σ τ ∧
      ∀ (κ : ℝ) (T : ℝ → ℝ), 0 ≤ κ →
        (∀ x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), 0 ≤ T x) →
        ContinuousOn T (Set.Icc (-Real.pi / 2) (Real.pi / 2)) →
        0 < φ_0 + (A_0 + κ * ∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen σ x * T x) /
          Real.cos σ) ∧
    (∀ (κ N B_aux M_δ B_vac Φ : ℝ),
      0 < κ → 0 < N → (1 : ℝ) / 10 ≤ B_aux →
      240 * Real.pi * (M_δ / 2 + B_vac) < N →
      κ * ((N / (24 * Real.pi)) * B_aux - M_δ / 2 - B_vac) ≤ Φ →
      0 < Φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L σ hL hσ
    have hcos : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hσ.1], hσ.2⟩
    have hcf : 0 < (L / Real.cos σ) ^ 2 := by positivity
    refine ⟨hcf, ?_, ?_⟩
    · simp only [jtStripMetric]; nlinarith
    · simp only [jtStripMetric]; nlinarith
  · intro s hs
    refine ⟨fun x hx => jtGreen_nonneg_and_le hs hx, ?_, ?_, jtGreen_integral hs,
      jtGreen_integral_le_quarter_pi_cos_sq hs⟩
    · unfold jtGreen
      rw [if_pos hs.1, neg_div, Real.sin_neg, Real.sin_pi_div_two]
      ring
    · by_cases heq : Real.pi / 2 ≤ s
      · have hs_eq : s = Real.pi / 2 := le_antisymm hs.2 heq
        subst hs_eq; simp [jtGreen, Real.sin_pi_div_two]
      · simp [jtGreen, heq, Real.sin_pi_div_two]
  · intro κ w_bdy s hs w w' J T hwL hwR hwd hJw hJd hTc
    exact jtGreen_ftc_identity κ w_bdy s hs w w' J T hwL hwR hwd hJw hJd hTc
  · intro a ℓ v S P ha hℓ hv hS hP
    have hP_ge : a * Real.pi ^ 3 / S ^ 2 ≤ P := (div_le_iff₀ (sq_pos_of_pos hS)).mpr hP
    have hstep1 : (a * Real.pi ^ 3 / S ^ 2 + a * ℓ / v ^ 2) * (S + ℓ * v) ^ 2 ≤
        (P + a * ℓ / v ^ 2) * (S + ℓ * v) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    set t : ℝ := ℓ * v / S
    have ht_pos : 0 < t := by positivity
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have halg : (a * Real.pi ^ 3 / S ^ 2 + a * ℓ / v ^ 2) * (S + ℓ * v) ^ 2 -
        a * (Real.pi + ℓ) ^ 3 =
        (a / t ^ 2) * (Real.pi * t - ℓ) ^ 2 * (Real.pi * t ^ 2 + 2 * Real.pi * t + 2 * ℓ * t + ℓ) := by
      have hS_ne : S ≠ 0 := ne_of_gt hS
      have hv_ne : v ≠ 0 := ne_of_gt hv
      have hℓ_ne : ℓ ≠ 0 := ne_of_gt hℓ
      dsimp only [t]
      field_simp [hS_ne, hv_ne, hℓ_ne]
      ring
    have hnn : 0 ≤ (a / t ^ 2) * (Real.pi * t - ℓ) ^ 2 *
        (Real.pi * t ^ 2 + 2 * Real.pi * t + 2 * ℓ * t + ℓ) := by positivity
    linarith
  · intro η z hη hz
    have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
    have hz1 : 0 < z * (1 + z) := by positivity
    have hid : z * (1 + z) * (η / z - 4 / (1 + z) + (2 - Real.sqrt η) ^ 2) =
        ((2 - Real.sqrt η) * z - Real.sqrt η) ^ 2 := by
      have hz_ne : z ≠ 0 := ne_of_gt hz
      have h1z_ne : 1 + z ≠ 0 := ne_of_gt (by linarith)
      field_simp [hz_ne, h1z_ne]
      nlinarith [hsq]
    have hprod_nn : 0 ≤ z * (1 + z) * (η / z - 4 / (1 + z) + (2 - Real.sqrt η) ^ 2) := by
      rw [hid]; exact sq_nonneg _
    have hsum_nn : 0 ≤ η / z - 4 / (1 + z) + (2 - Real.sqrt η) ^ 2 := by
      by_contra hneg
      push_neg at hneg
      nlinarith
    linarith
  · intro A_0 φ_0 σ τ hA hφ hσ
    have hcos : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hσ.1], hσ.2⟩
    refine ⟨by unfold jtExplicitDilaton; positivity, ?_⟩
    intro κ T hκ hT_nn hT_cont
    have hσ_icc : σ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨le_of_lt hσ.1, le_of_lt hσ.2⟩
    have hint_nn : 0 ≤ ∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen σ x * T x := by
      apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      intro x hx
      exact mul_nonneg (jtGreen_nonneg_and_le hσ_icc hx).1 (hT_nn x hx)
    have hnum_pos : 0 < A_0 + κ * ∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen σ x * T x := by
      nlinarith
    have hdiv_pos : 0 < (A_0 + κ * ∫ x in (-Real.pi / 2)..(Real.pi / 2), jtGreen σ x * T x) /
        Real.cos σ := div_pos hnum_pos hcos
    linarith
  · intro κ N B_aux M_δ B_vac Φ hκ hNpos hB hN hΦ
    have hpi : 0 < Real.pi := Real.pi_pos
    have hβ_pos : 0 < N / (24 * Real.pi) := by positivity
    have hN_div : 10 * (M_δ / 2 + B_vac) < N / (24 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : 0 < 24 * Real.pi)]
      linarith
    have hinner : 0 < (N / (24 * Real.pi)) * B_aux - M_δ / 2 - B_vac := by nlinarith
    have hprod : 0 < κ * ((N / (24 * Real.pi)) * B_aux - M_δ / 2 - B_vac) := mul_pos hκ hinner
    linarith

/-! ### Part B2: Permanent Shutdown Guard by Free-Wave Reflection -/

/-- Free-wave Neumann-reflected clock field `C(τ, x) = F(τ + x) + F(τ - x)` on `ℝ × [0, π]`
(shifted strip coordinate `x = σ + π/2 ∈ [0, π]`). -/
def jtClockWave (F : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  F (τ + x) + F (τ - x)

/-- Free-wave Dirichlet-reflected rod field `R(τ, x) = G(τ + x) - G(τ - x)` on `ℝ × [0, π]`. -/
def jtRodWave (G : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  G (τ + x) - G (τ - x)

private theorem periodic_2pi_shift_to_slice (τ_off u : ℝ) :
    ∃ (k : ℤ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) Real.pi ∧
      (u = (τ_off + x) + k * (2 * Real.pi) ∨ u = (τ_off - x) + k * (2 * Real.pi)) := by
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let q : ℝ := (u - (τ_off - Real.pi)) / (2 * Real.pi)
  let k : ℤ := Int.floor q
  let r : ℝ := (u - (τ_off - Real.pi)) - (k : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have hk : (k : ℝ) ≤ q := Int.floor_le q
    have hmul := mul_le_mul_of_nonneg_right hk (le_of_lt h2pi)
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    dsimp only [r]; linarith
  have hr_lt : r < 2 * Real.pi := by
    have hk : q < (k : ℝ) + 1 := Int.lt_floor_add_one q
    have hmul := mul_lt_mul_of_pos_right hk h2pi
    rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
    dsimp only [r]; linarith
  by_cases hle : r ≤ Real.pi
  · refine ⟨k, Real.pi - r, ⟨by linarith, by linarith⟩, Or.inr ?_⟩
    dsimp only [r]; ring
  · push_neg at hle
    refine ⟨k, r - Real.pi, ⟨by linarith, by linarith⟩, Or.inl ?_⟩
    dsimp only [r]; ring

/-- Theorem 4 (Part B2 — Global JT permanent shutdown guard via free-wave reflection & causal-cone
non-reactivation):
Let `F, F', F'' : ℝ → ℝ` satisfy `HasDerivAt F (F' u) u`, `HasDerivAt F' (F'' u) u`, and
`2π`-periodicity `∀ u, F' (u + 2π) = F' u` (Neumann reflection on `x ∈ [0, π]`), and let
`G, G' : ℝ → ℝ` satisfy `HasDerivAt G (G' u) u` and `∀ u, G' (u + 2π) = G' u` (Dirichlet rod).
Suppose on the shutdown slice `τ = τ_off`, for every `x ∈ [0, π]`, the null derivatives satisfy
`|F' (τ_off + x) - 1/2| ≤ ε`, `|F' (τ_off - x) - 1/2| ≤ ε`, `|G' (τ_off + x) - 1/2| ≤ ε`, and
`|G' (τ_off - x) - 1/2| ≤ ε` with `0 ≤ ε < 1/4`. Then:
1. `C(τ, x) = jtClockWave F τ x` obeys the exact `1+1` wave equation `C_{ττ} - C_{xx} = 0` and
   exact Neumann boundary conditions `C_x(τ, 0) = 0` and `C_x(τ, π) = 0` for ALL `τ ∈ ℝ`;
2. Reflection preserves BOTH null-gradient bounds forever: for ALL `τ ∈ ℝ` and ALL `x ∈ ℝ`,
   `|F' (τ + x) - 1/2| ≤ ε`, `|F' (τ - x) - 1/2| ≤ ε`, and `C_τ(τ, x) ≥ 1 - 2ε > 1/2 > 0`;
3. For the Dirichlet rod `R(τ, x) = jtRodWave G τ x`, `R(τ, 0) = 0`, `|∂_+ R - 1/2| ≤ ε`, and
   `|∂_- R - (-1/2)| ≤ ε` hold for ALL `τ, x ∈ ℝ`;
4. **Causal-cone monotonicity & permanent non-reactivation:** for ANY `C¹` future causal curve
   `x : ℝ → ℝ` with `HasDerivAt x (x' τ) τ` and `|x' τ| ≤ 1` for all `τ ≥ τ_off`,
   `d/dτ C(τ, x(τ)) ≥ 1 - 2ε > 0`; hence if `C(τ_off, x(τ_off)) > s_off`, then for ALL `τ ≥ τ_off`,
   `C(τ, x(τ)) ≥ C(τ_off, x(τ_off)) + (1 - 2ε) * (τ - τ_off) > s_off`, and ANY interaction
   coupling `K : ℝ → ℝ` supported in `{c ≤ s_off}` vanishes identically (`K (C(τ, x(τ))) = 0`). -/
theorem realization2_jt_permanent_shutdown_guard
    (F F' F'' G G' : ℝ → ℝ) (τ_off s_off ε : ℝ)
    (hF : ∀ u, HasDerivAt F (F' u) u)
    (hF' : ∀ u, HasDerivAt F' (F'' u) u)
    (hF'_per : Function.Periodic F' (2 * Real.pi))
    (hG : ∀ u, HasDerivAt G (G' u) u)
    (hG'_per : Function.Periodic G' (2 * Real.pi))
    (_hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 4)
    (hF_slice : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      |F' (τ_off + x) - 1 / 2| ≤ ε ∧ |F' (τ_off - x) - 1 / 2| ≤ ε)
    (hG_slice : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
      |G' (τ_off + x) - 1 / 2| ≤ ε ∧ |G' (τ_off - x) - 1 / 2| ≤ ε) :
    (∀ τ x : ℝ,
      HasDerivAt (fun t => jtClockWave F t x) (F' (τ + x) + F' (τ - x)) τ ∧
      HasDerivAt (fun t => F' (t + x) + F' (t - x)) (F'' (τ + x) + F'' (τ - x)) τ ∧
      HasDerivAt (fun y => jtClockWave F τ y) (F' (τ + x) - F' (τ - x)) x ∧
      HasDerivAt (fun y => F' (τ + y) - F' (τ - y)) (F'' (τ + x) + F'' (τ - x)) x ∧
      (F'' (τ + x) + F'' (τ - x)) - (F'' (τ + x) + F'' (τ - x)) = 0 ∧
      HasDerivAt (fun y => jtClockWave F τ y) 0 0 ∧
      HasDerivAt (fun y => jtClockWave F τ y) 0 Real.pi) ∧
    (∀ τ x : ℝ,
      |F' (τ + x) - 1 / 2| ≤ ε ∧ |F' (τ - x) - 1 / 2| ≤ ε ∧
      1 - 2 * ε ≤ F' (τ + x) + F' (τ - x) ∧
      (1 : ℝ) / 2 < F' (τ + x) + F' (τ - x)) ∧
    (∀ τ x : ℝ,
      jtRodWave G τ 0 = 0 ∧
      HasDerivAt (fun t => jtRodWave G t x) (G' (τ + x) - G' (τ - x)) τ ∧
      HasDerivAt (fun y => jtRodWave G τ y) (G' (τ + x) + G' (τ - x)) x ∧
      |G' (τ + x) - 1 / 2| ≤ ε ∧ |(-G' (τ - x)) - (-1 / 2)| ≤ ε) ∧
    (∀ (x x' : ℝ → ℝ),
      (∀ τ ≥ τ_off, HasDerivAt x (x' τ) τ) →
      (∀ τ ≥ τ_off, |x' τ| ≤ 1) →
      s_off < jtClockWave F τ_off (x τ_off) →
      (∀ τ ≥ τ_off,
        HasDerivAt (fun t => jtClockWave F t (x t))
          (F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ)) τ ∧
        1 - 2 * ε ≤ F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ) ∧
        jtClockWave F τ_off (x τ_off) + (1 - 2 * ε) * (τ - τ_off) ≤ jtClockWave F τ (x τ) ∧
        s_off < jtClockWave F τ (x τ)) ∧
      (∀ (K : ℝ → ℝ), (∀ c, s_off < c → K c = 0) →
        ∀ τ ≥ τ_off, K (jtClockWave F τ (x τ)) = 0)) := by
  have hF_global : ∀ u : ℝ, |F' u - 1 / 2| ≤ ε := by
    intro u
    obtain ⟨k, x, hx, hplus | hminus⟩ := periodic_2pi_shift_to_slice τ_off u
    · rw [hplus, hF'_per.int_mul k (τ_off + x)]
      exact (hF_slice x hx).1
    · rw [hminus, hF'_per.int_mul k (τ_off - x)]
      exact (hF_slice x hx).2
  have hG_global : ∀ u : ℝ, |G' u - 1 / 2| ≤ ε := by
    intro u
    obtain ⟨k, x, hx, hplus | hminus⟩ := periodic_2pi_shift_to_slice τ_off u
    · rw [hplus, hG'_per.int_mul k (τ_off + x)]
      exact (hG_slice x hx).1
    · rw [hminus, hG'_per.int_mul k (τ_off - x)]
      exact (hG_slice x hx).2
  have hwave : ∀ τ x : ℝ,
      HasDerivAt (fun t => jtClockWave F t x) (F' (τ + x) + F' (τ - x)) τ ∧
      HasDerivAt (fun t => F' (t + x) + F' (t - x)) (F'' (τ + x) + F'' (τ - x)) τ ∧
      HasDerivAt (fun y => jtClockWave F τ y) (F' (τ + x) - F' (τ - x)) x ∧
      HasDerivAt (fun y => F' (τ + y) - F' (τ - y)) (F'' (τ + x) + F'' (τ - x)) x ∧
      (F'' (τ + x) + F'' (τ - x)) - (F'' (τ + x) + F'' (τ - x)) = 0 ∧
      HasDerivAt (fun y => jtClockWave F τ y) 0 0 ∧
      HasDerivAt (fun y => jtClockWave F τ y) 0 Real.pi := by
    intro τ x
    have hCt : HasDerivAt (fun t => jtClockWave F t x) (F' (τ + x) + F' (τ - x)) τ := by
      have h1 := (hF (τ + x)).comp τ ((hasDerivAt_id τ).add_const x)
      have h2 := (hF (τ - x)).comp τ ((hasDerivAt_id τ).sub_const x)
      simpa [jtClockWave] using h1.add h2
    have hCtt : HasDerivAt (fun t => F' (t + x) + F' (t - x)) (F'' (τ + x) + F'' (τ - x)) τ := by
      have h1 := (hF' (τ + x)).comp τ ((hasDerivAt_id τ).add_const x)
      have h2 := (hF' (τ - x)).comp τ ((hasDerivAt_id τ).sub_const x)
      simpa using h1.add h2
    have hCx : ∀ y : ℝ, HasDerivAt (fun z => jtClockWave F τ z) (F' (τ + y) - F' (τ - y)) y := by
      intro y
      have h1 := (hF (τ + y)).comp y ((hasDerivAt_id y).const_add τ)
      have h2 := (hF (τ - y)).comp y ((hasDerivAt_const y τ).sub (hasDerivAt_id y))
      convert h1.add h2 using 1
      ring
    have hCxx : HasDerivAt (fun y => F' (τ + y) - F' (τ - y)) (F'' (τ + x) + F'' (τ - x)) x := by
      have h1 := (hF' (τ + x)).comp x ((hasDerivAt_id x).const_add τ)
      have h2 := (hF' (τ - x)).comp x ((hasDerivAt_const x τ).sub (hasDerivAt_id x))
      convert h1.sub h2 using 1
      ring
    have hN0 : HasDerivAt (fun y => jtClockWave F τ y) 0 0 := by
      simpa using hCx 0
    have hNpi : HasDerivAt (fun y => jtClockWave F τ y) 0 Real.pi := by
      have hper : F' (τ + Real.pi) = F' (τ - Real.pi) := by
        rw [show τ + Real.pi = (τ - Real.pi) + 2 * Real.pi by ring]
        exact hF'_per (τ - Real.pi)
      have h := hCx Real.pi
      rwa [hper, sub_self] at h
    exact ⟨hCt, hCtt, hCx x, hCxx, sub_self _, hN0, hNpi⟩
  have hF_refl : ∀ τ x : ℝ,
      |F' (τ + x) - 1 / 2| ≤ ε ∧ |F' (τ - x) - 1 / 2| ≤ ε ∧
      1 - 2 * ε ≤ F' (τ + x) + F' (τ - x) ∧
      (1 : ℝ) / 2 < F' (τ + x) + F' (τ - x) := by
    intro τ x
    have hp := hF_global (τ + x)
    have hm := hF_global (τ - x)
    have h1 := (abs_le.mp hp).1
    have h2 := (abs_le.mp hm).1
    exact ⟨hp, hm, by linarith, by linarith⟩
  have hG_refl : ∀ τ x : ℝ,
      jtRodWave G τ 0 = 0 ∧
      HasDerivAt (fun t => jtRodWave G t x) (G' (τ + x) - G' (τ - x)) τ ∧
      HasDerivAt (fun y => jtRodWave G τ y) (G' (τ + x) + G' (τ - x)) x ∧
      |G' (τ + x) - 1 / 2| ≤ ε ∧ |(-G' (τ - x)) - (-1 / 2)| ≤ ε := by
    intro τ x
    have hR0 : jtRodWave G τ 0 = 0 := by simp [jtRodWave]
    have hRt : HasDerivAt (fun t => jtRodWave G t x) (G' (τ + x) - G' (τ - x)) τ := by
      have h1 := (hG (τ + x)).comp τ ((hasDerivAt_id τ).add_const x)
      have h2 := (hG (τ - x)).comp τ ((hasDerivAt_id τ).sub_const x)
      simpa [jtRodWave] using h1.sub h2
    have hRx : HasDerivAt (fun y => jtRodWave G τ y) (G' (τ + x) + G' (τ - x)) x := by
      have h1 := (hG (τ + x)).comp x ((hasDerivAt_id x).const_add τ)
      have h2 := (hG (τ - x)).comp x ((hasDerivAt_const x τ).sub (hasDerivAt_id x))
      convert h1.sub h2 using 1; ring
    have hp := hG_global (τ + x)
    have hm : |(-G' (τ - x)) - (-1 / 2)| ≤ ε := by
      rw [show (-G' (τ - x)) - (-1 / 2) = -(G' (τ - x) - 1 / 2) by ring, abs_neg]
      exact hG_global (τ - x)
    exact ⟨hR0, hRt, hRx, hp, hm⟩
  refine ⟨hwave, hF_refl, hG_refl, ?_⟩
  intro x x' hx_d hx_causal hinit
  have hcurve_d : ∀ τ ≥ τ_off,
      HasDerivAt (fun t => jtClockWave F t (x t))
        (F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ)) τ ∧
      1 - 2 * ε ≤ F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ) := by
    intro τ hτ
    have h1 := (hF (τ + x τ)).comp τ ((hasDerivAt_id τ).add (hx_d τ hτ))
    have h2 := (hF (τ - x τ)).comp τ ((hasDerivAt_id τ).sub (hx_d τ hτ))
    have hd : HasDerivAt (fun t => jtClockWave F t (x t))
        (F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ)) τ := by
      simpa [jtClockWave] using h1.add h2
    have hxb := abs_le.mp (hx_causal τ hτ)
    have hFp := (abs_le.mp (hF_global (τ + x τ))).1
    have hFm := (abs_le.mp (hF_global (τ - x τ))).1
    have hge : 1 - 2 * ε ≤ F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ) := by
      nlinarith
    exact ⟨hd, hge⟩
  have hmono : ∀ τ ≥ τ_off,
      jtClockWave F τ_off (x τ_off) + (1 - 2 * ε) * (τ - τ_off) ≤ jtClockWave F τ (x τ) := by
    intro τ hτ
    by_cases heq : τ = τ_off
    · subst heq; simp
    · have hlt : τ_off < τ := lt_of_le_of_ne hτ (Ne.symm heq)
      have hcont : ContinuousOn (fun t => jtClockWave F t (x t)) (Set.Icc τ_off τ) := fun t ht =>
        (hcurve_d t ht.1).1.continuousAt.continuousWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => jtClockWave F t (x t))
        (fun t => F' (t + x t) * (1 + x' t) + F' (t - x t) * (1 - x' t)) hlt hcont
        (fun t ht => (hcurve_d t (le_of_lt ht.1)).1)
      rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt hlt))] at hmv
      have hge := (hcurve_d c (le_of_lt hc.1)).2
      nlinarith
  have hall : ∀ τ ≥ τ_off,
      HasDerivAt (fun t => jtClockWave F t (x t))
        (F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ)) τ ∧
      1 - 2 * ε ≤ F' (τ + x τ) * (1 + x' τ) + F' (τ - x τ) * (1 - x' τ) ∧
      jtClockWave F τ_off (x τ_off) + (1 - 2 * ε) * (τ - τ_off) ≤ jtClockWave F τ (x τ) ∧
      s_off < jtClockWave F τ (x τ) := by
    intro τ hτ
    have h1 := hcurve_d τ hτ
    have h2 := hmono τ hτ
    have hgt : s_off < jtClockWave F τ (x τ) := by nlinarith
    exact ⟨h1.1, h1.2, h2, hgt⟩
  exact ⟨hall, fun K hK τ hτ => hK _ (hall τ hτ).2.2.2⟩

/-! ### Part B3: Exact `34/25` / `69/50` Strip-Time Chronology & `K28` Monogamy -/

/-- Global JT outgoing-ray chart `m(q) = 2 arctan((q - (p_H + 6M)) / (6M)) + π/2`. -/
def jtMapM (p_H M q : ℝ) : ℝ :=
  2 * Real.arctan ((q - (p_H + 6 * M)) / (6 * M)) + Real.pi / 2

/-- Strip spatial coordinate `σ(τ_cut, q) = τ_cut - m(q)` of outgoing ray `q` at Cauchy cut `τ_cut`. -/
def jtSigmaCut (τ_cut p_H M q : ℝ) : ℝ :=
  τ_cut - jtMapM p_H M q

/-- Global null coordinate `p(τ_cut, q) = τ_cut + σ(τ_cut, q)` (reflection at `p = π/2`). -/
def jtPNull (τ_cut p_H M q : ℝ) : ℝ :=
  τ_cut + jtSigmaCut τ_cut p_H M q

/-- First native `F` release time at collector `σ_c = 1/20` (`V_F = p_H + 248M`). -/
def jtTauF : ℝ :=
  Real.pi / 2 - 1 / 20 - 2 * Real.arctan (3 / 121)

private theorem arctan_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let f : ℝ → ℝ := fun t => t - Real.arctan t
  have hf : ∀ t : ℝ, HasDerivAt f (1 - 1 / (1 + t ^ 2)) t := fun t =>
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hf t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf t).deriv, one_div]
      have h1 : (1 + t ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
      linarith
  have hge := hmono (Set.self_mem_Ici) hx hx
  simp only [f, Real.arctan_zero, sub_zero] at hge
  linarith

private theorem arctan_ge_sub_cube_div_three {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3)
  have hf : ∀ t : ℝ, HasDerivAt f (1 / (1 + t ^ 2) - (1 - t ^ 2)) t := fun t => by
    have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := by
      have h := (hasDerivAt_id t).pow 3
      convert h.div_const 3 using 1; simp
    exact (Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).sub hp)
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hf t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hf t).deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have heq : 1 / (1 + t ^ 2) - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) := by
        field_simp [ne_of_gt hpos]; ring
      rw [heq]; positivity
  have hge := hmono (Set.self_mem_Ici) hx hx
  simp only [f, Real.arctan_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at hge
  linarith

private theorem pi_rational_sandwich : (157 : ℝ) / 50 < Real.pi ∧ Real.pi < 22 / 7 := by
  constructor
  · have h := Real.pi_gt_d2; linarith
  · have h := Real.pi_lt_d4; linarith

/-- Theorem 5 (Part B3 — Exact `34/25` / `69/50` global JT strip-time chronology & conditional
`K28` C*-monogamy wiring):
For EVERY `M > 0`, `p_H : ℝ`, and EVERY ray `q ∈ [p_H + 5M, p_H + (51/10) M]` in the `D` packet:
1. The declared receiver-delivery strip time `34 / 25` from `paper/manuscript/appendices/app_j.tex:192`
   (taken as the declared specification parameter rather than derived from a receiver PDE in Lean)
   precedes the Cauchy cut `τ_JT = 69 / 50` by strict margin `1 / 50` (`34 / 25 < 69 / 50`);
2. At `τ_JT = 69 / 50`, the entire `D` packet lies strictly beyond the memory aperture
   `σ_d = 3 / 50` and strictly inside the global strip:
   `3 / 50 < 2977 / 28000 < jtSigmaCut (69 / 50) p_H M q < 43 / 300 < π / 2`;
3. The entire `D` packet lies strictly before the right-end reflection (`p = π / 2`), with
   Poincaré-patch clearance `> 7 / 150`:
   `jtPNull (69 / 50) p_H M q < 457 / 300` and `7 / 150 < Real.pi / 2 - jtPNull (69 / 50) p_H M q`;
4. The cut `τ_JT = 69 / 50` precedes the first native `F` release `jtTauF` by `> 547 / 6050`;
5. **Conditional C*-monogamy return (`K28`):** separately from the geometric strip chronology
   (1)–(4), given supplied commuting C*-algebra maps `(ι_M, ι_R, 𝒟)` and the continuum held-memory
   overlap input `hHeld` (`1 - e_m ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R`), plugs into
   `ThreePhysicalRealizations.realization2_jt_held_memory_monogamy_ceiling` to return
   `63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R` and
   `cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000`. Identifying those abstract maps with the
   continuum CAR/KG packet and postcollector algebras at `τ_JT = 69/50` remains in the written
   continuum analysis of `paper/manuscript/appendices/app_j.tex`. -/
theorem realization2_jt_strip_chronology_and_monogamy
    (M p_H : ℝ) (hM : 0 < M)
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
    ((34 : ℝ) / 25 < 69 / 50 ∧ (69 : ℝ) / 50 - 34 / 25 = 1 / 50) ∧
    (∀ q ∈ Set.Icc (p_H + 5 * M) (p_H + (51 / 10 : ℝ) * M),
      (3 : ℝ) / 50 < 2977 / 28000 ∧
      (2977 : ℝ) / 28000 < jtSigmaCut (69 / 50) p_H M q ∧
      jtSigmaCut (69 / 50) p_H M q < 43 / 300 ∧
      (43 : ℝ) / 300 < Real.pi / 2 ∧
      jtPNull (69 / 50) p_H M q < 457 / 300 ∧
      (7 : ℝ) / 150 < Real.pi / 2 - jtPNull (69 / 50) p_H M q) ∧
    ((69 : ℝ) / 50 + 547 / 6050 < jtTauF) ∧
    (63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R ∧
      cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_rational_sandwich
  have hpacket : ∀ q ∈ Set.Icc (p_H + 5 * M) (p_H + (51 / 10 : ℝ) * M),
      (3 : ℝ) / 50 < 2977 / 28000 ∧
      (2977 : ℝ) / 28000 < jtSigmaCut (69 / 50) p_H M q ∧
      jtSigmaCut (69 / 50) p_H M q < 43 / 300 ∧
      (43 : ℝ) / 300 < Real.pi / 2 ∧
      jtPNull (69 / 50) p_H M q < 457 / 300 ∧
      (7 : ℝ) / 150 < Real.pi / 2 - jtPNull (69 / 50) p_H M q := by
    intro q hq
    set y : ℝ := (p_H + 6 * M - q) / (6 * M)
    have hy_lo : (3 : ℝ) / 20 ≤ y := by
      dsimp only [y]
      rw [le_div_iff₀ (by positivity : 0 < 6 * M)]
      linarith [hq.2]
    have hy_hi : y ≤ 1 / 6 := by
      dsimp only [y]
      rw [div_le_iff₀ (by positivity : 0 < 6 * M)]
      linarith [hq.1]
    have hneg : (q - (p_H + 6 * M)) / (6 * M) = -y := by dsimp only [y]; ring
    have hsig_eq : jtSigmaCut (69 / 50) p_H M q = 69 / 50 - Real.pi / 2 + 2 * Real.arctan y := by
      unfold jtSigmaCut jtMapM
      rw [hneg, Real.arctan_neg]
      ring
    have hatan_lo : (1191 : ℝ) / 8000 ≤ Real.arctan y := by
      have h1 : (1191 : ℝ) / 8000 ≤ Real.arctan (3 / 20) := by
        have := arctan_ge_sub_cube_div_three (by norm_num : (0 : ℝ) ≤ 3 / 20)
        linarith
      exact h1.trans (Real.arctan_mono hy_lo)
    have hatan_hi : Real.arctan y ≤ 1 / 6 := by
      exact (Real.arctan_mono hy_hi).trans (arctan_le_self_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6))
    have hsig_lo : (2977 : ℝ) / 28000 < jtSigmaCut (69 / 50) p_H M q := by
      rw [hsig_eq]; linarith
    have hsig_hi : jtSigmaCut (69 / 50) p_H M q < 43 / 300 := by
      rw [hsig_eq]; linarith
    have hp_hi : jtPNull (69 / 50) p_H M q < 457 / 300 := by
      unfold jtPNull; linarith
    have hp_gap : (7 : ℝ) / 150 < Real.pi / 2 - jtPNull (69 / 50) p_H M q := by linarith
    exact ⟨by norm_num, hsig_lo, hsig_hi, by linarith, hp_hi, hp_gap⟩
  have htauF : (69 : ℝ) / 50 + 547 / 6050 < jtTauF := by
    unfold jtTauF
    have h := arctan_le_self_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 121)
    linarith
  have hmono := realization2_jt_held_memory_monogamy_ceiling ω hω ι_M ι_R hMR 𝒟 h𝒟1 h𝒟star
    h𝒟M h𝒟R h𝒟_cp4 e_prep e_trans e_track e_fail he_budget hHeld
  exact ⟨⟨by norm_num, by norm_num⟩, hpacket, htauF, ⟨hmono.2.2.1, hmono.2.2.2.2⟩⟩

/-! ============================================================================
### Part C1: 5-Field Single-Action ESU Kinetic Matrix & Strict Positive-Definiteness
============================================================================ -/

/-- Explicit `5 × 5` symmetric kinetic matrix of the single-action ESU model on `ℝ × S³`
(`4` coframe fields `X = e^t n̂` on indices `0..3`, `1` scalar field `φ` on index `4`):
`vᵀ K₅ v = F⁻¹ (v₄ - ∑_{a<4} c_a v_a)² + v_Xᵀ K_E v_X`. -/
def esuKineticMatrix5 (F : ℝ) (c : Fin 4 → ℝ) (K_E : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then
        F⁻¹ * c ⟨i.val, hi⟩ * c ⟨j.val, hj⟩ + K_E ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        -(F⁻¹ * c ⟨i.val, hi⟩)
    else
      if hj : j.val < 4 then
        -(F⁻¹ * c ⟨j.val, hj⟩)
      else
        F⁻¹

/-- Extract the 4-component coframe vector `v_X : Fin 4 → ℝ` from a 5-field variation `v : Fin 5 → ℝ`. -/
def esuCoframePart (v : Fin 5 → ℝ) : Fin 4 → ℝ := fun a => v a.castSucc

/-- Explicit pointwise-positive eigenvalue floor for `esuKineticMatrix5` at fixed `(t, F, c, m)`
with coframe coercivity `m * e^{-2t} > 0`. This floor is uniform over `n̂ ∈ S³` at each fixed
`(t, F, c)`, and NOT uniform as `t → +∞` (since `m * e^{-2t} → 0` in coordinate velocities `Ẋ`,
reflecting the `X = e^t n̂` Jacobian scaling). -/
def esuKineticFloor (F m t : ℝ) (c : Fin 4 → ℝ) : ℝ :=
  let μ := m * Real.exp (-2 * t)
  let c2 := ∑ a : Fin 4, (c a) ^ 2
  let α := F * μ / (2 * (1 + c2))
  min (F⁻¹ * α / (1 + α)) (μ / 2)

/-- Explicit single-action ESU `4 × 4` coframe kinetic block at `(κ, M, t)` with pulse kinetic
loss one-forms `W, L : Fin 4 → ℝ`, conformal factor `F > 0`, and other-matter stress `T_other_t`:
`K_E = ((1 / (κ M²) - T_other_t) e^{-2t}) I_4 - F⁻¹ (W ⊗ W) - (6 / κ) (L ⊗ L)`. -/
def esuActionKE (κ M t : ℝ) (W L : Fin 4 → ℝ) (F T_other_t : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 / (κ * M ^ 2) - T_other_t) * Real.exp (-2 * t)) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
    F⁻¹ • Matrix.vecMulVec W W - (6 / κ) • Matrix.vecMulVec L L

private theorem esuActionKE_symm_and_coerc
    {κ M t F T_other_t : ℝ} (hκ : 0 < κ) (hM : 0 < M) (hF : 0 < F)
    (W L : Fin 4 → ℝ)
    (hloss : F⁻¹ * (∑ a : Fin 4, (W a) ^ 2) + (6 / κ) * (∑ a : Fin 4, (L a) ^ 2) ≤
      (1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t)) :
    (esuActionKE κ M t W L F T_other_t)ᵀ = esuActionKE κ M t W L F T_other_t ∧
    (∀ u : Fin 4 → ℝ,
      (3 / (4 * κ * M ^ 2) - T_other_t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) ≤
        dotProduct u ((esuActionKE κ M t W L F T_other_t) *ᵥ u)) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply, esuActionKE, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
      ring
  · intro u
    have hquad : dotProduct u ((esuActionKE κ M t W L F T_other_t) *ᵥ u) =
        ((1 / (κ * M ^ 2) - T_other_t) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2) -
          F⁻¹ * (∑ a : Fin 4, W a * u a) ^ 2 - (6 / κ) * (∑ a : Fin 4, L a * u a) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, esuActionKE, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_four, Fin.reduceEq,
        ite_true, ite_false]
      ring
    rw [hquad]
    have hcsW : (∑ a : Fin 4, W a * u a) ^ 2 ≤
        (∑ a : Fin 4, (W a) ^ 2) * (∑ a : Fin 4, (u a) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ W u
    have hcsL : (∑ a : Fin 4, L a * u a) ^ 2 ≤
        (∑ a : Fin 4, (L a) ^ 2) * (∑ a : Fin 4, (u a) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ L u
    have hu2 : 0 ≤ ∑ a : Fin 4, (u a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hW_bd : F⁻¹ * (∑ a : Fin 4, W a * u a) ^ 2 ≤
        F⁻¹ * ((∑ a : Fin 4, (W a) ^ 2) * (∑ a : Fin 4, (u a) ^ 2)) :=
      mul_le_mul_of_nonneg_left hcsW (le_of_lt (inv_pos.mpr hF))
    have hL_bd : (6 / κ) * (∑ a : Fin 4, L a * u a) ^ 2 ≤
        (6 / κ) * ((∑ a : Fin 4, (L a) ^ 2) * (∑ a : Fin 4, (u a) ^ 2)) :=
      mul_le_mul_of_nonneg_left hcsL (by positivity)
    have hcomb : F⁻¹ * (∑ a : Fin 4, W a * u a) ^ 2 + (6 / κ) * (∑ a : Fin 4, L a * u a) ^ 2 ≤
        ((1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2) := by
      have h1 : (F⁻¹ * (∑ a : Fin 4, (W a) ^ 2) + (6 / κ) * (∑ a : Fin 4, (L a) ^ 2)) *
          (∑ a : Fin 4, (u a) ^ 2) ≤
          ((1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2) :=
        mul_le_mul_of_nonneg_right hloss hu2
      linarith
    have hfrac : (1 / (κ * M ^ 2) - T_other_t) - 1 / (4 * κ * M ^ 2) =
        3 / (4 * κ * M ^ 2) - T_other_t := by
      have hκne : κ ≠ 0 := ne_of_gt hκ
      have hMne : M ≠ 0 := ne_of_gt hM
      field_simp [hκne, hMne]; ring
    have hrew : ((1 / (κ * M ^ 2) - T_other_t) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2) -
        ((1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2) =
        (3 / (4 * κ * M ^ 2) - T_other_t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) := by
      calc ((1 / (κ * M ^ 2) - T_other_t) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2) -
            ((1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t)) * (∑ a : Fin 4, (u a) ^ 2)
          = ((1 / (κ * M ^ 2) - T_other_t) - 1 / (4 * κ * M ^ 2)) *
              Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) := by ring
        _ = (3 / (4 * κ * M ^ 2) - T_other_t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) := by
            rw [hfrac]
    linarith

/-- Theorem 6 (Part C1 — Explicit `5 × 5` ESU single-action kinetic matrix, concrete action
coframe block coercivity, pointwise-positive strict positive-definiteness on `ℝ × S³`, exact
coframe metric pullback, & Ward-to-Euler wiring):
For EVERY `(t, n̂) ∈ ℝ × S³` (`∑_{i : Fin 4} (n i)² = 1`), EVERY conformal factor `F > 0`,
EVERY coupling one-form `c : Fin 4 → ℝ`, and EVERY symmetric `4 × 4` coframe kinetic block `K_E`
obeying the rescaled ESU coercivity premise
`v_X ⬝ᵥ (K_E *ᵥ v_X) ≥ m * e^{-2t} * ∑ a, (v_X a)²` (`m > 0`, e.g. `m = 3 / (4κ)`):
1. `esuKineticMatrix5 F c K_E` is symmetric (`K₅ᵀ = K₅`);
2. Its exact quadratic form equals
   `v ⬝ᵥ (K₅ *ᵥ v) = F⁻¹ * (v 4 - ∑ a : Fin 4, c a * v a.castSucc)² + (esuCoframePart v) ⬝ᵥ (K_E *ᵥ esuCoframePart v)`;
3. **Strict positive-definiteness & explicit pointwise-positive coercivity floor on `ℝ × S³`:**
   `0 < esuKineticFloor F m t c` (pointwise in `(t, F, c)` and uniform over `n̂ ∈ S³` at fixed
   `(t, F, c)`, NOT uniform as `t → +∞`),
   `esuKineticFloor F m t c * (∑ i : Fin 5, (v i)²) ≤ v ⬝ᵥ (K₅ *ᵥ v)` for all `v : Fin 5 → ℝ`,
   and `0 < v ⬝ᵥ (K₅ *ᵥ v)` for every nonzero `v : Fin 5 → ℝ`;
4. **Concrete single-action ESU coframe block `esuActionKE`:** for any `κ, M > 0`, `T_other_t`,
   and pulse-loss one-forms `(W, L)` satisfying
   `F⁻¹ ∑ (W a)² + (6/κ) ∑ (L a)² ≤ (1/(4κM²)) e^{-2t}`, `esuActionKE κ M t W L F T_other_t` is
   symmetric and satisfies the exact Cauchy–Schwarz residual-reserve lower bound
   `(3/(4κM²) - T_other_t) e^{-2t} ∑ (u a)² ≤ u ⬝ᵥ (esuActionKE ... *ᵥ u)`;
5. **Exact ESU coframe pullback & Ward-to-Euler wiring:**
   for every tangent vector `(dt, dn) ∈ ℝ × T_{n̂} S³`,
   `Real.exp (-2 * t) * ∑ i : Fin 4, (esuDX t n dt dn i)² = dt² + ∑ i : Fin 4, (dn i)²`,
   and Einstein (`divG = 0`) + total Ward identity + scalar Euler (`E_φ = 0`) forces all four
   sourced `X`-Euler equations `E_X = 0` via
   `ThreePhysicalRealizations.realization3_esu_diffeomorphism_and_ward_euler`. -/
theorem realization3_esu_five_field_kinetic_positivity_and_ward
    (t : ℝ) (n : Fin 4 → ℝ) (hn : ∑ i : Fin 4, (n i) ^ 2 = 1)
    (F m : ℝ) (hF : 0 < F) (hm : 0 < m)
    (c : Fin 4 → ℝ) (K_E : Matrix (Fin 4) (Fin 4) ℝ)
    (hKE_symm : K_Eᵀ = K_E)
    (hKE_coerc : ∀ u : Fin 4 → ℝ,
      m * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) ≤ dotProduct u (K_E *ᵥ u)) :
    (esuKineticMatrix5 F c K_E)ᵀ = esuKineticMatrix5 F c K_E ∧
    (∀ v : Fin 5 → ℝ,
      dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v) =
        F⁻¹ * (v 4 - ∑ a : Fin 4, c a * v a.castSucc) ^ 2 +
          dotProduct (esuCoframePart v) (K_E *ᵥ esuCoframePart v)) ∧
    (0 < esuKineticFloor F m t c ∧
      (∀ v : Fin 5 → ℝ,
        esuKineticFloor F m t c * (∑ i : Fin 5, (v i) ^ 2) ≤
          dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v)) ∧
      (∀ v : Fin 5 → ℝ, v ≠ 0 → 0 < dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v))) ∧
    (∀ (κ M T_other_t : ℝ), 0 < κ → 0 < M → ∀ (W L : Fin 4 → ℝ),
      F⁻¹ * (∑ a : Fin 4, (W a) ^ 2) + (6 / κ) * (∑ a : Fin 4, (L a) ^ 2) ≤
        (1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t) →
      (esuActionKE κ M t W L F T_other_t)ᵀ = esuActionKE κ M t W L F T_other_t ∧
      (∀ u : Fin 4 → ℝ,
        (3 / (4 * κ * M ^ 2) - T_other_t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) ≤
          dotProduct u ((esuActionKE κ M t W L F T_other_t) *ᵥ u))) ∧
    (∀ (dt : ℝ) (dn : Fin 4 → ℝ), (∑ i : Fin 4, n i * dn i = 0) →
      Real.exp (-2 * t) * (∑ i : Fin 4, (esuDX t n dt dn i) ^ 2) =
        dt ^ 2 + ∑ i : Fin 4, (dn i) ^ 2) ∧
    (∀ (E_X : Fin 4 → ℝ) (E_φ : ℝ) (dφ divG : ℝ → (Fin 4 → ℝ) → ℝ),
      (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) →
        (∑ a : Fin 4, E_X a * esuDX t n dt dn a) + E_φ * dφ dt dn = divG dt dn) →
      (∀ dt dn, (∑ i : Fin 4, n i * dn i = 0) → divG dt dn = 0) →
      E_φ = 0 → E_X = 0) := by
  have hsymm : (esuKineticMatrix5 F c K_E)ᵀ = esuKineticMatrix5 F c K_E := by
    ext i j
    simp only [Matrix.transpose_apply, esuKineticMatrix5, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · have hKE_ij : K_E ⟨j.val, h1⟩ ⟨i.val, h2⟩ = K_E ⟨i.val, h2⟩ ⟨j.val, h1⟩ := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hKE_symm ⟨i.val, h2⟩) ⟨j.val, h1⟩
      rw [hKE_ij]; ring
    · rfl
    · rfl
    · rfl
  have hquad : ∀ v : Fin 5 → ℝ,
      dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v) =
        F⁻¹ * (v 4 - ∑ a : Fin 4, c a * v a.castSucc) ^ 2 +
          dotProduct (esuCoframePart v) (K_E *ᵥ esuCoframePart v) := by
    intro v
    have hc2 : (Fin.castSucc (2 : Fin 4)) = (2 : Fin 5) := by decide
    have hc3 : (Fin.castSucc (3 : Fin 4)) = (3 : Fin 5) := by decide
    have h2 : (⟨2, by omega⟩ : Fin 4) = (2 : Fin 4) := rfl
    have h3 : (⟨3, by omega⟩ : Fin 4) = (3 : Fin 4) := rfl
    simp only [dotProduct, Matrix.mulVec, esuKineticMatrix5, esuCoframePart, Matrix.of_apply,
      Fin.sum_univ_five, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, hc2, hc3]
    norm_num
    change _ = _
    simp only [h2, h3]
    ring
  have hfloor_pos : 0 < esuKineticFloor F m t c := by
    unfold esuKineticFloor
    have hμ : 0 < m * Real.exp (-2 * t) := by positivity
    have hc2 : 0 ≤ ∑ a : Fin 4, (c a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hα : 0 < F * (m * Real.exp (-2 * t)) / (2 * (1 + ∑ a : Fin 4, (c a) ^ 2)) := by positivity
    exact lt_min (by positivity) (by positivity)
  have hcoerc : ∀ v : Fin 5 → ℝ,
      esuKineticFloor F m t c * (∑ i : Fin 5, (v i) ^ 2) ≤
        dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v) := by
    intro v
    rw [hquad v]
    set μ := m * Real.exp (-2 * t)
    set c2 := ∑ a : Fin 4, (c a) ^ 2
    set α := F * μ / (2 * (1 + c2))
    set s := ∑ a : Fin 4, c a * v a.castSucc
    set u2 := ∑ a : Fin 4, (v a.castSucc) ^ 2
    have hμ : 0 < μ := by positivity
    have hc2 : 0 ≤ c2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hα : 0 < α := by positivity
    have hu2 : 0 ≤ u2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs : s ^ 2 ≤ c2 * u2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun a => v a.castSucc)
    have hsplit : (α / (1 + α)) * (v 4) ^ 2 - α * s ^ 2 ≤ (v 4 - s) ^ 2 := by
      have h1α : 0 < 1 + α := by linarith
      have hid : (1 + α) * ((v 4 - s) ^ 2 - ((α / (1 + α)) * (v 4) ^ 2 - α * s ^ 2)) =
          (v 4 - (1 + α) * s) ^ 2 := by
        field_simp [ne_of_gt h1α]; ring
      have hnn : 0 ≤ (1 + α) * ((v 4 - s) ^ 2 - ((α / (1 + α)) * (v 4) ^ 2 - α * s ^ 2)) := by
        rw [hid]; exact sq_nonneg _
      nlinarith
    have hF_inv_pos : 0 < F⁻¹ := inv_pos.mpr hF
    have hterm1 : F⁻¹ * (α / (1 + α)) * (v 4) ^ 2 - F⁻¹ * α * s ^ 2 ≤ F⁻¹ * (v 4 - s) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsplit (le_of_lt hF_inv_pos)
      linarith
    have hFα : F⁻¹ * α * c2 ≤ μ / 2 := by
      have hF_ne : F ≠ 0 := ne_of_gt hF
      have h1c_pos : 0 < 1 + c2 := by linarith
      have hFα_eq : F⁻¹ * α = μ / (2 * (1 + c2)) := by
        dsimp only [α]; field_simp [hF_ne, ne_of_gt h1c_pos]
      rw [hFα_eq, mul_comm, ← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hKE_ge : μ * u2 ≤ dotProduct (esuCoframePart v) (K_E *ᵥ esuCoframePart v) := by
      simpa [esuCoframePart, u2, μ] using hKE_coerc (esuCoframePart v)
    have hsum5 : ∑ i : Fin 5, (v i) ^ 2 = u2 + (v 4) ^ 2 := by
      have hc2 : (Fin.castSucc (2 : Fin 4)) = (2 : Fin 5) := by decide
      have hc3 : (Fin.castSucc (3 : Fin 4)) = (3 : Fin 5) := by decide
      simp only [u2, Fin.sum_univ_five, Fin.sum_univ_four, Fin.castSucc_zero, Fin.castSucc_one,
        hc2, hc3, Fin.isValue]
    have hcomb : F⁻¹ * (α / (1 + α)) * (v 4) ^ 2 + (μ / 2) * u2 ≤
        F⁻¹ * (v 4 - s) ^ 2 + dotProduct (esuCoframePart v) (K_E *ᵥ esuCoframePart v) := by
      have h1 : F⁻¹ * α * s ^ 2 ≤ (μ / 2) * u2 := by
        have h2 : F⁻¹ * α * s ^ 2 ≤ F⁻¹ * α * (c2 * u2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        have h3 : F⁻¹ * α * (c2 * u2) = (F⁻¹ * α * c2) * u2 := by ring
        have h4 : (F⁻¹ * α * c2) * u2 ≤ (μ / 2) * u2 := mul_le_mul_of_nonneg_right hFα hu2
        linarith
      linarith
    have hfl1 : esuKineticFloor F m t c ≤ F⁻¹ * α / (1 + α) := min_le_left _ _
    have hfl2 : esuKineticFloor F m t c ≤ μ / 2 := min_le_right _ _
    rw [hsum5]
    have h1 : esuKineticFloor F m t c * u2 ≤ (μ / 2) * u2 :=
      mul_le_mul_of_nonneg_right hfl2 hu2
    have h2 : esuKineticFloor F m t c * (v 4) ^ 2 ≤ (F⁻¹ * α / (1 + α)) * (v 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hfl1 (sq_nonneg _)
    have heq_f : F⁻¹ * α / (1 + α) = F⁻¹ * (α / (1 + α)) := by ring
    rw [heq_f] at h2
    linarith
  have hposdef : ∀ v : Fin 5 → ℝ, v ≠ 0 →
      0 < dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v) := by
    intro v hv
    have hex : ∃ i : Fin 5, v i ≠ 0 := by
      by_contra h; push_neg at h; exact hv (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have hsq_pos : 0 < ∑ i : Fin 5, (v i) ^ 2 := by
      have h1 : 0 < (v i0) ^ 2 := sq_pos_of_ne_zero hi0
      have h2 : (v i0) ^ 2 ≤ ∑ i : Fin 5, (v i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i0)
      linarith
    exact lt_of_lt_of_le (mul_pos hfloor_pos hsq_pos) (hcoerc v)
  have h3a := realization3_esu_diffeomorphism_and_ward_euler
  have hpull : ∀ (dt : ℝ) (dn : Fin 4 → ℝ), (∑ i : Fin 4, n i * dn i = 0) →
      Real.exp (-2 * t) * (∑ i : Fin 4, (esuDX t n dt dn i) ^ 2) =
        dt ^ 2 + ∑ i : Fin 4, (dn i) ^ 2 := by
    intro dt dn hdn
    rw [((h3a.2.2.2.2.1 t n hn).1 dt dn hdn).2, ← mul_assoc, ← Real.exp_add]
    have h0 : -2 * t + 2 * t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  exact ⟨hsymm, hquad, ⟨hfloor_pos, hcoerc, hposdef⟩,
    fun κ M T_other_t hκ hM W L hloss => esuActionKE_symm_and_coerc hκ hM hF W L hloss,
    hpull, h3a.2.2.2.2.2 t n hn⟩

/-! ============================================================================
### Part C2: Controlled Transient Trapping Pulse on `ℝ × S³` & Nondegenerate FOTH
============================================================================ -/

/-- Explicit `C²` compactly supported spatial annulus profile `B(y) = (1 - y²)³` on `(-1, 1)`
and `0` outside, with `0 ≤ B ≤ 1`, `B(0) = 1`, `B'(0) = 0`, `|B'| ≤ 6`, `|B''| ≤ 6`. -/
def pulseB (y : ℝ) : ℝ :=
  if |y| < 1 then (1 - y ^ 2) ^ 3 else 0

def pulseB' (y : ℝ) : ℝ :=
  if |y| < 1 then -6 * y * (1 - y ^ 2) ^ 2 else 0

def pulseB'' (y : ℝ) : ℝ :=
  if |y| < 1 then -6 * (1 - y ^ 2) * (1 - 5 * y ^ 2) else 0

/-- Localization half-width `δ = 1 / 150000` for the curvature jet `(J/2) u² B(u / δ)` in
`pulseHCore`, ensuring `(fothJ / 2) δ² = 4 / 9 < 1 / 2` so `|pulseH fothJ s| ≤ 5` globally and
`1 - b(t, χ)² ≥ 3 / 4 > 0` everywhere on `ℝ × S³` for all `K ≥ 100`. -/
def fothDelta : ℝ := 1 / 150000

/-- Localized-jet `C²` core for the odd compactly supported temporal pulse `H(s)` on `(0, 2)`,
centered at `s_* = 1` with `H(1) = 1`, `H'(1) = -1`, `H''(1) = -J`, and global bound
`|pulseHCore fothJ u| ≤ 5`. -/
def pulseHCore (J u : ℝ) : ℝ :=
  pulseB u * (1 - u + 3 * u ^ 2) - (J / 2) * u ^ 2 * pulseB (u / fothDelta)

/-- Explicit odd `C²` compactly supported temporal pulse `H_J(s)`, supported on `(-2, 2)`,
vanishing identically for `|s| ≥ 2`. -/
def pulseH (J s : ℝ) : ℝ :=
  if 0 < s ∧ s < 2 then pulseHCore J (s - 1)
  else if -2 < s ∧ s < 0 then -pulseHCore J (-s - 1)
  else 0

/-- Concrete outer-sign curvature jet `J_foth = 2 × 10¹⁰` ensuring `l_- θ_+ < 0` at every
outer horizon root in `(χ_0, χ_out)` uniformly for all `K ≥ 100`. -/
def fothJ : ℝ := 20000000000

/-- Northern-annulus center `χ_0(K) = π/2 - 1/(4K)` and outer edge `χ_out(K) = π/2 - 3/(16K)`. -/
def pulseChi0 (K : ℝ) : ℝ := Real.pi / 2 - 1 / (4 * K)
def pulseChiOut (K : ℝ) : ℝ := Real.pi / 2 - 3 / (16 * K)

/-- Scaled scalar field `b(t, χ) = (1/K) H_J(K t) B(16 K (χ - χ_0(K)))` on `ℝ × S³`. -/
def pulseField (J K t χ : ℝ) : ℝ :=
  (1 / K) * pulseH J (K * t) * pulseB (16 * K * (χ - pulseChi0 K))

/-- Conformal non-ghost factor `F(t, χ) = 1 - b(t, χ)²` associated with `pulseField J K`. -/
def pulseF (J K t χ : ℝ) : ℝ :=
  1 - (pulseField J K t χ) ^ 2

/-- Conformal log factor `L(t, χ) = -(1/2) log(1 - b(t, χ)²)` (`Ω = (1 - b²)⁻¹/²`). -/
def pulseL (J K t χ : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (1 - (pulseField J K t χ) ^ 2)

/-- First derivative of `pulseHCore J` in `u`. -/
def pulseHCore' (J u : ℝ) : ℝ :=
  pulseB' u * (1 - u + 3 * u ^ 2) + pulseB u * (-1 + 6 * u) -
    (J / 2) * (2 * u * pulseB (u / fothDelta) + u ^ 2 * (pulseB' (u / fothDelta) / fothDelta))

/-- First derivative of `pulseH J` in `s`. -/
def pulseH' (J s : ℝ) : ℝ :=
  if 0 < s ∧ s < 2 then pulseHCore' J (s - 1)
  else if -2 < s ∧ s < 0 then pulseHCore' J (-s - 1)
  else 0

/-- Analytic temporal and angular derivatives of `pulseL` (`L_t` and `L_χ`). -/
def pulseLt (J K t χ : ℝ) : ℝ :=
  let b := pulseField J K t χ
  let bt := pulseH' J (K * t) * pulseB (16 * K * (χ - pulseChi0 K))
  b * bt / (1 - b ^ 2)

def pulseLchi (J K t χ : ℝ) : ℝ :=
  let b := pulseField J K t χ
  let bχ := 16 * pulseH J (K * t) * pulseB' (16 * K * (χ - pulseChi0 K))
  b * bχ / (1 - b ^ 2)

/-- Outgoing and ingoing null expansions `θ_± = 2 (L_t ± (L_χ + cot χ))` of the conformal ESU
areal radius `R_J = Ω sin χ` along `l_± = ∂_t ± ∂_χ`. -/
def esuThetaPlus (J K t χ : ℝ) : ℝ :=
  2 * (pulseLt J K t χ + pulseLchi J K t χ + Real.cos χ / Real.sin χ)

def esuThetaMinus (J K t χ : ℝ) : ℝ :=
  2 * (pulseLt J K t χ - pulseLchi J K t χ - Real.cos χ / Real.sin χ)

private theorem pulseB_bounds (y : ℝ) :
    0 ≤ pulseB y ∧ pulseB y ≤ 1 ∧ |pulseB' y| ≤ 6 ∧ |pulseB'' y| ≤ 6 := by
  unfold pulseB pulseB' pulseB''
  split_ifs with h
  · have hy2 : y ^ 2 < 1 := by
      have hab := abs_lt.mp h
      nlinarith
    have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
    have h1y : 0 ≤ 1 - y ^ 2 := by linarith
    have h1y_le : 1 - y ^ 2 ≤ 1 := by linarith
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have hpow : (1 - y ^ 2) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ h1y h1y_le 3
      linarith
    · have hab := abs_lt.mp h
      have hsq_le : (1 - y ^ 2) ^ 2 ≤ 1 := by nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    · rw [abs_le]
      have hmin : -(4 : ℝ) / 5 ≤ (1 - y ^ 2) * (1 - 5 * y ^ 2) := by
        nlinarith [sq_nonneg (5 * y ^ 2 - 3)]
      have hmax : (1 - y ^ 2) * (1 - 5 * y ^ 2) ≤ 1 := by
        nlinarith [sq_nonneg y]
      constructor <;> linarith
  · norm_num

private theorem pulseB_continuous : Continuous pulseB := by
  have h1 : ∀ y : ℝ, pulseB y = (max 0 (1 - y ^ 2)) ^ 3 := by
    intro y
    unfold pulseB
    split_ifs with h
    · have hab := abs_lt.mp h
      have hpos : 0 ≤ 1 - y ^ 2 := by nlinarith
      rw [max_eq_right hpos]
    · push_neg at h
      have hle : 1 - y ^ 2 ≤ 0 := by
        rcases le_abs.mp h with h1 | h1 <;> nlinarith
      rw [max_eq_left hle]; norm_num
  have hfun : pulseB = fun y => (max 0 (1 - y ^ 2)) ^ 3 := funext h1
  rw [hfun]
  exact (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).pow 3

private theorem pulseB'_continuous : Continuous pulseB' := by
  have h1 : ∀ y : ℝ, pulseB' y = -6 * y * (max 0 (1 - y ^ 2)) ^ 2 := by
    intro y
    unfold pulseB'
    split_ifs with h
    · have hab := abs_lt.mp h
      have hpos : 0 ≤ 1 - y ^ 2 := by nlinarith
      rw [max_eq_right hpos]
    · push_neg at h
      have hle : 1 - y ^ 2 ≤ 0 := by
        rcases le_abs.mp h with h1 | h1 <;> nlinarith
      rw [max_eq_left hle]; norm_num
  have hfun : pulseB' = fun y => -6 * y * (max 0 (1 - y ^ 2)) ^ 2 := funext h1
  rw [hfun]
  exact (continuous_const.mul continuous_id).mul
    ((continuous_const.max (continuous_const.sub (continuous_id.pow 2))).pow 2)

private theorem hasDerivAt_pulseB_of_abs_lt {y : ℝ} (hy : |y| < 1) :
    HasDerivAt pulseB (pulseB' y) y ∧ HasDerivAt pulseB' (pulseB'' y) y := by
  have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds y := Ioo_mem_nhds (abs_lt.mp hy).1 (abs_lt.mp hy).2
  have heqB : pulseB =ᶠ[nhds y] fun z => (1 - z ^ 2) ^ 3 := by
    filter_upwards [hopen] with z hz
    simp [pulseB, abs_lt.mpr hz]
  have heqB' : pulseB' =ᶠ[nhds y] fun z => -6 * z * (1 - z ^ 2) ^ 2 := by
    filter_upwards [hopen] with z hz
    simp [pulseB', abs_lt.mpr hz]
  constructor
  · have hd : HasDerivAt (fun z : ℝ => (1 - z ^ 2) ^ 3) (-6 * y * (1 - y ^ 2) ^ 2) y := by
      have h := ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).pow 3
      convert h using 1; simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring
    rw [show pulseB' y = -6 * y * (1 - y ^ 2) ^ 2 by simp [pulseB', hy]]
    exact hd.congr_of_eventuallyEq heqB
  · have hd : HasDerivAt (fun z : ℝ => -6 * z * (1 - z ^ 2) ^ 2)
        (-6 * (1 - y ^ 2) * (1 - 5 * y ^ 2)) y := by
      have h1 : HasDerivAt (fun z : ℝ => -6 * z) (-6) y := by
        simpa using (hasDerivAt_id y).const_mul (-6 : ℝ)
      have h2 : HasDerivAt (fun z : ℝ => (1 - z ^ 2) ^ 2) (-4 * y * (1 - y ^ 2)) y := by
        have h := ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)).pow 2
        convert h using 1; simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring
      convert h1.mul h2 using 1; ring
    rw [show pulseB'' y = -6 * (1 - y ^ 2) * (1 - 5 * y ^ 2) by simp [pulseB'', hy]]
    exact hd.congr_of_eventuallyEq heqB'

private theorem pulseHCore_fothJ_abs_le (u : ℝ) : |pulseHCore fothJ u| ≤ 5 := by
  unfold pulseHCore
  have hbase : 0 ≤ pulseB u * (1 - u + 3 * u ^ 2) ∧ pulseB u * (1 - u + 3 * u ^ 2) ≤ 5 := by
    by_cases hu : |u| < 1
    · have hab := abs_lt.mp hu
      have hB := pulseB_bounds u
      have hpoly_nn : 0 ≤ 1 - u + 3 * u ^ 2 := by nlinarith [sq_nonneg (6 * u - 1)]
      have hpoly_le : 1 - u + 3 * u ^ 2 ≤ 5 := by nlinarith
      exact ⟨mul_nonneg hB.1 hpoly_nn, by nlinarith [hB.1, hB.2.1]⟩
    · have hB0 : pulseB u = 0 := by rw [pulseB, if_neg hu]
      rw [hB0, zero_mul]; norm_num
  have hjet : 0 ≤ (fothJ / 2) * u ^ 2 * pulseB (u / fothDelta) ∧
      (fothJ / 2) * u ^ 2 * pulseB (u / fothDelta) ≤ 1 := by
    have hB := pulseB_bounds (u / fothDelta)
    have hnn : 0 ≤ (fothJ / 2) * u ^ 2 * pulseB (u / fothDelta) :=
      mul_nonneg (mul_nonneg (by unfold fothJ; norm_num) (sq_nonneg u)) hB.1
    refine ⟨hnn, ?_⟩
    by_cases hud : |u / fothDelta| < 1
    · have hδ_pos : 0 < fothDelta := by unfold fothDelta; norm_num
      rw [abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hud
      have hu2 : u ^ 2 < fothDelta ^ 2 := by
        have hab := abs_lt.mp hud
        nlinarith
      have hmul : (fothJ / 2) * u ^ 2 ≤ 1 := by
        unfold fothJ fothDelta at *; nlinarith
      nlinarith [hB.1, hB.2.1]
    · have hB0 : pulseB (u / fothDelta) = 0 := by rw [pulseB, if_neg hud]
      rw [hB0, mul_zero]; norm_num
  rw [abs_le]
  constructor <;> linarith

private theorem pulseH_fothJ_abs_le (s : ℝ) : |pulseH fothJ s| ≤ 5 := by
  unfold pulseH
  split_ifs
  · exact pulseHCore_fothJ_abs_le (s - 1)
  · rw [abs_neg]; exact pulseHCore_fothJ_abs_le (-s - 1)
  · norm_num

private theorem pulseField_fothJ_global_bound {K : ℝ} (hK : 100 ≤ K) (t χ : ℝ) :
    |pulseField fothJ K t χ| ≤ 1 / 20 ∧ (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K t χ) ^ 2 := by
  have hK_pos : 0 < K := by linarith
  have hH := pulseH_fothJ_abs_le (K * t)
  have hB := pulseB_bounds (16 * K * (χ - pulseChi0 K))
  have hb_abs : |pulseField fothJ K t χ| ≤ 1 / 20 := by
    unfold pulseField
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / K), abs_of_nonneg hB.1]
    have hK_inv : 1 / K ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hK
    have h1 : 1 / K * |pulseH fothJ (K * t)| ≤ 1 / 100 * 5 :=
      mul_le_mul hK_inv hH (abs_nonneg _) (by norm_num)
    have h2 : 1 / K * |pulseH fothJ (K * t)| * pulseB (16 * K * (χ - pulseChi0 K)) ≤
        (1 / 100 * 5) * 1 :=
      mul_le_mul h1 hB.2.1 hB.1 (by norm_num)
    linarith
  have hb_sq : (pulseField fothJ K t χ) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb_abs 2
  exact ⟨hb_abs, by linarith⟩

private theorem pulseB''_continuous : Continuous pulseB'' := by
  have h1 : ∀ y : ℝ, pulseB'' y = -6 * max 0 (1 - y ^ 2) * (1 - 5 * y ^ 2) := by
    intro y
    unfold pulseB''
    split_ifs with h
    · have hab := abs_lt.mp h
      have hpos : 0 ≤ 1 - y ^ 2 := by nlinarith
      rw [max_eq_right hpos]
    · push_neg at h
      have hle : 1 - y ^ 2 ≤ 0 := by
        rcases le_abs.mp h with h1 | h1 <;> nlinarith
      rw [max_eq_left hle]; ring
  have hfun : pulseB'' = fun y => -6 * max 0 (1 - y ^ 2) * (1 - 5 * y ^ 2) := funext h1
  rw [hfun]
  exact ((continuous_const.mul (continuous_const.max (continuous_const.sub (continuous_id.pow 2)))).mul
    (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))

private theorem hasDerivAt_pulseB_all (y : ℝ) :
    HasDerivAt pulseB (pulseB' y) y ∧ HasDerivAt pulseB' (pulseB'' y) y := by
  by_cases hlt : |y| < 1
  · exact hasDerivAt_pulseB_of_abs_lt hlt
  · by_cases hgt : 1 < |y|
    · have hopen : {z : ℝ | 1 < |z|} ∈ nhds y :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      have hnot_y : ¬(|y| < 1) := hlt
      have heqB : pulseB =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen] with z hz
        rw [pulseB, if_neg (by linarith)]
      have heqB' : pulseB' =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen] with z hz
        rw [pulseB', if_neg (by linarith)]
      rw [show pulseB' y = 0 by rw [pulseB', if_neg hnot_y],
          show pulseB'' y = 0 by rw [pulseB'', if_neg hnot_y]]
      exact ⟨(hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq heqB,
             (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq heqB'⟩
    · have hab1 : |y| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hy2 : y ^ 2 = 1 := by rw [← sq_abs, hab1]; norm_num
      have hBy : pulseB y = 0 := by rw [pulseB, if_neg hlt]
      have hB'y : pulseB' y = 0 := by rw [pulseB', if_neg hlt]
      have hB''y : pulseB'' y = 0 := by rw [pulseB'', if_neg hlt]
      rw [hB'y, hB''y]
      have hfactor : ∀ z : ℝ, |z| < 1 → |1 - z ^ 2| ≤ 2 * |z - y| := by
        intro z hz
        have hdiff : 1 - z ^ 2 = -(z - y) * (z + y) := by linear_combination -hy2
        rw [hdiff, abs_mul, abs_neg]
        have hsum : |z + y| ≤ 2 := by
          have := abs_add_le z y
          linarith
        nlinarith [abs_nonneg (z - y)]
      constructor
      · rw [hasDerivAt_iff_tendsto]
        have hbd : ∀ z : ℝ, ‖z - y‖⁻¹ * ‖pulseB z - pulseB y - (z - y) • (0 : ℝ)‖ ≤
            8 * |z - y| ^ 2 := by
          intro z
          rw [hBy, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hz : |z| < 1
          · have hfac := hfactor z hz
            have hBz : |pulseB z| ≤ 8 * |z - y| ^ 3 := by
              rw [pulseB, if_pos hz, abs_pow]
              have h3 : |1 - z ^ 2| ^ 3 ≤ (2 * |z - y|) ^ 3 :=
                pow_le_pow_left₀ (abs_nonneg _) hfac 3
              linarith
            by_cases hzy : z = y
            · subst hzy; simp
            · have hpos : 0 < |z - y| := abs_pos.mpr (sub_ne_zero.mpr hzy)
              have hmul : |z - y|⁻¹ * |pulseB z| ≤ |z - y|⁻¹ * (8 * |z - y| ^ 3) :=
                mul_le_mul_of_nonneg_left hBz (by positivity)
              have heq : |z - y|⁻¹ * (8 * |z - y| ^ 3) = 8 * |z - y| ^ 2 := by
                field_simp [ne_of_gt hpos]
              linarith
          · rw [pulseB, if_neg hz, abs_zero, mul_zero]; positivity
        have htend : Filter.Tendsto (fun z : ℝ => 8 * |z - y| ^ 2) (nhds y) (nhds 0) := by
          have h : Continuous (fun z : ℝ => 8 * |z - y| ^ 2) :=
            continuous_const.mul ((continuous_id.sub continuous_const).abs.pow 2)
          simpa using h.continuousAt.tendsto (x := y)
        exact squeeze_zero (fun z => by positivity) hbd htend
      · rw [hasDerivAt_iff_tendsto]
        have hbd : ∀ z : ℝ, ‖z - y‖⁻¹ * ‖pulseB' z - pulseB' y - (z - y) • (0 : ℝ)‖ ≤
            24 * |z - y| := by
          intro z
          rw [hB'y, smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
          by_cases hz : |z| < 1
          · have hfac := hfactor z hz
            have hB'z : |pulseB' z| ≤ 24 * |z - y| ^ 2 := by
              rw [pulseB', if_pos hz, abs_mul, abs_mul, abs_pow]
              have h2 : |1 - z ^ 2| ^ 2 ≤ (2 * |z - y|) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hfac 2
              have hab6 : |(-6 : ℝ)| = 6 := by norm_num
              rw [hab6]
              have h6z : 6 * |z| ≤ 6 := by linarith
              have h1 : 6 * |z| * |1 - z ^ 2| ^ 2 ≤ 6 * (2 * |z - y|) ^ 2 :=
                mul_le_mul h6z h2 (by positivity) (by norm_num)
              linarith
            by_cases hzy : z = y
            · subst hzy; simp
            · have hpos : 0 < |z - y| := abs_pos.mpr (sub_ne_zero.mpr hzy)
              have hmul : |z - y|⁻¹ * |pulseB' z| ≤ |z - y|⁻¹ * (24 * |z - y| ^ 2) :=
                mul_le_mul_of_nonneg_left hB'z (by positivity)
              have heq : |z - y|⁻¹ * (24 * |z - y| ^ 2) = 24 * |z - y| := by
                field_simp [ne_of_gt hpos]
              linarith
          · rw [pulseB', if_neg hz, abs_zero, mul_zero]; positivity
        have htend : Filter.Tendsto (fun z : ℝ => 24 * |z - y|) (nhds y) (nhds 0) := by
          have h : Continuous (fun z : ℝ => 24 * |z - y|) :=
            continuous_const.mul (continuous_id.sub continuous_const).abs
          simpa using h.continuousAt.tendsto (x := y)
        exact squeeze_zero (fun z => by positivity) hbd htend

private theorem contDiff_two_pulseB : ContDiff ℝ 2 pulseB := by
  have hdiffB : Differentiable ℝ pulseB := fun y => (hasDerivAt_pulseB_all y).1.differentiableAt
  have hderivB : deriv pulseB = pulseB' := funext fun y => (hasDerivAt_pulseB_all y).1.deriv
  have hdiffB' : Differentiable ℝ pulseB' := fun y => (hasDerivAt_pulseB_all y).2.differentiableAt
  have hderivB' : deriv pulseB' = pulseB'' := funext fun y => (hasDerivAt_pulseB_all y).2.deriv
  have hC1 : ContDiff ℝ 1 pulseB' := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hdiffB', by simp, ?_⟩
    rw [hderivB']
    exact contDiff_zero.mpr pulseB''_continuous
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiffB, by simp, ?_⟩
  rw [hderivB]
  exact hC1

private theorem pulseHCore_eq_zero_of_not_abs_lt {J u : ℝ} (hu : ¬(|u| < 1)) :
    pulseHCore J u = 0 := by
  unfold pulseHCore
  have hB1 : pulseB u = 0 := by rw [pulseB, if_neg hu]
  have hnot_d : ¬(|u / fothDelta| < 1) := by
    have hδ_pos : 0 < fothDelta := by unfold fothDelta; norm_num
    rw [abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos]
    have hδ_le : fothDelta ≤ 1 := by unfold fothDelta; norm_num
    linarith [not_lt.mp hu]
  have hB2 : pulseB (u / fothDelta) = 0 := by rw [pulseB, if_neg hnot_d]
  rw [hB1, hB2]; ring

private theorem pulseH_eq_sub (J s : ℝ) :
    pulseH J s = pulseHCore J (s - 1) - pulseHCore J (-s - 1) := by
  unfold pulseH
  by_cases h1 : 0 < s ∧ s < 2
  · rw [if_pos h1]
    have h0 : pulseHCore J (-s - 1) = 0 := pulseHCore_eq_zero_of_not_abs_lt (by
      rw [abs_lt]; push_neg; intro _; linarith)
    rw [h0, sub_zero]
  · rw [if_neg h1]
    by_cases h2 : -2 < s ∧ s < 0
    · rw [if_pos h2]
      have h0 : pulseHCore J (s - 1) = 0 := pulseHCore_eq_zero_of_not_abs_lt (by
        rw [abs_lt]; push_neg; intro _; linarith)
      rw [h0, zero_sub]
    · rw [if_neg h2]
      have h0a : pulseHCore J (s - 1) = 0 := pulseHCore_eq_zero_of_not_abs_lt (by
        rw [abs_lt]; rintro ⟨ha, hb⟩; exact h1 ⟨by linarith, by linarith⟩)
      have h0b : pulseHCore J (-s - 1) = 0 := pulseHCore_eq_zero_of_not_abs_lt (by
        rw [abs_lt]; rintro ⟨ha, hb⟩; exact h2 ⟨by linarith, by linarith⟩)
      rw [h0a, h0b, sub_zero]

private theorem contDiff_two_pulseH (J : ℝ) : ContDiff ℝ 2 (pulseH J) := by
  have hCore : ContDiff ℝ 2 (pulseHCore J) := by
    unfold pulseHCore
    have hpoly : ContDiff ℝ 2 (fun u : ℝ => 1 - u + 3 * u ^ 2) :=
      (contDiff_const.sub contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
    have hterm1 : ContDiff ℝ 2 (fun u : ℝ => pulseB u * (1 - u + 3 * u ^ 2)) :=
      contDiff_two_pulseB.mul hpoly
    have hterm2 : ContDiff ℝ 2 (fun u : ℝ => (J / 2) * u ^ 2 * pulseB (u / fothDelta)) :=
      (contDiff_const.mul (contDiff_id.pow 2)).mul
        (contDiff_two_pulseB.comp (contDiff_id.div_const fothDelta))
    exact hterm1.sub hterm2
  have hfun : pulseH J = fun s => pulseHCore J (s - 1) - pulseHCore J (-s - 1) :=
    funext (pulseH_eq_sub J)
  rw [hfun]
  exact (hCore.comp (contDiff_id.sub contDiff_const)).sub
    (hCore.comp (contDiff_id.neg.sub contDiff_const))

private theorem contDiff_two_pulseField (J K : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseField J K p.1 p.2) := by
  unfold pulseField
  exact (contDiff_const.mul ((contDiff_two_pulseH J).comp (contDiff_const.mul contDiff_fst))).mul
    (contDiff_two_pulseB.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const)))

private theorem contDiff_two_pulseL {K : ℝ} (hK : 100 ≤ K) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseL fothJ K p.1 p.2) := by
  unfold pulseL
  refine contDiff_const.mul ((contDiff_const.sub ((contDiff_two_pulseField fothJ K).pow 2)).log ?_)
  intro p
  have hge := (pulseField_fothJ_global_bound hK p.1 p.2).2
  linarith

private theorem hasDerivAt_pulseH_at_one (J : ℝ) :
    pulseH J 1 = 1 ∧ pulseH' J 1 = -1 ∧
    HasDerivAt (pulseH J) (-1) 1 ∧ HasDerivAt (pulseH' J) (-J) 1 := by
  have hopen : Set.Ioo (0 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have heqH : pulseH J =ᶠ[nhds (1 : ℝ)] fun s => pulseHCore J (s - 1) := by
    filter_upwards [hopen] with s hs
    simp [pulseH, hs.1, hs.2]
  have heqH' : pulseH' J =ᶠ[nhds (1 : ℝ)] fun s => pulseHCore' J (s - 1) := by
    filter_upwards [hopen] with s hs
    simp [pulseH', hs.1, hs.2]
  have hB0 : pulseB 0 = 1 := by simp [pulseB]
  have hB'0 : pulseB' 0 = 0 := by simp [pulseB']
  have hB''0 : pulseB'' 0 = -6 := by simp [pulseB'']
  have hH1 : pulseH J 1 = 1 := by
    simp [pulseH, pulseHCore, hB0]
  have hH'1 : pulseH' J 1 = -1 := by
    simp [pulseH', pulseHCore', hB0, hB'0]
  obtain ⟨hBd0, hB'd0⟩ := hasDerivAt_pulseB_of_abs_lt (by norm_num : |(0 : ℝ)| < 1)
  rw [hB'0] at hBd0
  rw [hB''0] at hB'd0
  have hu : HasDerivAt (fun s : ℝ => s - 1) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hud : HasDerivAt (fun s : ℝ => (s - 1) / fothDelta) (1 / fothDelta) 1 := by
    simpa using hu.div_const fothDelta
  have hB_u : HasDerivAt (fun s : ℝ => pulseB (s - 1)) 0 1 := by
    let g : ℝ → ℝ := fun s => s - 1
    have hg : HasDerivAt g 1 1 := hu
    have h0 : HasDerivAt pulseB 0 (g 1) := by simpa [g] using hBd0
    have h := h0.comp (1 : ℝ) hg
    convert h using 1; ring
  have hB'_u : HasDerivAt (fun s : ℝ => pulseB' (s - 1)) (-6) 1 := by
    let g : ℝ → ℝ := fun s => s - 1
    have hg : HasDerivAt g 1 1 := hu
    have h0 : HasDerivAt pulseB' (-6) (g 1) := by simpa [g] using hB'd0
    have h := h0.comp (1 : ℝ) hg
    convert h using 1; ring
  have hB_ud : HasDerivAt (fun s : ℝ => pulseB ((s - 1) / fothDelta)) 0 1 := by
    have h0 : HasDerivAt pulseB 0 ((1 - 1) / fothDelta) := by simpa using hBd0
    have h := h0.comp (1 : ℝ) hud
    convert h using 1; ring
  have hB'_ud : HasDerivAt (fun s : ℝ => pulseB' ((s - 1) / fothDelta)) (-6 / fothDelta) 1 := by
    have h0 : HasDerivAt pulseB' (-6) ((1 - 1) / fothDelta) := by simpa using hB'd0
    have h := h0.comp (1 : ℝ) hud
    convert h using 1; ring
  have hd1 : HasDerivAt (fun s => pulseHCore J (s - 1)) (-1) 1 := by
    unfold pulseHCore
    have hpoly : HasDerivAt (fun s : ℝ => 1 - (s - 1) + 3 * (s - 1) ^ 2) (-1) 1 := by
      have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hu).add ((hu.pow 2).const_mul (3 : ℝ))
      convert h using 1; norm_num
    have hterm1 : HasDerivAt (fun s : ℝ => pulseB (s - 1) * (1 - (s - 1) + 3 * (s - 1) ^ 2)) (-1) 1 := by
      convert hB_u.mul hpoly using 1; simp [hB0]
    have hterm2 : HasDerivAt (fun s : ℝ => (J / 2) * (s - 1) ^ 2 * pulseB ((s - 1) / fothDelta)) 0 1 := by
      have hsq : HasDerivAt (fun s : ℝ => (J / 2) * (s - 1) ^ 2) 0 1 := by
        have h := (hu.pow 2).const_mul (J / 2)
        convert h using 1; norm_num
      convert hsq.mul hB_ud using 1; norm_num
    convert hterm1.sub hterm2 using 1; ring
  have hd2 : HasDerivAt (fun s => pulseHCore' J (s - 1)) (-J) 1 := by
    unfold pulseHCore'
    have hpoly : HasDerivAt (fun s : ℝ => 1 - (s - 1) + 3 * (s - 1) ^ 2) (-1) 1 := by
      have h := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hu).add ((hu.pow 2).const_mul (3 : ℝ))
      convert h using 1; norm_num
    have hT1 : HasDerivAt (fun s : ℝ => pulseB' (s - 1) * (1 - (s - 1) + 3 * (s - 1) ^ 2)) (-6) 1 := by
      convert hB'_u.mul hpoly using 1; simp [hB'0]
    have hT2 : HasDerivAt (fun s : ℝ => pulseB (s - 1) * (-1 + 6 * (s - 1))) 6 1 := by
      have hlin : HasDerivAt (fun s : ℝ => -1 + 6 * (s - 1)) 6 1 := by
        have h := (hasDerivAt_const (1 : ℝ) (-1 : ℝ)).add (hu.const_mul (6 : ℝ))
        convert h using 1; ring
      convert hB_u.mul hlin using 1; simp [hB0]
    have hT3a : HasDerivAt (fun s : ℝ => 2 * (s - 1) * pulseB ((s - 1) / fothDelta)) 2 1 := by
      have h2u : HasDerivAt (fun s : ℝ => 2 * (s - 1)) 2 1 := by
        simpa using hu.const_mul (2 : ℝ)
      convert h2u.mul hB_ud using 1; simp [hB0]
    have hT3b : HasDerivAt (fun s : ℝ => (s - 1) ^ 2 * (pulseB' ((s - 1) / fothDelta) / fothDelta)) 0 1 := by
      have hu2 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2) 0 1 := by
        have h := hu.pow 2; convert h using 1; norm_num
      convert hu2.mul (hB'_ud.div_const fothDelta) using 1; norm_num
    have hT3 : HasDerivAt (fun s : ℝ => (J / 2) *
        (2 * (s - 1) * pulseB ((s - 1) / fothDelta) +
          (s - 1) ^ 2 * (pulseB' ((s - 1) / fothDelta) / fothDelta))) J 1 := by
      have h := (hT3a.add hT3b).const_mul (J / 2)
      convert h using 1; ring
    convert (hT1.add hT2).sub hT3 using 1; ring
  exact ⟨hH1, hH'1, hd1.congr_of_eventuallyEq heqH, hd2.congr_of_eventuallyEq heqH'⟩

private theorem tan_gt_self_pos {x : ℝ} (hx0 : 0 < x) (hx_hi : x < Real.pi / 2) :
    x < Real.sin x / Real.cos x := by
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_hi⟩
  rw [lt_div_iff₀ hcos]
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hf : ∀ t : ℝ, HasDerivAt f (t * Real.sin t) t := fun t => by
    have h := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
    convert h using 1; simp
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun t _ => (hf t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f (fun t => t * Real.sin t) hx0 hcont
    (fun t _ => hf t)
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hmv
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, hx_hi])
  have hc_pos : 0 < c * Real.sin c := mul_pos hc.1 hsin_c
  rw [eq_div_iff (ne_of_gt hx0)] at hmv
  nlinarith

private theorem tan_le_two_mul_of_small {x : ℝ} (hx0 : 0 ≤ x) (hx_hi : x ≤ 1 / 4) :
    Real.sin x / Real.cos x ≤ 2 * x := by
  have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos x := by
    have h1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have hsin_le : Real.sin x ≤ x := Real.sin_le hx0
  rw [div_le_iff₀ hcos_pos]
  nlinarith

private theorem pulse_inward_deriv_neg
    (K B B' B'' χ_H : ℝ) (hK : 100 ≤ K)
    (hB_lo : (1 : ℝ) / 1000 < B) (hB_le : B ≤ 1)
    (_hB'_ab : |B'| ≤ 6) (hB''_ab : |B''| ≤ 6)
    (hχ_lo : Real.pi / 4 < χ_H) (hχ_hi : χ_H < Real.pi / 2) :
    let d := 1 - (B / K) ^ 2
    let L_tt := (B ^ 2 - fothJ * B ^ 2) / d + 2 * (B / K) ^ 2 * B ^ 2 / d ^ 2
    let L_χχ := (256 * B' ^ 2 + 256 * B * B'') / d + 2 * (B / K) ^ 2 * (256 * B' ^ 2) / d ^ 2
    L_tt - L_χχ + (Real.sin χ_H)⁻¹ ^ 2 < 0 := by
  dsimp only
  have hK_pos : 0 < K := by linarith
  have hB_nn : 0 ≤ B := by linarith
  have hBK_nn : 0 ≤ B / K := div_nonneg hB_nn (le_of_lt hK_pos)
  have hBK_le : B / K ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith
  have hBK2_le : (B / K) ^ 2 ≤ 1 / 10000 := by
    have h := pow_le_pow_left₀ hBK_nn hBK_le 2; linarith
  have hden_ge : (3 : ℝ) / 4 ≤ 1 - (B / K) ^ 2 := by linarith
  have hden_pos : 0 < 1 - (B / K) ^ 2 := by linarith
  have hden_le1 : 1 - (B / K) ^ 2 ≤ 1 := by linarith [sq_nonneg (B / K)]
  have hLtt_lt : (B ^ 2 - fothJ * B ^ 2) / (1 - (B / K) ^ 2) +
      2 * (B / K) ^ 2 * B ^ 2 / (1 - (B / K) ^ 2) ^ 2 < -19998 := by
    have hB2_gt : (1 : ℝ) / 1000000 < B ^ 2 := by nlinarith
    have hnum_lt : B ^ 2 - fothJ * B ^ 2 < -19999 := by unfold fothJ; nlinarith
    have hterm1 : (B ^ 2 - fothJ * B ^ 2) / (1 - (B / K) ^ 2) < -19999 := by
      rw [div_lt_iff₀ hden_pos]; nlinarith
    have hterm2 : 2 * (B / K) ^ 2 * B ^ 2 / (1 - (B / K) ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      have hB2_le : B ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hLχχ_ge : -14340 ≤ (256 * B' ^ 2 + 256 * B * B'') / (1 - (B / K) ^ 2) +
      2 * (B / K) ^ 2 * (256 * B' ^ 2) / (1 - (B / K) ^ 2) ^ 2 := by
    have hBB'' : -6 ≤ B * B'' := by
      have h := abs_le.mp hB''_ab; nlinarith
    have hnum_ge : -1536 ≤ 256 * B' ^ 2 + 256 * B * B'' := by nlinarith [sq_nonneg B']
    have hterm1 : -14340 ≤ (256 * B' ^ 2 + 256 * B * B'') / (1 - (B / K) ^ 2) := by
      rw [le_div_iff₀ hden_pos]; nlinarith
    have hterm2 : 0 ≤ 2 * (B / K) ^ 2 * (256 * B' ^ 2) / (1 - (B / K) ^ 2) ^ 2 := by positivity
    linarith
  have hcsc_lt : (Real.sin χ_H)⁻¹ ^ 2 < 2 := by
    have hsinH_pos : 0 < Real.sin χ_H :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsin_gt : Real.sqrt 2 / 2 < Real.sin χ_H := by
      have h1 : Real.sin (Real.pi / 4) < Real.sin χ_H :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], le_of_lt hχ_hi⟩ hχ_lo
      rwa [Real.sin_pi_div_four] at h1
    have hsin2_gt : (1 : ℝ) / 2 < Real.sin χ_H ^ 2 := by
      have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    rw [inv_pow, inv_lt_comm₀ (sq_pos_of_pos hsinH_pos) (by norm_num)]
    linarith
  linarith

/-- Theorem 7 (Part C2 — Global `C²` controlled transient trapping pulse on `ℝ × S³`, global
non-ghost conformal regularity, standalone nondegenerate FOTH with genuine `HasDerivAt`
inward-null expansion derivative `l_- θ_+ < 0`, & exact reversion to ESU after the pulse):
For EVERY `K ≥ 100` (with localized curvature jet `J = fothJ = 2 × 10¹⁰`, `fothDelta = 1 / 150000`,
`t_* = 1 / K`, `χ_0 = π/2 - 1/(4K)`, `χ_out = π/2 - 3/(16K)`):
1. **Global `C²` regularity across ALL seams** (`y = ±1`, `s = ±2, ±1 ± fothDelta, 0`):
   `ContDiff ℝ 2 pulseB`, `ContDiff ℝ 2 (pulseH fothJ)`,
   `ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseField fothJ K p.1 p.2)`, and
   `ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseL fothJ K p.1 p.2)`;
2. `pulseH` is exactly odd (`pulseH J (-s) = -pulseH J s`), compactly supported in `(-2, 2)`,
   and obeys the **global non-ghost / non-singular conformal bound**
   `∀ t χ : ℝ, (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K t χ) ^ 2`;
3. **Exact reversion to ESU after the pulse:** for ALL `|t| ≥ 2 / K` and ALL `χ : ℝ`,
   `pulseField fothJ K t χ = 0`, `pulseL fothJ K t χ = 0`, `esuThetaPlus = 2 cot χ`, and
   `esuThetaMinus = -2 cot χ`;
4. **Strictly trapped northern annulus center `(1/K, χ_0)`:**
   `0 < χ_0 < χ_out < π/2`, `esuThetaPlus fothJ K (1/K) χ_0 < 0`, AND
   `esuThetaMinus fothJ K (1/K) χ_0 < 0`;
5. **Strictly untrapped outer collar `[χ_out, π/2)`:** for ALL `χ ∈ [χ_out, π/2)`,
   `pulseField fothJ K (1/K) χ = 0`, `esuThetaPlus fothJ K (1/K) χ > 0`, AND
   `esuThetaMinus fothJ K (1/K) χ < 0`;
6. **Nondegenerate Future Outer Trapping Horizon (FOTH) on the closed ESU pulse:** there exists
   `χ_H ∈ (χ_0, χ_out)` with:
   - genuine `HasDerivAt` bindings `HasDerivAt (fun t => pulseL fothJ K t χ_H) (pulseLt ...) (1/K)`
     and `HasDerivAt (fun χ => pulseL fothJ K (1/K) χ) (pulseLchi ...) χ_H`;
   - `esuThetaPlus fothJ K (1/K) χ_H = 0` and `esuThetaMinus fothJ K (1/K) χ_H < 0`;
   - genuine calculus derivatives `HasDerivAt (fun t => esuThetaPlus fothJ K t χ_H) dθ_t (1/K)`
     and `HasDerivAt (fun χ => esuThetaPlus fothJ K (1/K) χ) dθ_χ χ_H`;
   - strictly negative inward-null expansion derivative `dθ_t - dθ_χ < 0` (`l_- θ_+ < 0`).
*(Honest scope separation: this theorem proves the closed-ESU transient FOTH of
`prop:realizations` (iii) standalone; constructing an asymptotically flat normal-flux trapping
horizon for `prop:normalflux` remains an open problem in `paper/manuscript/appendices/app_j.tex:72`.)* -/
theorem realization3_esu_trapping_pulse_and_foth (K : ℝ) (hK : 100 ≤ K) :
    (ContDiff ℝ 2 pulseB ∧
      ContDiff ℝ 2 (pulseH fothJ) ∧
      ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseField fothJ K p.1 p.2) ∧
      ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseL fothJ K p.1 p.2)) ∧
    (∀ s : ℝ, pulseH fothJ (-s) = -pulseH fothJ s) ∧
    (∀ t χ : ℝ, (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K t χ) ^ 2) ∧
    (∀ t χ : ℝ, 2 / K ≤ |t| →
      pulseField fothJ K t χ = 0 ∧ pulseL fothJ K t χ = 0 ∧
      esuThetaPlus fothJ K t χ = 2 * (Real.cos χ / Real.sin χ) ∧
      esuThetaMinus fothJ K t χ = -2 * (Real.cos χ / Real.sin χ)) ∧
    (0 < pulseChi0 K ∧ pulseChi0 K < pulseChiOut K ∧ pulseChiOut K < Real.pi / 2 ∧
      (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K (1 / K) (pulseChi0 K)) ^ 2 ∧
      esuThetaPlus fothJ K (1 / K) (pulseChi0 K) < 0 ∧
      esuThetaMinus fothJ K (1 / K) (pulseChi0 K) < 0) ∧
    (∀ χ ∈ Set.Ico (pulseChiOut K) (Real.pi / 2),
      pulseField fothJ K (1 / K) χ = 0 ∧
      0 < esuThetaPlus fothJ K (1 / K) χ ∧
      esuThetaMinus fothJ K (1 / K) χ < 0) ∧
    (∃ χ_H ∈ Set.Ioo (pulseChi0 K) (pulseChiOut K),
      HasDerivAt (fun t => pulseL fothJ K t χ_H) (pulseLt fothJ K (1 / K) χ_H) (1 / K) ∧
      HasDerivAt (fun χ => pulseL fothJ K (1 / K) χ) (pulseLchi fothJ K (1 / K) χ_H) χ_H ∧
      esuThetaPlus fothJ K (1 / K) χ_H = 0 ∧
      esuThetaMinus fothJ K (1 / K) χ_H < 0 ∧
      ∃ dθ_t dθ_χ : ℝ,
        HasDerivAt (fun t => esuThetaPlus fothJ K t χ_H) dθ_t (1 / K) ∧
        HasDerivAt (fun χ => esuThetaPlus fothJ K (1 / K) χ) dθ_χ χ_H ∧
        dθ_t - dθ_χ < 0) := by
  have hK_pos : 0 < K := by linarith
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hKt1 : K * (1 / K) = 1 := mul_one_div_cancel hK_ne
  obtain ⟨hH1, hH'1, hHd1, hH'd1⟩ := hasDerivAt_pulseH_at_one fothJ
  have hodd : ∀ s : ℝ, pulseH fothJ (-s) = -pulseH fothJ s := by
    intro s
    unfold pulseH
    by_cases h1 : 0 < s ∧ s < 2
    · have h2 : ¬(0 < -s ∧ -s < 2) := fun ⟨a, _⟩ => by linarith
      have h3 : -2 < -s ∧ -s < 0 := ⟨by linarith, by linarith⟩
      rw [if_neg h2, if_pos h3, if_pos h1]; simp
    · by_cases h2 : -2 < s ∧ s < 0
      · have h3 : 0 < -s ∧ -s < 2 := ⟨by linarith, by linarith⟩
        rw [if_pos h3, if_neg h1, if_pos h2]; simp
      · have h3 : ¬(0 < -s ∧ -s < 2) := fun ⟨a, b⟩ => h2 ⟨by linarith, by linarith⟩
        have h4 : ¬(-2 < -s ∧ -s < 0) := fun ⟨a, b⟩ => h1 ⟨by linarith, by linarith⟩
        rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, neg_zero]
  have hrevert : ∀ t χ : ℝ, 2 / K ≤ |t| →
      pulseField fothJ K t χ = 0 ∧ pulseL fothJ K t χ = 0 ∧
      esuThetaPlus fothJ K t χ = 2 * (Real.cos χ / Real.sin χ) ∧
      esuThetaMinus fothJ K t χ = -2 * (Real.cos χ / Real.sin χ) := by
    intro t χ ht
    have hKt : 2 ≤ |K * t| := by
      rw [abs_mul, abs_of_pos hK_pos]
      have := mul_le_mul_of_nonneg_left ht (le_of_lt hK_pos)
      rwa [mul_div_cancel₀ _ hK_ne] at this
    have hH0 : pulseH fothJ (K * t) = 0 := by
      unfold pulseH
      rcases le_abs.mp hKt with hge | hle
      · have h1 : ¬(0 < K * t ∧ K * t < 2) := fun ⟨_, b⟩ => by linarith
        have h2 : ¬(-2 < K * t ∧ K * t < 0) := fun ⟨_, b⟩ => by linarith
        rw [if_neg h1, if_neg h2]
      · have h1 : ¬(0 < K * t ∧ K * t < 2) := fun ⟨a, _⟩ => by linarith
        have h2 : ¬(-2 < K * t ∧ K * t < 0) := fun ⟨a, _⟩ => by linarith
        rw [if_neg h1, if_neg h2]
    have hH'0 : pulseH' fothJ (K * t) = 0 := by
      unfold pulseH'
      rcases le_abs.mp hKt with hge | hle
      · have h1 : ¬(0 < K * t ∧ K * t < 2) := fun ⟨_, b⟩ => by linarith
        have h2 : ¬(-2 < K * t ∧ K * t < 0) := fun ⟨_, b⟩ => by linarith
        rw [if_neg h1, if_neg h2]
      · have h1 : ¬(0 < K * t ∧ K * t < 2) := fun ⟨a, _⟩ => by linarith
        have h2 : ¬(-2 < K * t ∧ K * t < 0) := fun ⟨a, _⟩ => by linarith
        rw [if_neg h1, if_neg h2]
    have hb0 : pulseField fothJ K t χ = 0 := by simp [pulseField, hH0]
    have hL0 : pulseL fothJ K t χ = 0 := by simp [pulseL, hb0]
    have hLt0 : pulseLt fothJ K t χ = 0 := by simp [pulseLt, hb0, hH'0]
    have hLχ0 : pulseLchi fothJ K t χ = 0 := by simp [pulseLchi, hb0, hH0]
    refine ⟨hb0, hL0, ?_, ?_⟩
    · simp only [esuThetaPlus, hLt0, hLχ0, zero_add]
    · simp only [esuThetaMinus, hLt0, hLχ0, sub_zero, zero_sub]; ring
  have hchi0_gt : Real.pi / 4 < pulseChi0 K := by
    unfold pulseChi0
    have h1 : 1 / (4 * K) ≤ 1 / 400 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hchi_ord : 0 < pulseChi0 K ∧ pulseChi0 K < pulseChiOut K ∧ pulseChiOut K < Real.pi / 2 := by
    have h0 : 0 < pulseChi0 K := by linarith [Real.pi_pos, hchi0_gt]
    unfold pulseChi0 pulseChiOut
    have h1 : 3 / (16 * K) < 1 / (4 * K) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : (0 : ℝ) < 3 / (16 * K) := by positivity
    exact ⟨h0, by linarith, by linarith⟩
  have hcenter : (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K (1 / K) (pulseChi0 K)) ^ 2 ∧
      esuThetaPlus fothJ K (1 / K) (pulseChi0 K) < 0 ∧
      esuThetaMinus fothJ K (1 / K) (pulseChi0 K) < 0 := by
    have hb_val : pulseField fothJ K (1 / K) (pulseChi0 K) = 1 / K := by
      unfold pulseField
      rw [hKt1, hH1]
      simp [pulseB]
    have hF_ge : (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K (1 / K) (pulseChi0 K)) ^ 2 := by
      rw [hb_val]
      have : (1 / K) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hK) 2
      linarith
    have hLt_val : pulseLt fothJ K (1 / K) (pulseChi0 K) = -(1 / K) / (1 - (1 / K) ^ 2) := by
      simp only [pulseLt, hb_val, hKt1, hH'1, sub_self, mul_zero, pulseB]
      norm_num
    have hLχ_val : pulseLchi fothJ K (1 / K) (pulseChi0 K) = 0 := by
      simp [pulseLchi, pulseB']
    have hLt_lt : pulseLt fothJ K (1 / K) (pulseChi0 K) < -(1 / K) := by
      rw [hLt_val]
      have hden_pos : 0 < 1 - (1 / K) ^ 2 := by rw [← hb_val]; linarith
      have hden_lt : 1 - (1 / K) ^ 2 < 1 := by
        have : 0 < (1 / K) ^ 2 := by positivity
        linarith
      rw [div_lt_iff₀ hden_pos]
      nlinarith [show (0 : ℝ) < 1 / K by positivity]
    have hcot_eq : Real.cos (pulseChi0 K) / Real.sin (pulseChi0 K) =
        Real.sin (1 / (4 * K)) / Real.cos (1 / (4 * K)) := by
      unfold pulseChi0
      rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hcot_le : Real.cos (pulseChi0 K) / Real.sin (pulseChi0 K) ≤ 1 / (2 * K) := by
      rw [hcot_eq]
      have hsmall : 1 / (4 * K) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h := tan_le_two_mul_of_small (by positivity) hsmall
      have h2 : 2 * (1 / (4 * K)) = 1 / (2 * K) := by ring
      linarith
    have hcot_nn : 0 ≤ Real.cos (pulseChi0 K) / Real.sin (pulseChi0 K) := by
      have hc : 0 < Real.cos (pulseChi0 K) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hs : 0 < Real.sin (pulseChi0 K) := Real.sin_pos_of_pos_of_lt_pi hchi_ord.1 (by linarith)
      positivity
    have hθp : esuThetaPlus fothJ K (1 / K) (pulseChi0 K) < 0 := by
      unfold esuThetaPlus
      rw [hLχ_val, add_zero]
      have : 1 / (2 * K) = (1 / 2) * (1 / K) := by ring
      linarith
    have hθm : esuThetaMinus fothJ K (1 / K) (pulseChi0 K) < 0 := by
      unfold esuThetaMinus
      rw [hLχ_val, sub_zero]
      have : 0 < 1 / K := by positivity
      linarith
    exact ⟨hF_ge, hθp, hθm⟩
  have hcollar : ∀ χ ∈ Set.Ico (pulseChiOut K) (Real.pi / 2),
      pulseField fothJ K (1 / K) χ = 0 ∧
      0 < esuThetaPlus fothJ K (1 / K) χ ∧
      esuThetaMinus fothJ K (1 / K) χ < 0 := by
    intro χ hχ
    have hy_ge : 1 ≤ 16 * K * (χ - pulseChi0 K) := by
      have hdiff : pulseChiOut K - pulseChi0 K = 1 / (16 * K) := by
        unfold pulseChiOut pulseChi0; field_simp [hK_ne]; ring
      have h1 : 1 / (16 * K) ≤ χ - pulseChi0 K := by linarith [hχ.1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * K)
      rwa [mul_one_div_cancel (by positivity : 16 * K ≠ 0)] at h2
    have hnot : ¬(|16 * K * (χ - pulseChi0 K)| < 1) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hB0 : pulseB (16 * K * (χ - pulseChi0 K)) = 0 := by rw [pulseB, if_neg hnot]
    have hB'0 : pulseB' (16 * K * (χ - pulseChi0 K)) = 0 := by rw [pulseB', if_neg hnot]
    have hb0 : pulseField fothJ K (1 / K) χ = 0 := by simp [pulseField, hB0]
    have hLt0 : pulseLt fothJ K (1 / K) χ = 0 := by simp [pulseLt, hB0]
    have hLχ0 : pulseLchi fothJ K (1 / K) χ = 0 := by simp [pulseLchi, hB'0]
    have hχ_pos : 0 < χ := lt_trans hchi_ord.1 (lt_of_lt_of_le hchi_ord.2.1 hχ.1)
    have hcos_pos : 0 < Real.cos χ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hχ.2⟩
    have hsin_pos : 0 < Real.sin χ := Real.sin_pos_of_pos_of_lt_pi hχ_pos (by linarith [hχ.2])
    have hcot_pos : 0 < Real.cos χ / Real.sin χ := div_pos hcos_pos hsin_pos
    refine ⟨hb0, ?_, ?_⟩
    · simp only [esuThetaPlus, hLt0, hLχ0, zero_add]; linarith
    · simp only [esuThetaMinus, hLt0, hLχ0, sub_zero, zero_sub]; linarith
  have hfoth : ∃ χ_H ∈ Set.Ioo (pulseChi0 K) (pulseChiOut K),
      HasDerivAt (fun t => pulseL fothJ K t χ_H) (pulseLt fothJ K (1 / K) χ_H) (1 / K) ∧
      HasDerivAt (fun χ => pulseL fothJ K (1 / K) χ) (pulseLchi fothJ K (1 / K) χ_H) χ_H ∧
      esuThetaPlus fothJ K (1 / K) χ_H = 0 ∧
      esuThetaMinus fothJ K (1 / K) χ_H < 0 ∧
      ∃ dθ_t dθ_χ : ℝ,
        HasDerivAt (fun t => esuThetaPlus fothJ K t χ_H) dθ_t (1 / K) ∧
        HasDerivAt (fun χ => esuThetaPlus fothJ K (1 / K) χ) dθ_χ χ_H ∧
        dθ_t - dθ_χ < 0 := by
    have hcont_θ : ContinuousOn (fun χ => esuThetaPlus fothJ K (1 / K) χ)
        (Set.Icc (pulseChi0 K) (pulseChiOut K)) := by
      have hy_cont : Continuous (fun χ : ℝ => 16 * K * (χ - pulseChi0 K)) :=
        continuous_const.mul (continuous_id.sub continuous_const)
      have hb_cont : Continuous (fun χ => pulseField fothJ K (1 / K) χ) :=
        continuous_const.mul (pulseB_continuous.comp hy_cont)
      have hden_ne : ∀ χ ∈ Set.Icc (pulseChi0 K) (pulseChiOut K),
          1 - (pulseField fothJ K (1 / K) χ) ^ 2 ≠ 0 := by
        intro χ _
        have hB := pulseB_bounds (16 * K * (χ - pulseChi0 K))
        have hb_le : |pulseField fothJ K (1 / K) χ| ≤ 1 / K := by
          simp only [pulseField, hKt1, hH1, mul_one, abs_mul, abs_of_pos (by positivity : 0 < 1 / K),
            abs_of_nonneg hB.1]
          nlinarith [hB.2.1]
        have hb_sq : (pulseField fothJ K (1 / K) χ) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hb_le.trans (one_div_le_one_div_of_le (by norm_num) hK)) 2
        linarith
      have hLt_c : ContinuousOn (fun χ => pulseLt fothJ K (1 / K) χ)
          (Set.Icc (pulseChi0 K) (pulseChiOut K)) := by
        unfold pulseLt
        refine (hb_cont.continuousOn.mul
          (continuous_const.mul (pulseB_continuous.comp hy_cont)).continuousOn).div
          (continuousOn_const.sub (hb_cont.pow 2).continuousOn) hden_ne
      have hLχ_c : ContinuousOn (fun χ => pulseLchi fothJ K (1 / K) χ)
          (Set.Icc (pulseChi0 K) (pulseChiOut K)) := by
        unfold pulseLchi
        refine (hb_cont.continuousOn.mul
          (continuous_const.mul (pulseB'_continuous.comp hy_cont)).continuousOn).div
          (continuousOn_const.sub (hb_cont.pow 2).continuousOn) hden_ne
      have hcot_c : ContinuousOn (fun χ => Real.cos χ / Real.sin χ)
          (Set.Icc (pulseChi0 K) (pulseChiOut K)) := by
        refine Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun χ hχ => ?_
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hchi_ord.1 hχ.1)
          (by linarith [hχ.2, hchi_ord.2.2]))
      unfold esuThetaPlus
      exact continuousOn_const.mul ((hLt_c.add hLχ_c).add hcot_c)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (esuThetaPlus fothJ K (1 / K) (pulseChi0 K))
        (esuThetaPlus fothJ K (1 / K) (pulseChiOut K)) := by
      refine ⟨le_of_lt hcenter.2.1, le_of_lt (hcollar (pulseChiOut K) ⟨le_rfl, hchi_ord.2.2⟩).2.1⟩
    obtain ⟨χ_H, hχH_icc, hθp0⟩ :=
      intermediate_value_Icc (le_of_lt hchi_ord.2.1) hcont_θ h0_mem
    have hχH_gt : pulseChi0 K < χ_H := lt_of_le_of_ne hχH_icc.1 fun heq => by
      rw [← heq] at hθp0; linarith [hcenter.2.1]
    have hχH_lt : χ_H < pulseChiOut K := lt_of_le_of_ne hχH_icc.2 fun heq => by
      rw [heq] at hθp0
      linarith [(hcollar (pulseChiOut K) ⟨le_rfl, hchi_ord.2.2⟩).2.1]
    set y_H : ℝ := 16 * K * (χ_H - pulseChi0 K)
    have hyH_pos : 0 < y_H := mul_pos (by positivity) (sub_pos.mpr hχH_gt)
    have hyH_lt1 : y_H < 1 := by
      have hdiff : pulseChiOut K - pulseChi0 K = 1 / (16 * K) := by
        unfold pulseChiOut pulseChi0; field_simp [hK_ne]; ring
      have h1 : χ_H - pulseChi0 K < 1 / (16 * K) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 16 * K)
      rwa [mul_one_div_cancel (by positivity : 16 * K ≠ 0)] at h2
    have hyH_abs : |y_H| < 1 := abs_lt.mpr ⟨by linarith, hyH_lt1⟩
    set B := pulseB y_H
    set B' := pulseB' y_H
    set B'' := pulseB'' y_H
    have hB_bnds := pulseB_bounds y_H
    have hb_eq : pulseField fothJ K (1 / K) χ_H = B / K := by
      simp only [pulseField, hKt1, hH1, mul_one, B, y_H]; ring
    have hden_ge : (3 : ℝ) / 4 ≤ 1 - (B / K) ^ 2 := by
      have hsq : (B / K) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        have h1 : B / K ≤ 1 / 100 := by
          rw [div_le_div_iff₀ hK_pos (by norm_num)]; linarith [hB_bnds.2.1]
        exact pow_le_pow_left₀ (div_nonneg hB_bnds.1 (le_of_lt hK_pos)) h1 2
      linarith
    have hden_pos : 0 < 1 - (B / K) ^ 2 := by linarith
    have hden_ne : 1 - (B / K) ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hcot_gt : 3 / (16 * K) < Real.cos χ_H / Real.sin χ_H := by
      have hcompl : Real.pi / 2 - χ_H > 3 / (16 * K) := by
        unfold pulseChiOut at hχH_lt; linarith
      have hcompl_lt : Real.pi / 2 - χ_H < Real.pi / 2 := by linarith [hchi_ord.1]
      have h1 : Real.cos χ_H / Real.sin χ_H =
          Real.sin (Real.pi / 2 - χ_H) / Real.cos (Real.pi / 2 - χ_H) := by
        rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      rw [h1]
      exact lt_trans hcompl (tan_gt_self_pos (by linarith : 0 < Real.pi / 2 - χ_H) hcompl_lt)
    have hB_lower : (1 : ℝ) / 1000 < B := by
      have hsum0 : pulseLt fothJ K (1 / K) χ_H + pulseLchi fothJ K (1 / K) χ_H =
          -(Real.cos χ_H / Real.sin χ_H) := by
        dsimp only at hθp0; unfold esuThetaPlus at hθp0; linarith
      have hLt_form : pulseLt fothJ K (1 / K) χ_H = -(B ^ 2 / K) / (1 - (B / K) ^ 2) := by
        simp only [pulseLt, hb_eq, hKt1, hH'1, B, y_H]; ring
      have hLχ_form : pulseLchi fothJ K (1 / K) χ_H = (16 * B * B' / K) / (1 - (B / K) ^ 2) := by
        simp only [pulseLchi, hb_eq, hKt1, hH1, B, B', y_H]; ring
      have hcomb_eq : (B ^ 2 - 16 * B * B') / (K * (1 - (B / K) ^ 2)) =
          Real.cos χ_H / Real.sin χ_H := by
        have h := hsum0
        rw [hLt_form, hLχ_form] at h
        have : -(-(B ^ 2 / K) / (1 - (B / K) ^ 2) + 16 * B * B' / K / (1 - (B / K) ^ 2)) =
            (B ^ 2 - 16 * B * B') / (K * (1 - (B / K) ^ 2)) := by
          field_simp [hK_ne, hden_ne]; ring
        linarith
      have hnum_le : B ^ 2 - 16 * B * B' ≤ 97 * B := by
        have hB'ab := abs_le.mp hB_bnds.2.2.1
        nlinarith [hB_bnds.1, hB_bnds.2.1]
      have h97B_nn : 0 ≤ 97 * B := by linarith [hB_bnds.1]
      have hgt_frac : 3 / (16 * K) < (97 * B) / (K * (3 / 4)) := by
        have h1 : (B ^ 2 - 16 * B * B') / (K * (1 - (B / K) ^ 2)) ≤
            (97 * B) / (K * (1 - (B / K) ^ 2)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
        have h2 : (97 * B) / (K * (1 - (B / K) ^ 2)) ≤ (97 * B) / (K * (3 / 4)) :=
          div_le_div_of_nonneg_left h97B_nn (by positivity) (by nlinarith)
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hgt_frac
      nlinarith
    have hθm_neg : esuThetaMinus fothJ K (1 / K) χ_H < 0 := by
      have hrel : esuThetaMinus fothJ K (1 / K) χ_H = 4 * pulseLt fothJ K (1 / K) χ_H := by
        dsimp only at hθp0; unfold esuThetaPlus at hθp0; unfold esuThetaMinus; linarith
      rw [hrel]
      have hLt_form : pulseLt fothJ K (1 / K) χ_H = -(B ^ 2 / K) / (1 - (B / K) ^ 2) := by
        simp only [pulseLt, hb_eq, hKt1, hH'1, B, y_H]; ring
      rw [hLt_form, neg_div]
      have hB2_pos : 0 < B ^ 2 := by nlinarith
      have : 0 < (B ^ 2 / K) / (1 - (B / K) ^ 2) := by positivity
      linarith
    -- Now compute genuine `HasDerivAt` for `t ↦ esuThetaPlus` and `χ ↦ esuThetaPlus` at `(1/K, χ_H)`
    obtain ⟨hBd, hB'd⟩ := hasDerivAt_pulseB_of_abs_lt hyH_abs
    -- Time derivatives at `t = 1/K` (holding `χ = χ_H` fixed):
    have hHt_d : HasDerivAt (fun t => pulseH fothJ (K * t)) (-K) (1 / K) := by
      have hlin : HasDerivAt (fun t => K * t) K (1 / K) := by
        simpa using (hasDerivAt_id (1 / K)).const_mul K
      have hHd1' : HasDerivAt (pulseH fothJ) (-1) (K * (1 / K)) := by rwa [hKt1]
      have hc := hHd1'.comp (1 / K) hlin
      convert hc using 1; ring
    have hH't_d : HasDerivAt (fun t => pulseH' fothJ (K * t)) (-K * fothJ) (1 / K) := by
      have hlin : HasDerivAt (fun t => K * t) K (1 / K) := by
        simpa using (hasDerivAt_id (1 / K)).const_mul K
      have hH'd1' : HasDerivAt (pulseH' fothJ) (-fothJ) (K * (1 / K)) := by rwa [hKt1]
      have hc := hH'd1'.comp (1 / K) hlin
      convert hc using 1; ring
    have hbt_d : HasDerivAt (fun t => pulseField fothJ K t χ_H) (-B) (1 / K) := by
      unfold pulseField
      have h := (hHt_d.const_mul (1 / K)).mul_const B
      convert h using 1; field_simp [hK_ne]
    have hden_t_d : HasDerivAt (fun t => 1 - (pulseField fothJ K t χ_H) ^ 2)
        (2 * (B / K) * B) (1 / K) := by
      have h := (hasDerivAt_const (1 / K) (1 : ℝ)).sub (hbt_d.pow 2)
      convert h using 1; rw [hb_eq]; ring
    set L_tt : ℝ := (B ^ 2 - fothJ * B ^ 2) / (1 - (B / K) ^ 2) +
      2 * (B / K) ^ 2 * B ^ 2 / (1 - (B / K) ^ 2) ^ 2
    have hLt_t_d : HasDerivAt (fun t => pulseLt fothJ K t χ_H) L_tt (1 / K) := by
      have hnum : HasDerivAt (fun t => pulseField fothJ K t χ_H * (pulseH' fothJ (K * t) * B))
          ((-B) * (-B) + (B / K) * (-K * fothJ * B)) (1 / K) := by
        have h1 := hbt_d.mul (hH't_d.mul_const B)
        convert h1 using 1
        rw [hb_eq, hKt1, hH'1]; ring
      have hdiv := hnum.div hden_t_d (by rw [hb_eq]; exact hden_ne)
      convert hdiv using 1
      rw [hb_eq, hKt1, hH'1]
      dsimp only [L_tt]
      field_simp [hK_ne, hden_ne]
      ring
    set L_tχ : ℝ := (-16 * B * B' - 16 * B * B') / (1 - (B / K) ^ 2) -
      2 * (B / K) ^ 2 * (16 * B * B') / (1 - (B / K) ^ 2) ^ 2
    have hLχ_t_d : HasDerivAt (fun t => pulseLchi fothJ K t χ_H) L_tχ (1 / K) := by
      have hnum : HasDerivAt (fun t => pulseField fothJ K t χ_H * (16 * pulseH fothJ (K * t) * B'))
          ((-B) * (16 * B') + (B / K) * (16 * (-K) * B')) (1 / K) := by
        have h1 := hbt_d.mul ((hHt_d.const_mul 16).mul_const B')
        convert h1 using 1
        rw [hb_eq, hKt1, hH1]; ring
      have hdiv := hnum.div hden_t_d (by rw [hb_eq]; exact hden_ne)
      convert hdiv using 1
      rw [hb_eq, hKt1, hH1]
      dsimp only [L_tχ]
      field_simp [hK_ne, hden_ne]
      ring
    have hθp_t_d : HasDerivAt (fun t => esuThetaPlus fothJ K t χ_H) (2 * (L_tt + L_tχ)) (1 / K) := by
      unfold esuThetaPlus
      have h := ((hLt_t_d.add hLχ_t_d).add (hasDerivAt_const (1 / K) (Real.cos χ_H / Real.sin χ_H))).const_mul 2
      convert h using 1; ring
    -- Angular derivatives at `χ = χ_H` (holding `t = 1/K` fixed):
    have hy_χ_d : HasDerivAt (fun χ => 16 * K * (χ - pulseChi0 K)) (16 * K) χ_H := by
      have h := ((hasDerivAt_id χ_H).sub_const (pulseChi0 K)).const_mul (16 * K)
      convert h using 1; ring
    have hBχ_d : HasDerivAt (fun χ => pulseB (16 * K * (χ - pulseChi0 K))) (16 * K * B') χ_H := by
      have h := hBd.comp χ_H hy_χ_d
      convert h using 1; ring
    have hB'χ_d : HasDerivAt (fun χ => pulseB' (16 * K * (χ - pulseChi0 K))) (16 * K * B'') χ_H := by
      have h := hB'd.comp χ_H hy_χ_d
      convert h using 1; ring
    have hbχ_d : HasDerivAt (fun χ => pulseField fothJ K (1 / K) χ) (16 * B') χ_H := by
      unfold pulseField
      have h := hBχ_d.const_mul ((1 / K) * pulseH fothJ (K * (1 / K)))
      convert h using 1; rw [hKt1, hH1]; field_simp [hK_ne]
    have hden_χ_d : HasDerivAt (fun χ => 1 - (pulseField fothJ K (1 / K) χ) ^ 2)
        (-2 * (B / K) * (16 * B')) χ_H := by
      have h := (hasDerivAt_const χ_H (1 : ℝ)).sub (hbχ_d.pow 2)
      convert h using 1; rw [hb_eq]; ring
    have hLt_χ_d : HasDerivAt (fun χ => pulseLt fothJ K (1 / K) χ) L_tχ χ_H := by
      have hnum : HasDerivAt (fun χ => pulseField fothJ K (1 / K) χ *
            (pulseH' fothJ (K * (1 / K)) * pulseB (16 * K * (χ - pulseChi0 K))))
          ((16 * B') * (-B) + (B / K) * (-(16 * K * B'))) χ_H := by
        have h1 := hbχ_d.mul (hBχ_d.const_mul (pulseH' fothJ (K * (1 / K))))
        convert h1 using 1
        rw [hb_eq, hKt1, hH'1]; ring
      have hdiv := hnum.div hden_χ_d (by rw [hb_eq]; exact hden_ne)
      convert hdiv using 1
      rw [hb_eq, hKt1, hH'1]
      dsimp only [L_tχ]
      field_simp [hK_ne, hden_ne]
      ring
    set L_χχ : ℝ := (256 * B' ^ 2 + 256 * B * B'') / (1 - (B / K) ^ 2) +
      2 * (B / K) ^ 2 * (256 * B' ^ 2) / (1 - (B / K) ^ 2) ^ 2
    have hLχ_χ_d : HasDerivAt (fun χ => pulseLchi fothJ K (1 / K) χ) L_χχ χ_H := by
      have hnum : HasDerivAt (fun χ => pulseField fothJ K (1 / K) χ *
            (16 * pulseH fothJ (K * (1 / K)) * pulseB' (16 * K * (χ - pulseChi0 K))))
          ((16 * B') * (16 * B') + (B / K) * (16 * (16 * K * B''))) χ_H := by
        have h1 := hbχ_d.mul (hB'χ_d.const_mul (16 * pulseH fothJ (K * (1 / K))))
        convert h1 using 1
        rw [hb_eq, hKt1, hH1]; ring
      have hdiv := hnum.div hden_χ_d (by rw [hb_eq]; exact hden_ne)
      convert hdiv using 1
      rw [hb_eq, hKt1, hH1]
      change L_χχ = ((16 * B' * (16 * B') + B / K * (16 * (16 * K * B''))) *
          (1 - (B / K) ^ 2) - B / K * (16 * 1 * B') * (-2 * (B / K) * (16 * B'))) /
          (1 - (B / K) ^ 2) ^ 2
      dsimp only [L_χχ]
      field_simp [hK_ne, hden_ne]
      ring
    have hsinH_pos : 0 < Real.sin χ_H :=
      Real.sin_pos_of_pos_of_lt_pi (lt_trans hchi_ord.1 hχH_gt) (by linarith [hχH_lt, hchi_ord.2.2])
    have hsinH_ne : Real.sin χ_H ≠ 0 := ne_of_gt hsinH_pos
    have hcot_χ_d : HasDerivAt (fun χ => Real.cos χ / Real.sin χ) (-(Real.sin χ_H)⁻¹ ^ 2) χ_H := by
      have h := (Real.hasDerivAt_cos χ_H).div (Real.hasDerivAt_sin χ_H) hsinH_ne
      convert h using 1
      have hpy : Real.sin χ_H ^ 2 + Real.cos χ_H ^ 2 = 1 := Real.sin_sq_add_cos_sq χ_H
      field_simp [hsinH_ne]
      nlinarith
    have hθp_χ_d : HasDerivAt (fun χ => esuThetaPlus fothJ K (1 / K) χ)
        (2 * (L_tχ + L_χχ - (Real.sin χ_H)⁻¹ ^ 2)) χ_H := by
      unfold esuThetaPlus
      have h := ((hLt_χ_d.add hLχ_χ_d).add hcot_χ_d).const_mul 2
      convert h using 1
    have hinward_neg : 2 * (L_tt + L_tχ) - 2 * (L_tχ + L_χχ - (Real.sin χ_H)⁻¹ ^ 2) < 0 := by
      have hneg := pulse_inward_deriv_neg K B B' B'' χ_H hK hB_lower hB_bnds.2.1
        hB_bnds.2.2.1 hB_bnds.2.2.2 (lt_trans hchi0_gt hχH_gt) (lt_trans hχH_lt hchi_ord.2.2)
      dsimp only at hneg
      linarith
    have hL_t_d : HasDerivAt (fun t => pulseL fothJ K t χ_H) (pulseLt fothJ K (1 / K) χ_H) (1 / K) := by
      unfold pulseL
      have h := (hden_t_d.log (by rw [hb_eq]; exact hden_ne)).const_mul (-(1 / 2 : ℝ))
      convert h using 1
      simp only [pulseLt, hb_eq, hKt1, hH'1, B, y_H]
      field_simp [hK_ne, hden_ne]
    have hL_χ_d : HasDerivAt (fun χ => pulseL fothJ K (1 / K) χ) (pulseLchi fothJ K (1 / K) χ_H) χ_H := by
      unfold pulseL
      have h := (hden_χ_d.log (by rw [hb_eq]; exact hden_ne)).const_mul (-(1 / 2 : ℝ))
      convert h using 1
      simp only [pulseLchi, hb_eq, hKt1, hH1, B, B', y_H]
      field_simp [hK_ne, hden_ne]
    exact ⟨χ_H, ⟨hχH_gt, hχH_lt⟩, hL_t_d, hL_χ_d, hθp0, hθm_neg, _, _, hθp_t_d, hθp_χ_d, hinward_neg⟩
  have hglobal_nonghost : ∀ t χ : ℝ, (3 : ℝ) / 4 ≤ 1 - (pulseField fothJ K t χ) ^ 2 :=
    fun t χ => (pulseField_fothJ_global_bound hK t χ).2
  exact ⟨⟨contDiff_two_pulseB, contDiff_two_pulseH fothJ, contDiff_two_pulseField fothJ K,
    contDiff_two_pulseL hK⟩, hodd, hglobal_nonghost, hrevert,
    ⟨hchi_ord.1, hchi_ord.2.1, hchi_ord.2.2, hcenter.1, hcenter.2.1, hcenter.2.2⟩,
    hcollar, hfoth⟩

/-! ============================================================================
### Part C3: Static-Reserve Stress Positivity & All-Time Bound at Large Mass
============================================================================ -/

/-- Theorem 8 (Part C3 — Static-reserve stress positivity, unconditional post-pulse ESU
single-action kinetic discharge, & constructed-pulse perturbed-window action block):
Let `κ > 0`, `C_P ≥ 0`, `ℏ ≥ 0`, and choose mass `M ≥ max 1 (4 * κ * C_P * ℏ)`. Then:
1. `C_P * ℏ * M ^ (-4 : ℝ) * (1 + |Real.log M|) ≤ 1 / (4 * κ * M ^ 2)`;
2. For ANY time-dependent stress `T_other : ℝ → ℝ` that is `2π`-periodic after shutdown `t ≥ t_off`
   (`∀ t ≥ t_off, T_other (t + 2π) = T_other t`) and bounded by
   `C_P * ℏ * M ^ (-4 : ℝ) * (1 + |Real.log M|)` on `[t_init, t_off]` and on one free period
   `[t_off, t_off + 2π]`, the stress obeys `|T_other t| ≤ 1 / (4 * κ * M ^ 2)` and retains strict
   positive coframe kinetic reserve `1 / (2 * κ * M ^ 2) ≤ 3 / (4 * κ * M ^ 2) - T_other t`
   for ALL future time `t ≥ t_init`;
3. Exact post-pulse finite background energy on `S³` of radius `M`:
   `(3 / (κ * M ^ 2)) * (2 * Real.pi ^ 2 * M ^ 3) = 6 * Real.pi ^ 2 * M / κ`;
4. For EVERY future time `t ≥ t_init`, ANY symmetric coframe kinetic block `K_E` satisfying the
   residual-reserve lower bound `(3 / (4 * κ * M ^ 2) - T_other t) * e^{-2t} ∑ (u a)² ≤ uᵀ K_E u`
   automatically obeys coercivity at reserve `1 / (2 * κ * M ^ 2)` via (2), and plugging into
   Theorem 6 yields BOTH the **pointwise-positive** `5 × 5` coercivity floor
   `0 < esuKineticFloor F (1 / (2 * κ * M ^ 2)) t c` (uniform over `n̂ ∈ S³` at each fixed
   `(t, F, c)`, NOT uniform as `t → +∞`) AND strict positive-definiteness of
   `esuKineticMatrix5 F c K_E` on `[t_init, ∞) × S³`;
5. **Unconditional exact post-pulse ESU single-action discharge (ZERO free `(F, W, L)` loss
   premise):** for EVERY `K ≥ 100`, EVERY `t ≥ max t_init (2 / K)`, EVERY `χ : ℝ`, `n̂ ∈ S³`, and
   `c : Fin 4 → ℝ`, the constructed `C²` pulse of Theorem 7 satisfies `pulseField fothJ K t χ = 0`,
   `pulseF fothJ K t χ = 1`, `pulseLt fothJ K t χ = 0`, and `pulseLchi fothJ K t χ = 0`, so the
   pulse-loss one-forms vanish identically (`W = 0, L = 0`), discharging the loss inequality
   unconditionally and yielding `0 < esuKineticFloor`, the pointwise `5 × 5` coercivity bound, and
   strict positive-definiteness of
   `esuKineticMatrix5 (pulseF fothJ K t χ) c (esuActionKE κ M t 0 0 (pulseF fothJ K t χ) (T_other t))`;
6. **Constructed-pulse perturbed-window conditional action block (`|t| < 2 / K`):** for EVERY
   `K ≥ 100`, `t ≥ t_init`, `χ : ℝ`, `n̂ ∈ S³`, and `c, W, L : Fin 4 → ℝ`, the conformal non-ghost
   bound `3 / 4 ≤ pulseF fothJ K t χ` (hence `0 < pulseF fothJ K t χ`) is discharged directly from
   Theorem 7 on the same pulse carrier, and—conditional on the explicit perturbed-window Jordan
   pulse-loss premise
   `(pulseF fothJ K t χ)⁻¹ ∑ (W a)² + (6 / κ) ∑ (L a)² ≤ (1 / (4 * κ * M ^ 2)) * e^{-2t}` (which
   remains an explicit open premise inside the transient window `|t| < 2 / K`)—the explicit action
   block `esuActionKE κ M t W L (pulseF fothJ K t χ) (T_other t)` satisfies (4). -/
theorem realization3_static_reserve_stress_bound_all_time
    (κ C_P ℏ M t_init t_off : ℝ)
    (hκ : 0 < κ) (hCP : 0 ≤ C_P) (hℏ : 0 ≤ ℏ)
    (hM_ge : max 1 (4 * κ * C_P * ℏ) ≤ M)
    (_hinit_le : t_init ≤ t_off)
    (T_other : ℝ → ℝ)
    (hper : ∀ t ≥ t_off, T_other (t + 2 * Real.pi) = T_other t)
    (hpre : ∀ t ∈ Set.Icc t_init t_off,
      |T_other t| ≤ C_P * ℏ * M ^ (-4 : ℝ) * (1 + |Real.log M|))
    (hperiod : ∀ t ∈ Set.Icc t_off (t_off + 2 * Real.pi),
      |T_other t| ≤ C_P * ℏ * M ^ (-4 : ℝ) * (1 + |Real.log M|)) :
    (C_P * ℏ * M ^ (-4 : ℝ) * (1 + |Real.log M|) ≤ 1 / (4 * κ * M ^ 2)) ∧
    (∀ t ≥ t_init,
      |T_other t| ≤ 1 / (4 * κ * M ^ 2) ∧
      1 / (2 * κ * M ^ 2) ≤ 3 / (4 * κ * M ^ 2) - T_other t ∧
      0 < 3 / (4 * κ * M ^ 2) - T_other t) ∧
    ((3 / (κ * M ^ 2)) * (2 * Real.pi ^ 2 * M ^ 3) = 6 * Real.pi ^ 2 * M / κ) ∧
    (∀ (t : ℝ), t_init ≤ t → ∀ (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      ∀ (F : ℝ), 0 < F → ∀ (c : Fin 4 → ℝ) (K_E : Matrix (Fin 4) (Fin 4) ℝ),
        K_Eᵀ = K_E →
        (∀ u : Fin 4 → ℝ,
          (3 / (4 * κ * M ^ 2) - T_other t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) ≤
            dotProduct u (K_E *ᵥ u)) →
        0 < esuKineticFloor F (1 / (2 * κ * M ^ 2)) t c ∧
        (∀ v : Fin 5 → ℝ,
          esuKineticFloor F (1 / (2 * κ * M ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
            dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v)) ∧
        (∀ v : Fin 5 → ℝ, v ≠ 0 → 0 < dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v))) ∧
    (∀ (K : ℝ), 100 ≤ K → ∀ (t : ℝ), max t_init (2 / K) ≤ t →
      ∀ (χ : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) → ∀ (c : Fin 4 → ℝ),
        pulseField fothJ K t χ = 0 ∧
        pulseF fothJ K t χ = 1 ∧
        pulseLt fothJ K t χ = 0 ∧
        pulseLchi fothJ K t χ = 0 ∧
        let K_bg := esuActionKE κ M t 0 0 (pulseF fothJ K t χ) (T_other t)
        0 < esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c ∧
        (∀ v : Fin 5 → ℝ,
          esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
            dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_bg) *ᵥ v)) ∧
        (∀ v : Fin 5 → ℝ, v ≠ 0 →
          0 < dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_bg) *ᵥ v))) ∧
    (∀ (K : ℝ), 100 ≤ K → ∀ (t : ℝ), t_init ≤ t →
      ∀ (χ : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) → ∀ (c W L : Fin 4 → ℝ),
        ((3 : ℝ) / 4 ≤ pulseF fothJ K t χ) ∧
        ((pulseF fothJ K t χ)⁻¹ * (∑ a : Fin 4, (W a) ^ 2) + (6 / κ) * (∑ a : Fin 4, (L a) ^ 2) ≤
            (1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t) →
          let K_act := esuActionKE κ M t W L (pulseF fothJ K t χ) (T_other t)
          0 < esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c ∧
          (∀ v : Fin 5 → ℝ,
            esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
              dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_act) *ᵥ v)) ∧
          (∀ v : Fin 5 → ℝ, v ≠ 0 →
            0 < dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_act) *ᵥ v)))) := by
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM_ge
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hM_thresh : 4 * κ * C_P * ℏ ≤ M := le_trans (le_max_right _ _) hM_ge
  have hlog_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlog_le : 1 + |Real.log M| ≤ M := by
    rw [abs_of_nonneg hlog_nn]
    linarith [Real.log_le_sub_one_of_pos hM_pos]
  have hbound : C_P * ℏ * M ^ (-4 : ℝ) * (1 + |Real.log M|) ≤ 1 / (4 * κ * M ^ 2) := by
    have hpow : M ^ (-4 : ℝ) = (M ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hM_pos),
        Real.rpow_natCast]
    rw [hpow]
    have h1 : C_P * ℏ * (M ^ 4)⁻¹ * (1 + |Real.log M|) ≤ C_P * ℏ * (M ^ 4)⁻¹ * M :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : C_P * ℏ * (M ^ 4)⁻¹ * M = C_P * ℏ / M ^ 3 := by
      field_simp [hM_ne]
    have h3 : C_P * ℏ / M ^ 3 ≤ 1 / (4 * κ * M ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hM_pos]
    linarith
  have hper_nat : ∀ (n : ℕ) (s : ℝ), t_off ≤ s → T_other (s + (n : ℝ) * (2 * Real.pi)) = T_other s := by
    intro n
    induction n with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have hge : t_off ≤ s + (k : ℝ) * (2 * Real.pi) := by
        have : 0 ≤ (k : ℝ) * (2 * Real.pi) := by positivity
        linarith
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper _ hge, ih s hs]
  have hall_time : ∀ t ≥ t_init,
      |T_other t| ≤ 1 / (4 * κ * M ^ 2) ∧
      1 / (2 * κ * M ^ 2) ≤ 3 / (4 * κ * M ^ 2) - T_other t ∧
      0 < 3 / (4 * κ * M ^ 2) - T_other t := by
    intro t ht
    have hT_le : |T_other t| ≤ 1 / (4 * κ * M ^ 2) := by
      by_cases hle : t ≤ t_off
      · exact (hpre t ⟨ht, hle⟩).trans hbound
      · push_neg at hle
        have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        have htd : 0 < t - t_off := sub_pos.mpr hle
        let q : ℝ := (t - t_off) / (2 * Real.pi)
        have hq_nn : 0 ≤ q := div_nonneg (le_of_lt htd) (le_of_lt h2pi)
        let n : ℕ := Nat.floor q
        let s : ℝ := t - (n : ℝ) * (2 * Real.pi)
        have hs_ge : t_off ≤ s := by
          have hn : (n : ℝ) ≤ q := Nat.floor_le hq_nn
          have hmul := mul_le_mul_of_nonneg_right hn (le_of_lt h2pi)
          rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
          dsimp only [s]; linarith
        have hs_le : s ≤ t_off + 2 * Real.pi := by
          have hn : q < (n : ℝ) + 1 := Nat.lt_floor_add_one q
          have hmul := mul_lt_mul_of_pos_right hn h2pi
          rw [div_mul_cancel₀ _ (ne_of_gt h2pi)] at hmul
          dsimp only [s]; linarith
        have ht_eq : t = s + (n : ℝ) * (2 * Real.pi) := by dsimp only [s]; ring
        rw [ht_eq, hper_nat n s hs_ge]
        exact (hperiod s ⟨hs_ge, hs_le⟩).trans hbound
    have hT_hi : T_other t ≤ 1 / (4 * κ * M ^ 2) := (abs_le.mp hT_le).2
    have hres_ge : 1 / (2 * κ * M ^ 2) ≤ 3 / (4 * κ * M ^ 2) - T_other t := by
      have : 3 / (4 * κ * M ^ 2) - 1 / (4 * κ * M ^ 2) = 1 / (2 * κ * M ^ 2) := by
        field_simp [ne_of_gt hκ, hM_ne]; ring
      linarith
    have hres_pos : 0 < 3 / (4 * κ * M ^ 2) - T_other t :=
      lt_of_lt_of_le (by positivity) hres_ge
    exact ⟨hT_le, hres_ge, hres_pos⟩
  have henergy : (3 / (κ * M ^ 2)) * (2 * Real.pi ^ 2 * M ^ 3) = 6 * Real.pi ^ 2 * M / κ := by
    field_simp [ne_of_gt hκ, hM_ne]; ring
  have h5pos : ∀ (t : ℝ), t_init ≤ t → ∀ (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) →
      ∀ (F : ℝ), 0 < F → ∀ (c : Fin 4 → ℝ) (K_E : Matrix (Fin 4) (Fin 4) ℝ),
        K_Eᵀ = K_E →
        (∀ u : Fin 4 → ℝ,
          (3 / (4 * κ * M ^ 2) - T_other t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) ≤
            dotProduct u (K_E *ᵥ u)) →
        0 < esuKineticFloor F (1 / (2 * κ * M ^ 2)) t c ∧
        (∀ v : Fin 5 → ℝ,
          esuKineticFloor F (1 / (2 * κ * M ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
            dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v)) ∧
        (∀ v : Fin 5 → ℝ, v ≠ 0 → 0 < dotProduct v ((esuKineticMatrix5 F c K_E) *ᵥ v)) := by
    intro t ht n hn F hF c K_E hsymm hres_coerc
    have hres_ge : 1 / (2 * κ * M ^ 2) ≤ 3 / (4 * κ * M ^ 2) - T_other t := (hall_time t ht).2.1
    have hcoerc : ∀ u : Fin 4 → ℝ,
        (1 / (2 * κ * M ^ 2)) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) ≤
          dotProduct u (K_E *ᵥ u) := by
      intro u
      have hfac_nn : 0 ≤ Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.sum_nonneg fun a _ => sq_nonneg (u a))
      have hstep : (1 / (2 * κ * M ^ 2)) * (Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2)) ≤
          (3 / (4 * κ * M ^ 2) - T_other t) * (Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2)) :=
        mul_le_mul_of_nonneg_right hres_ge hfac_nn
      calc (1 / (2 * κ * M ^ 2)) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2)
          = (1 / (2 * κ * M ^ 2)) * (Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2)) := by ring
        _ ≤ (3 / (4 * κ * M ^ 2) - T_other t) * (Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2)) := hstep
        _ = (3 / (4 * κ * M ^ 2) - T_other t) * Real.exp (-2 * t) * (∑ a : Fin 4, (u a) ^ 2) := by ring
        _ ≤ dotProduct u (K_E *ᵥ u) := hres_coerc u
    exact (realization3_esu_five_field_kinetic_positivity_and_ward t n hn F (1 / (2 * κ * M ^ 2))
      hF (by positivity) c K_E hsymm hcoerc).2.2.1
  have h5post : ∀ (K : ℝ), 100 ≤ K → ∀ (t : ℝ), max t_init (2 / K) ≤ t →
      ∀ (χ : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) → ∀ (c : Fin 4 → ℝ),
        pulseField fothJ K t χ = 0 ∧
        pulseF fothJ K t χ = 1 ∧
        pulseLt fothJ K t χ = 0 ∧
        pulseLchi fothJ K t χ = 0 ∧
        let K_bg := esuActionKE κ M t 0 0 (pulseF fothJ K t χ) (T_other t)
        0 < esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c ∧
        (∀ v : Fin 5 → ℝ,
          esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
            dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_bg) *ᵥ v)) ∧
        (∀ v : Fin 5 → ℝ, v ≠ 0 →
          0 < dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_bg) *ᵥ v)) := by
    intro K hK t ht χ n hn c
    have ht_init : t_init ≤ t := le_trans (le_max_left _ _) ht
    have ht_post : 2 / K ≤ t := le_trans (le_max_right _ _) ht
    have hK_pos : 0 < K := by linarith
    have ht_abs : 2 / K ≤ |t| := by
      have ht_nn : 0 ≤ t := le_trans (by positivity) ht_post
      rwa [abs_of_nonneg ht_nn]
    have hC2 := realization3_esu_trapping_pulse_and_foth K hK
    have hb0 : pulseField fothJ K t χ = 0 := (hC2.2.2.2.1 t χ ht_abs).1
    have hF1 : pulseF fothJ K t χ = 1 := by simp [pulseF, hb0]
    have hLt0 : pulseLt fothJ K t χ = 0 := by simp [pulseLt, hb0]
    have hLχ0 : pulseLchi fothJ K t χ = 0 := by simp [pulseLchi, hb0]
    have hF_pos : 0 < pulseF fothJ K t χ := by rw [hF1]; norm_num
    have hloss0 : (pulseF fothJ K t χ)⁻¹ * (∑ a : Fin 4, ((0 : Fin 4 → ℝ) a) ^ 2) +
        (6 / κ) * (∑ a : Fin 4, ((0 : Fin 4 → ℝ) a) ^ 2) ≤
        (1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t) := by
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, add_zero]
      positivity
    obtain ⟨hsymm, hcoerc⟩ := esuActionKE_symm_and_coerc hκ hM_pos hF_pos 0 0 hloss0
    exact ⟨hb0, hF1, hLt0, hLχ0,
      h5pos t ht_init n hn (pulseF fothJ K t χ) hF_pos c _ hsymm hcoerc⟩
  have h5act : ∀ (K : ℝ), 100 ≤ K → ∀ (t : ℝ), t_init ≤ t →
      ∀ (χ : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) → ∀ (c W L : Fin 4 → ℝ),
        ((3 : ℝ) / 4 ≤ pulseF fothJ K t χ) ∧
        ((pulseF fothJ K t χ)⁻¹ * (∑ a : Fin 4, (W a) ^ 2) + (6 / κ) * (∑ a : Fin 4, (L a) ^ 2) ≤
            (1 / (4 * κ * M ^ 2)) * Real.exp (-2 * t) →
          let K_act := esuActionKE κ M t W L (pulseF fothJ K t χ) (T_other t)
          0 < esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c ∧
          (∀ v : Fin 5 → ℝ,
            esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
              dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_act) *ᵥ v)) ∧
          (∀ v : Fin 5 → ℝ, v ≠ 0 →
            0 < dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_act) *ᵥ v))) := by
    intro K hK t ht χ n hn c W L
    have hF_ge : (3 : ℝ) / 4 ≤ pulseF fothJ K t χ := (pulseField_fothJ_global_bound hK t χ).2
    have hF_pos : 0 < pulseF fothJ K t χ := by linarith
    refine ⟨hF_ge, fun hloss => ?_⟩
    obtain ⟨hsymm, hcoerc⟩ := esuActionKE_symm_and_coerc hκ hM_pos hF_pos W L hloss
    exact h5pos t ht n hn (pulseF fothJ K t χ) hF_pos c _ hsymm hcoerc
  exact ⟨hbound, hall_time, henergy, h5pos, h5post, h5act⟩

/-! ============================================================================
### Master Return Theorem (M30: `prop:realizations` (i)–(iii), `prop:source`, `thm:bell`)
============================================================================ -/

/-- Theorem 9 (Master Return — Unified Physical Realization Geometry, 6-Wire + Distinct Scratch
Ancilla Protocol, Entangled `(D, Ref)` Preservation, Flag-Gated Completed Bell Event, Dilaton,
Shutdown Guard, Global `C²` Non-Ghost Transient Trapping FOTH, Unconditional Post-Pulse ESU
Single-Action Positivity, & Perturbed-Window Action-Block Scope):
Bundles all eight theorems of Parts A, B, and C into one audited theorem with direct wiring to
`FourDHistoryReadouts`, `ThreePhysicalRealizations`, and `FilteredPortSource`.
*(Honest scope boundaries: continuum QFT / PDE calibrations, continuum CAR/KG algebra
identifications for `hHeld`, the perturbed-window `|t| < 2 / K` Jordan pulse-loss bound inside
`esuActionKE`, and the asymptotically flat normal-flux trapping horizon remain external
written-analysis inputs as documented in the module header.)* -/
theorem physical_realization_geometry_master_return
    -- Part A1 (Schwarzschild proper clock & K10)
    (M v_H T_A v_B τ_proc : ℝ) (hM : 0 < M)
    (hTA0 : 0 ≤ T_A) (hTA : T_A < M / 40)
    (hvB0 : v_H ≤ v_B) (hvB : v_B < v_H + M / 400)
    (hproc0 : 0 ≤ τ_proc) (hproc : τ_proc ≤ M / 100)
    {I : Type*} [Fintype I] [DecidableEq I]
    (ρ_k10 : Density I) (E_k10 : Matrix I I ℂ)
    (hE0 : E_k10.PosSemidef) (hE1 : (1 - E_k10).PosSemidef)
    (e_cap e_impl : ℝ) (hcap : e_cap ≤ 7 / 250) (himpl : e_impl ≤ 33 / 64000)
    (hp_k10 : 1199 / 1620 - e_cap - e_impl < (Matrix.trace (E_k10 * ρ_k10.matrix)).re)
    -- Part A2 (6-wire + distinct scratch ancilla executed protocol & Realization 1 comparison)
    (ρ_F ρ_Anc : Density Qubit)
    (ρ_DR : Density (Qubit × Qubit))
    (ρ_AB : Density (Qubit × Qubit))
    (E_yes : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (hE_le : ((Evaporation.bellDensity Qubit).matrix - E_yes).PosSemidef)
    (e_lead : ℝ) (he_lead : e_lead < 3 / 250)
    (hp_yes : 1199 / 1620 - e_lead ≤ (E_yes * ρ_AB.matrix).trace.re)
    (ρ_bBlock : Density (Qubit × Qubit)) (ρ_bData ρ_bFlag : Density Qubit)
    (ρ_late : Density ((Qubit × Qubit) × Qubit))
    (hB_dist : traceNorm (ρ_bBlock.matrix - bBlock.matrix) ≤ 1 / 256)
    (hData_dist : traceNorm (ρ_bData.matrix - bData.matrix) ≤ 1 / 256)
    (hFlag_dist : traceNorm (ρ_bFlag.matrix - bFlag.matrix) ≤ 1 / 256)
    (hLate_dist : traceNorm (ρ_late.matrix - lateB.matrix) ≤ 1 / 256)
    -- Part B (Global JT chronology & conditional K28 C*-monogamy)
    (p_H : ℝ)
    {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι_M ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (hMR : ∀ X Y, Commute (ι_M X) (ι_R Y))
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜)
    (h𝒟1 : 𝒟 1 = 1) (h𝒟star : ∀ X, 𝒟 (star X) = star (𝒟 X))
    (h𝒟M : ∀ X Y, Commute (ι_M X) (𝒟 Y)) (h𝒟R : ∀ X Y, Commute (ι_R X) (𝒟 Y))
    (h𝒟_cp4 : ∀ (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ),
      Y.PosSemidef →
      ∀ (v : Qubit × Qubit → 𝒜),
        0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          star (v p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * v q)
    (e_prep e_trans e_track e_fail : ℝ)
    (he_budget : e_prep + e_trans + e_track + e_fail ≤ 1 / 64000)
    (hHeld : 1 - (e_prep + e_trans + e_track + e_fail) ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R)
    -- Part C (ESU pulse scale & large-mass static reserve)
    (K κ C_P ℏ M_esu t_init t_off : ℝ)
    (hK : 100 ≤ K) (hκ : 0 < κ) (hCP : 0 ≤ C_P) (hℏ : 0 ≤ ℏ)
    (hMesu : max 1 (4 * κ * C_P * ℏ) ≤ M_esu) (hinit_le : t_init ≤ t_off)
    (T_other : ℝ → ℝ)
    (hper : ∀ t ≥ t_off, T_other (t + 2 * Real.pi) = T_other t)
    (hpre : ∀ t ∈ Set.Icc t_init t_off,
      |T_other t| ≤ C_P * ℏ * M_esu ^ (-4 : ℝ) * (1 + |Real.log M_esu|))
    (hperiod : ∀ t ∈ Set.Icc t_off (t_off + 2 * Real.pi),
      |T_other t| ≤ C_P * ℏ * M_esu ^ (-4 : ℝ) * (1 + |Real.log M_esu|)) :
    let preExecAny := execSixWireWord realization1PreCheckWord (sixWireInitState ρ_F ρ_DR ρ_Anc)
    let fullExecAny := execSixWireWord realization1ProtocolWord (sixWireInitState ρ_F ρ_DR ρ_Anc)
    let preExecBell := execSixWireWord realization1PreCheckWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)
    let fullExecBell := execSixWireWord realization1ProtocolWord
      (sixWireInitState ρ_F (Evaporation.bellDensity Qubit) ρ_Anc)
    let prePort6 := (preExecBell.density.reindex sixWirePortsChart).marginalRight
    let fullPort6 := (fullExecBell.density.reindex sixWirePortsChart).marginalRight
    -- Part A return: `< 0.21M` proper-time integral + K10 + 6-wire+ancilla protocol + entangled `(D, Ref)` preservation + pre-check vs step-14 + flag-gated Bell + K26/K27/K29/K30
    ((∃ τ_complete : ℝ, 0 ≤ τ_complete ∧ τ_complete < (21 / 100 : ℝ) * M ∧
        (∫ u in (0 : ℝ)..τ_complete,
          Real.sqrt (-efMetric11 M (efGeodesic M v_H u).2
            (efGeodesicDeriv M u) (efGeodesicDeriv M u))) = τ_complete ∧
        (7 / 10 : ℝ) < k10BellYesFloor ∧
        k10BellYesFloor < (Matrix.trace (E_k10 * ρ_k10.matrix)).re ∧
        (Matrix.trace (E_k10 * ρ_k10.matrix)).re ≤ 1) ∧
      (Fintype.card (Fin 6) = 6 ∧ realization1Protocol.formationQubits = 1 ∧
        realization1Protocol.word.count SixWireOp.freshAncillaReset ≤ 1 ∧
        realization1Protocol.word.length ≤ 16 ∧
        ((preExecAny.density.reindex sixWireDRChart).marginalRight = ρ_DR ∧
          (fullExecAny.density.reindex sixWireDRChart).marginalRight = ρ_DR) ∧
        prePort6 = sixWireComparisonDensity (qubitDephaseZ ρ_F) ∧
        (((prePort6.reindex sixWireABChart).marginalRight.matrix (0, 0) (0, 0)).re = 72 / 81 ∧
          ((fullPort6.reindex sixWireABChart).marginalRight.matrix (0, 0) (0, 0)).re = 40 / 81) ∧
        (sixWireFlagGatedBellYes.PosSemidef ∧ (1 - sixWireFlagGatedBellYes).PosSemidef) ∧
        (Matrix.trace (sixWireFlagGatedBellYes * prePort6.matrix)).re = 64 / 81 ∧
        ((∑ r : Qubit × Qubit,
          (Matrix.trace (sixWireParityCheckBranch ((0, 0), r) (sixWireFailedFlagBellDensity ρ_F))).re = 1) ∧
          (Matrix.trace (sixWireFlagGatedBellYes * (sixWireFailedFlagBellDensity ρ_F).matrix)).re = 0) ∧
        purity ((prePort6.reindex sixWireEarlyBChart).marginalRight) = 5249 / 6561 ∧
        purity ((prePort6.reindex sixWireLateBChart).marginalRight) = 5249 / 13122 ∧
        (7 : ℝ) / 10 < bellOverlap ρ_AB ∧ (2 : ℝ) / 3 < purity ρ_bBlock ∧ purity ρ_late < 15 / 32)) ∧
    -- Part B return: JT interior dilaton positivity + `34/25`/`69/50` chronology + conditional K28 monogamy
    ((∀ (A_0 φ_0 σ τ : ℝ), 0 < A_0 → 0 ≤ φ_0 →
        σ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) → 0 < jtExplicitDilaton A_0 φ_0 σ τ) ∧
      ((34 : ℝ) / 25 < 69 / 50 ∧ (69 : ℝ) / 50 + 547 / 6050 < jtTauF) ∧
      (∀ q ∈ Set.Icc (p_H + 5 * M) (p_H + (51 / 10 : ℝ) * M),
        (3 : ℝ) / 50 < jtSigmaCut (69 / 50) p_H M q ∧
        (7 : ℝ) / 150 < Real.pi / 2 - jtPNull (69 / 50) p_H M q) ∧
      63999 / 64000 ≤ cstarHeldMemoryBellOverlap ω ι_M ι_R ∧
      cstarDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000) ∧
    -- Part C return: global C² non-ghost pulse + standalone ESU FOTH + post-pulse reversion + all-time static reserve + unconditional post-pulse action-block PD + conditional perturbed-window action-block PD
    ((ContDiff ℝ 2 pulseB ∧ ContDiff ℝ 2 (pulseH fothJ) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseField fothJ K p.1 p.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ => pulseL fothJ K p.1 p.2)) ∧
      (∀ t χ : ℝ, (3 : ℝ) / 4 ≤ pulseF fothJ K t χ) ∧
      (∃ χ_H ∈ Set.Ioo (pulseChi0 K) (pulseChiOut K),
        esuThetaPlus fothJ K (1 / K) χ_H = 0 ∧
        esuThetaMinus fothJ K (1 / K) χ_H < 0 ∧
        ∃ dθ_t dθ_χ : ℝ,
          HasDerivAt (fun t => esuThetaPlus fothJ K t χ_H) dθ_t (1 / K) ∧
          HasDerivAt (fun χ => esuThetaPlus fothJ K (1 / K) χ) dθ_χ χ_H ∧
          dθ_t - dθ_χ < 0) ∧
      (∀ t χ : ℝ, 2 / K ≤ |t| → pulseField fothJ K t χ = 0 ∧ pulseL fothJ K t χ = 0) ∧
      (∀ t ≥ t_init, 1 / (2 * κ * M_esu ^ 2) ≤ 3 / (4 * κ * M_esu ^ 2) - T_other t) ∧
      (∀ (t : ℝ), max t_init (2 / K) ≤ t →
        ∀ (χ : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) → ∀ (c : Fin 4 → ℝ),
          pulseField fothJ K t χ = 0 ∧ pulseF fothJ K t χ = 1 ∧
          let K_bg := esuActionKE κ M_esu t 0 0 (pulseF fothJ K t χ) (T_other t)
          0 < esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M_esu ^ 2)) t c ∧
          (∀ v : Fin 5 → ℝ,
            esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M_esu ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
              dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_bg) *ᵥ v)) ∧
          (∀ v : Fin 5 → ℝ, v ≠ 0 →
            0 < dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_bg) *ᵥ v))) ∧
      (∀ (t : ℝ), t_init ≤ t →
        ∀ (χ : ℝ) (n : Fin 4 → ℝ), (∑ i : Fin 4, (n i) ^ 2 = 1) → ∀ (c W L : Fin 4 → ℝ),
          (pulseF fothJ K t χ)⁻¹ * (∑ a : Fin 4, (W a) ^ 2) + (6 / κ) * (∑ a : Fin 4, (L a) ^ 2) ≤
            (1 / (4 * κ * M_esu ^ 2)) * Real.exp (-2 * t) →
          let K_act := esuActionKE κ M_esu t W L (pulseF fothJ K t χ) (T_other t)
          0 < esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M_esu ^ 2)) t c ∧
          (∀ v : Fin 5 → ℝ,
            esuKineticFloor (pulseF fothJ K t χ) (1 / (2 * κ * M_esu ^ 2)) t c * (∑ i : Fin 5, (v i) ^ 2) ≤
              dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_act) *ᵥ v)) ∧
          (∀ v : Fin 5 → ℝ, v ≠ 0 →
            0 < dotProduct v ((esuKineticMatrix5 (pulseF fothJ K t χ) c K_act) *ᵥ v)))) := by
  dsimp only
  have hA1 := realization1_schwarzschild_proper_clock_and_k10 M v_H T_A v_B τ_proc hM
    hTA0 hTA hvB0 hvB hproc0 hproc ρ_k10 E_k10 hE0 hE1 e_cap e_impl hcap himpl hp_k10
  obtain ⟨τ_A, τ_B, _, _, _, _, _, _, hcomp_nn, hcomp_lt, hint, _, hk10_710_fl, hk10_fl_lt, _,
    hk10_le1, _⟩ := hA1.2.2
  have hA2 := realization1_six_wire_protocol_and_comparison_return ρ_F ρ_Anc ρ_DR ρ_AB E_yes hE_le
    e_lead he_lead hp_yes ρ_bBlock ρ_bData ρ_bFlag ρ_late hB_dist hData_dist hFlag_dist hLate_dist
  dsimp only at hA2
  have hB1 := realization2_jt_strip_green_and_dilaton_positivity
  have hB3 := realization2_jt_strip_chronology_and_monogamy M p_H hM ω hω ι_M ι_R hMR 𝒟
    h𝒟1 h𝒟star h𝒟M h𝒟R h𝒟_cp4 e_prep e_trans e_track e_fail he_budget hHeld
  have hC2 := realization3_esu_trapping_pulse_and_foth K hK
  have hC3 := realization3_static_reserve_stress_bound_all_time κ C_P ℏ M_esu t_init t_off
    hκ hCP hℏ hMesu hinit_le T_other hper hpre hperiod
  refine ⟨⟨⟨max τ_A τ_B + τ_proc, hcomp_nn, hcomp_lt, hint, hk10_710_fl, hk10_fl_lt, hk10_le1⟩,
      ⟨hA2.1.1, hA2.1.2.1, hA2.1.2.2.1, hA2.1.2.2.2.1,
       hA2.1.2.2.2.2.2.2.2.2.2.2.2.1,
       hA2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hA2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hA2.2.2.2.2.2.2.2.2.2.2.1,
       hA2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hA2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
       hA2.2.2.1.2.1, hA2.2.2.1.2.2.2.2.2, hA2.2.2.2.1, hA2.2.2.2.2.1,
       hA2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨fun A_0 φ_0 σ τ hA hφ hσ => (hB1.2.2.2.2.2.1 A_0 φ_0 σ τ hA hφ hσ).1,
      ⟨hB3.1.1, hB3.2.2.1⟩,
      fun q hq => ⟨lt_trans (hB3.2.1 q hq).1 (hB3.2.1 q hq).2.1, (hB3.2.1 q hq).2.2.2.2.2⟩,
      hB3.2.2.2.1, hB3.2.2.2.2⟩,
    ⟨hC2.1, hC2.2.2.1,
      let ⟨χ_H, hmem, _, _, h0, hm, hd⟩ := hC2.2.2.2.2.2.2; ⟨χ_H, hmem, h0, hm, hd⟩,
      fun t χ ht => ⟨(hC2.2.2.2.1 t χ ht).1, (hC2.2.2.2.1 t χ ht).2.1⟩,
      fun t ht => (hC3.2.1 t ht).2.1,
      fun t ht χ n hn c =>
        let h := hC3.2.2.2.2.1 K hK t ht χ n hn c
        ⟨h.1, h.2.1, h.2.2.2.2⟩,
      fun t ht χ n hn c W L hloss => (hC3.2.2.2.2.2 K hK t ht χ n hn c W L).2 hloss⟩⟩

#print axioms realization1_schwarzschild_proper_clock_and_k10
#print axioms realization1_six_wire_protocol_and_comparison_return
#print axioms realization2_jt_strip_green_and_dilaton_positivity
#print axioms realization2_jt_permanent_shutdown_guard
#print axioms realization2_jt_strip_chronology_and_monogamy
#print axioms realization3_esu_five_field_kinetic_positivity_and_ward
#print axioms realization3_esu_trapping_pulse_and_foth
#print axioms realization3_static_reserve_stress_bound_all_time
#print axioms physical_realization_geometry_master_return

end SixBirdsBH.Closure.Smoothness.PhysicalRealizationGeometry


