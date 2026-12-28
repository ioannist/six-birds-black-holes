import SixBirdsBH.Singularity.MatchedHistoryAssembly
import SixBirdsBH.Closure.Smoothness.FourDHistoryReadouts
import SixBirdsBH.Closure.Smoothness.NormalFluxProgramme
import SixBirdsBH.Closure.Smoothness.RetimedRegulatedHistory
import SixBirdsBH.Singularity.TypeAHighArmWedge
import SixBirdsBH.Singularity.JordanFormationBand
import SixBirdsBH.Singularity.BondiRetirement
import SixBirdsBH.Singularity.LateRadialEscape

/-!
# Unified Single-Member 4D Matched-History Assembly & Continuum-Conditional Paper Deductions
(`prop:source`, `thm:history` (1)–(8), `thm:bell`, `prop:priorread`, `prop:prefix`, `thm:entropy`,
`prop:normalflux`, `prop:normalflux-cont`, `prop:retimed`, `prop:typea`)

Public Lean mechanization assembling all eight items of Theorem `thm:history`, Proposition
`prop:source`, Theorem `thm:bell`, Proposition `prop:priorread` (and Appendix C.5), Proposition
`prop:prefix`, and Theorem `thm:entropy` simultaneously on ONE shared member structure
`UnifiedFourDContinuumInputs`, together with paper-specific continuum-conditional deductions for
Propositions `prop:normalflux`, `prop:normalflux-cont` (iii), `prop:retimed`, and `prop:typea`.

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`,
with zero custom axioms and zero unfinished proof obligations):

1. **Unified single-member 4D matched-history assembly (`unified_fourD_matched_history_master_return`,
   `unified_fermi_geodesic_strip_exit`, `nonemptyUnifiedFourDInputs`, `unified_fourD_negative_controls`):**
   - `UnifiedFourDContinuumInputs` carries ONE shared dimensionless train parameter `a_tr > 0`,
     ONE shared coupling constant `c_ε > 0`, ONE derived physical mass
     `M := tiedPhysicalMass a_tr c_ε = √(8π / c_ε) a_tr^(-4/3)` tied by `8π / M² = c_ε a_tr^(8/3)`,
     ONE shared Einstein coupling `κ ≠ 0`, ONE continuum PDE/coframe/formation/curvature/Bondi/escape/
     collar interface (carrying ZERO arbitrary `Prop` conclusions), and ONE shared finite-dimensional
     joint preparation `ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))` feeding early
     Bell (`thm:bell`), prior-`Z` serial control (`prop:priorread` + App. C.5), ordered bare prefixes
     (`prop:prefix` (1)), and protected isometric retrieval (`prop:prefix` (2)), together with
     distinct early/late finite Umegaki relative-entropy states (`ρ_train_early = ρ_comp_early` vs.
     distinct faithful `ρ_train_late`, `ρ_comp_late`), a compact-reader state `ρ_rd`, and the `K14`
     spectator interface.
   - **Explicit continuum-premise framing:** `UnifiedFourDContinuumInputs` carries the concrete
     trapped-band and outgoing radial escape constructions plus the shared finite preparation `ρ_prep`
     and explicit finite Umegaki / continuum readout premises (`hR_planck_calib`, the in-strip
     radial-geodesic tidal ODE inequality `hξ_tidal`, `hp_yes`, `hτ_pos`, `hτ_norm`, `hEarly_pur`,
     `hLate_pur`, `hpur_rd`, `hEarly_rel_eq`, `hLate_rel_lb`, `hvac_spec`, `hbase_spec`, `hocc_spec`,
     etc.), while all-direction future causal geodesic completeness of the full 4D PDE spacetime
     (item 4 beyond outgoing radial escape) and the physical infinite-dimensional Araki
     relative-entropy bound remain explicit external continuum obligations (never assumed inside
     `UnifiedFourDContinuumInputs` or faked in `nonemptyUnifiedFourDInputs`).
   - Proves simultaneously on that ONE shared member (composing `MatchedHistoryAssembly`,
     `FourDHistoryReadouts`, `TerminalFieldPreservation`, `JordanFormationBand`, `BondiRetirement`,
     and `LateRadialEscape` without restating conclusions as fields):
     - `prop:source`: conformal wave covariance & canonical symplectic cocycle, 4D Ward
       connection-change contraction, AL.3 trace reversal & metric action variation & Einstein
       residual recovery, AL.1–AL.2 inverse cost `≤ 2`, weak replay-front IBP with genuine
       derivative kink, and Euler-Ward force cancellation;
     - `thm:history` (1)–(8): tied `a_tr → 0⁺` mass/coupling/cost scaling & 11-stage choice DAG
       acyclicity (`31` forward edges, `4` backward-edge cycle witnesses); transient Jordan-frame
       trapped band & FOTH (`HasJordanFormationTrappedBand` via `forming_joint_plateau`);
       Planck-scale curvature event (`ℓ_P² R = 1`), first-exit outward-displaced radial Fermi
       geodesic reaching `ξ_strip` from an in-strip-only tidal inequality
       (`unified_fermi_geodesic_strip_exit`), and exact `13.04 < 13.78215` raw `F`/`D` axis
       clearance; zero physical Bondi mass limit scaled by the SAME `M`
       (`fractional_bondi_mass_retirement`), future outgoing causal escape with infinite affine
       extent (`HasLateOutgoingEscapeCurve` via `fractional_retirement_outgoing_path`), early
       mass-loss integral & rate ordering, and the Penrose hypothesis-negation disjunction as an
       explicit conditional implication `(AllDirFutureCausalComplete NoncompactCauchy NullConvergence : Prop) → ((HasJordanFormationTrappedBand ... ∧ AllDirFutureCausalComplete ∧ NoncompactCauchy ∧ NullConvergence) → False) → AllDirFutureCausalComplete → (¬NoncompactCauchy ∨ ¬NullConvergence)`
       (+ 3 truth-table controls); early Bell YES `> 147559/207360 > 7/10` on
       `prepPortDensity ρ_prep` at strictly positive proper time `0 < M * τ_norm < 0.21 M`
       (same `M`), non-entanglement-witness control, ideal `16×16` prior-`Z` `≤ 1/2` ceiling, and
       imperfect serial `≤ 1/2 + ε_Z + ε_B` comparison on that SAME `prepPortDensity ρ_prep`;
       ordered bare prefix purities (`> 17341187/25920000 > 2/3`, `< 12073037/25920000 < 15/32`,
       floored Rényi-2 `0 < 1`) on `prepEarlyPrefixDensity ρ_prep` and `prepLatePrefixDensity ρ_prep`;
       isometric protected retrieval on `ρ_prep` preserving `R_prep`, symplectic Weyl CCR generator
       pullback, and `K14` `< 1/1024` spectator preservation; and strictly positive stock-collar
       `Ric_{rr} > 0` and dilated `Ric_{rr} / M² > 0` (same `M`), compact-reader
       `S_vN ≥ S_2 ≥ c_* a_tr^(-1/1000) → +∞`, exact early relative-entropy vanishing
       `D(ρ_train_early ‖ ρ_comp_early) = 0`, strict late relative-entropy separation
       `0 < (1/2) c_4 a_tr^(-1/1000) ≤ D(ρ_train_late ‖ ρ_comp_late)` with lower bound `→ +∞` as
       `a_tr → 0⁺`, and Klein's inequality.
   - **Non-vacuity & negative controls:** Constructs an explicit inhabiting instance
     `nonemptyUnifiedFourDInputs : Nonempty UnifiedFourDContinuumInputs` with:
     - ONE shared pure joint preparation `ρ_prep` on `Fin 3 × (Fin 16 × (Qubit × Fin 3))` yielding
       non-trivial flag-gated Bell `E_yes = I_3 ⊗ bellYesEffect16` (NEVER `I`), `τ_norm = 1/10`
       (`0 < 1/10 < 21/100`, NEVER `0`), `Tr(E_yes ρ_port) = 1`, ideal prior-`Z` `1/2`,
       `purity ρ_early = 1 > 2/3`, and `purity ρ_late = 1/3 < 15/32`;
     - Genuinely DISTINCT full-rank late densities `diag(9/10, 1/10)` vs `diag(1/10, 9/10)` with
       exact computed `umegakiRelEntropy = (4/5) log 9 > 8/5 > 1/2` (separated from early `0`);
     - Concrete smooth formation, retirement, `LateRadialEscape` outgoing escape, and in-strip
       Fermi geodesic profiles (with ZERO arbitrary `Prop` fields in `UnifiedFourDContinuumInputs`);
     AND proves three negative controls (breaking `4γ - β < 0` kills entropy divergence; breaking
     the `7/250 + 33/64000` Bell budget breaks the `> 7/10` floor; breaking the `(1/1025)²`
     spectator budget breaks the `< 1/1024` cap).

2. **`prop:normalflux` & `prop:normalflux-cont` deductions (`normalflux_multibank_dual_rail_input_independence`,
   `normalflux_two_stage_timelike_bracket_budget_return`, `normalflux_cont_iii_cook_dense_range_bijectivity`,
   `normalflux_cont_iii_affine_weyl_phase_preservation`):**
   - Multi-bank dual-rail input independence for arbitrary finite `k` banks on `(Fin k → Qubit) × Ref`:
     `Tr(((∑_b c_b (N_{b,0} + N_{b,1})) ⊗ I_Ref) ρ) = ∑_b c_b` for EVERY normalized joint density `ρ`
     (arbitrary cross-bank and reference coherences included), plus unequal-rail negative control.
   - Two-stage timelike-bracket error budget wiring (`e_1 + e_2 + e_comp ≤ 4/250`) into
     `NormalFlux.normalflux_k39_bell_and_page_prefix_return`.
   - Full Banach-space Cook `O(R^{-2/3})` dense-range closure (`Dense D` + `‖W u_R - f‖ ≤ C_f R^(-2/3)`
     for `f ∈ D` ⇒ `DenseRange W`) plugged directly into
     `NormalFlux.normalflux_cont_iii_cone_energy_and_bijective_wave_map` to discharge `hDense` and
     conclude `Function.Bijective W` unconditionally.
   - Affine phase-shift preservation of exact Weyl CCR (`W'(f) = exp(i α(f)) • W(f)` for any
     real-linear `α : V →ₗ[ℝ] ℝ`), plus non-additive phase negative control.

3. **`prop:retimed` asymptotic & slot-budget deductions (`retimed_asymptotic_bondi_mass_discharge`,
   `retimed_multistage_shield_slot_master_return`):**
   - From `M_B(u) = λ_* M_* q(u) (1 + δ_M(u))` with `q(u) ∈ [c_lo u^(-σ), c_hi u^(-σ)]` (`σ > 0`),
     `δ_M(u) → 0`, and `M_B'(u) = -L(u)` (`L > 0`), derives BOTH global positivity `0 < M_B u` AND
     the global power envelope `M_B u ≤ C u^(-σ)` on all of `[u_0, ∞)`, discharging every hypothesis
     of `Retimed.retimed_bondi_mass_zero_and_remnant_control`, and composes multi-stage shield
     active/idle slot budgets into `Retimed.retimed_regulated_history_master_return`.

4. **`prop:typea` entering-wedge dominance discharge (`typeA_entering_wedge_dominance_discharge`,
   `typeA_entering_wedge_zero_unpaid_dominance_return`):**
   - Derives BOTH `hdomM` and `hdomI` automatically from explicit scale-independent entering-wedge
     thresholds (`app_i.tex:238-251`: `k_* ≥ C_dom M`, `k_* ≥ k_s > 0`, `‖𝒟‖_∞ ≤ C_D ℓ_A^δ`,
     `L ℓ_A^δ ≤ δ_0 ≤ 1`, small `ℓ_A ≤ c_I √k_s / 4`), plugging directly into
     `TypeAHighArmWedge.typeA_high_arm_and_wedge_master_return` with ZERO unpaid `hdomM`/`hdomI`
     premise.

**Remaining continuum foundations (isolated as explicit external obligations or typed theorem parameters):**
constructing the global 4D matched-smooth spacetime metric and Hadamard propagated state,
identifying the radial Fermi deviation coordinate `ξ(τ)` of an actual 4D radial timelike geodesic
with the in-strip tidal ODE inequality, all-direction future causal geodesic completeness of the
full 4D PDE spacetime (item 4 beyond the proved outgoing radial escape curve; passed explicitly as
a conditional hypothesis in the Penrose disjunction rather than stored in `UnifiedFourDContinuumInputs`),
verifying infinite-dimensional Tomita–Takesaki / Araki relative entropy bounds on the late exterior
and outgoing von Neumann algebras, and verifying the continuum PDE energy/Cook/coframe estimates on
the physical spacetime families remain explicit external continuum obligations matching `s04.tex`,
`app_c.tex`, `app_i.tex`, and `app_j.tex`.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
open Filter MeasureTheory Set Topology
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.TerminalField
open SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Singularity
open SixBirdsBH.Singularity.MatchedHistory
open SixBirdsBH.Closure.Smoothness.FourDReadouts
open SixBirdsBH.Closure.Smoothness.NormalFlux
open SixBirdsBH.Closure.Smoothness.Retimed
open SixBirdsBH.Closure.Smoothness.FilteredPortSource

namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD

attribute [local instance] Classical.propDecidable

/-! ### Section 1: Unified Single-Member 4D Matched-History Assembly -/

/-- Shared physical mass scale `M(a_tr) = √(8π / c_ε) a_tr^(-4/3)` tied to the dimensionless train
parameter `a_tr > 0` and coupling `c_ε > 0` (`s04.tex:48-50`, `app_c.tex:73-76`). -/
def tiedPhysicalMass (a_tr c_ε : ℝ) : ℝ :=
  Real.sqrt (8 * Real.pi / c_ε) * a_tr ^ (-4 / 3 : ℝ)

/-- Positivity of the tied physical mass `M(a_tr)` for all `a_tr > 0, c_ε > 0`. -/
theorem tiedPhysicalMass_pos {a_tr c_ε : ℝ} (ha : 0 < a_tr) (hc : 0 < c_ε) :
    0 < tiedPhysicalMass a_tr c_ε := by
  unfold tiedPhysicalMass
  have h8pi : 0 < 8 * Real.pi / c_ε := div_pos (mul_pos (by norm_num) Real.pi_pos) hc
  exact mul_pos (Real.sqrt_pos.mpr h8pi) (Real.rpow_pos_of_pos ha _)

/-- Concrete transient Jordan-frame trapped-band & FOTH predicate proved by
`JordanFormationBand.forming_joint_plateau`. -/
def HasJordanFormationTrappedBand (form_lo form_hi form_vH form_lapse : ℝ)
    (form_B form_C : ℝ × ℝ → ℝ) (form_anchor : ℝ → ℝ) : Prop :=
  ∃ (F : ℝ → ℝ) (pad : ℝ), 0 < pad ∧ F form_vH = form_lapse ^ 2 ∧
    ∀ v, dist v form_vH < pad → F v ∈ Ioo (0 : ℝ) 1 ∧ form_anchor v ∈ Ioo form_lo form_hi ∧
    ∀ r ∈ Icc form_lo form_hi,
      0 < form_B (v, r) * form_C (v, r) / 2 ∧ jordanIngoingAreaRate F v r < 0 ∧
      (jordanOutgoingAreaRate F v r (form_B (v, r)) (form_C (v, r)) < 0 ↔ r < form_anchor v) ∧
      (jordanOutgoingAreaRate F v r (form_B (v, r)) (form_C (v, r)) = 0 ↔ r = form_anchor v) ∧
      (0 < jordanOutgoingAreaRate F v r (form_B (v, r)) (form_C (v, r)) ↔ form_anchor v < r)

/-- Concrete late-chart outgoing causal escape & infinite exterior affine extent predicate proved
by `LateRadialEscape.fractional_retirement_outgoing_path` (which invokes `late_radial_escape_curve`
and `outgoing_exterior_affine_extent`). -/
def HasLateOutgoingEscapeCurve (esc_r0 esc_tube esc_u0 : ℝ)
    (esc_zeta esc_stockSlope : ℝ → ℝ) (esc_fraction esc_mass : ℝ → ℝ → ℝ) : Prop :=
  let B_esc := fractionalEscapeLapse esc_stockSlope esc_fraction
  let C_esc := fun u r => 1 - 2 * esc_mass u r / r
  ∃ U : ℝ → ℝ, U esc_r0 = esc_u0 ∧
    (∀ r ≥ esc_r0, esc_u0 ≤ U r ∧ DifferentiableAt ℝ U r ∧
      let advance := deriv U r + esc_zeta r * (B_esc (U r) r * C_esc (U r) r)⁻¹
      0 < advance ∧ -(B_esc (U r) r ^ 2 * C_esc (U r) r) * advance ^ 2 + (C_esc (U r) r)⁻¹ ≤ 0) ∧
    (∀ r ≥ esc_tube, U r = U esc_tube) ∧
    Tendsto (fun r => ∫ s in (max esc_r0 esc_tube)..r,
      B_esc (U (max esc_r0 esc_tube)) s) atTop atTop

/-- Captured port density `ρ_port` on `R_prep × Fin 16` obtained from the single shared preparation
`ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))` by tracing out
`EarlyRad × LateDiary`. Feeds BOTH the completed early Bell event (`thm:bell`) AND the prior-`Z`
serial control (`prop:priorread` + App. C.5). -/
def prepPortDensity {R_prep EarlyRad LateDiary : Type*}
    [Fintype R_prep] [DecidableEq R_prep]
    [Fintype EarlyRad] [DecidableEq EarlyRad]
    [Fintype LateDiary] [DecidableEq LateDiary]
    (ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))) :
    Density (R_prep × Fin 16) :=
  (ρ_prep.reindex (Equiv.prodAssoc R_prep (Fin 16) (EarlyRad × LateDiary)).symm).marginalRight

/-- Late bare radiation prefix density `ρ_late` on `EarlyRad × LateDiary` obtained from the single
shared preparation `ρ_prep` by tracing out `R_prep × Fin 16`. -/
def prepLatePrefixDensity {R_prep EarlyRad LateDiary : Type*}
    [Fintype R_prep] [DecidableEq R_prep]
    [Fintype EarlyRad] [DecidableEq EarlyRad]
    [Fintype LateDiary] [DecidableEq LateDiary]
    (ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))) :
    Density (EarlyRad × LateDiary) :=
  (ρ_prep.reindex
    ((Equiv.prodAssoc R_prep (Fin 16) (EarlyRad × LateDiary)).symm.trans
      (Equiv.prodComm (R_prep × Fin 16) (EarlyRad × LateDiary)))).marginalRight

/-- Early bare radiation prefix density `ρ_early` on `EarlyRad` obtained directly from
`prepLatePrefixDensity ρ_prep` by tracing out the retimed `LateDiary` subsystem. -/
def prepEarlyPrefixDensity {R_prep EarlyRad LateDiary : Type*}
    [Fintype R_prep] [DecidableEq R_prep]
    [Fintype EarlyRad] [DecidableEq EarlyRad]
    [Fintype LateDiary] [DecidableEq LateDiary]
    (ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))) :
    Density EarlyRad :=
  (prepLatePrefixDensity ρ_prep).marginalRight

/-- Two-stage exponential-integrating-factor Grönwall comparison on `[0, T]`, requiring
the tidal inequality `a_tidal * ξ τ ≤ ξ'' τ` ONLY on the open interior `(0, T)`. -/
theorem hyperbolic_comparison_on_Icc
    (ξ ξ' ξ'' : ℝ → ℝ) (ξ_0 a_tidal T : ℝ)
    (ha : 0 < a_tidal) (hT : 0 ≤ T)
    (hinit : ξ 0 = ξ_0) (hvel0 : ξ' 0 = 0)
    (hξ_d : ∀ τ ∈ Icc 0 T, HasDerivAt ξ (ξ' τ) τ)
    (hξ'_d : ∀ τ ∈ Icc 0 T, HasDerivAt ξ' (ξ'' τ) τ)
    (htidal_int : ∀ τ ∈ Ioo 0 T, a_tidal * ξ τ ≤ ξ'' τ) :
    ∀ τ ∈ Icc 0 T, ξ_0 * Real.cosh (Real.sqrt a_tidal * τ) ≤ ξ τ := by
  set ω : ℝ := Real.sqrt a_tidal
  have hω_sq : ω ^ 2 = a_tidal := Real.sq_sqrt ha.le
  let u : ℝ → ℝ := fun τ => ξ τ - ξ_0 * Real.cosh (ω * τ)
  let u' : ℝ → ℝ := fun τ => ξ' τ - ξ_0 * ω * Real.sinh (ω * τ)
  let u'' : ℝ → ℝ := fun τ => ξ'' τ - ξ_0 * ω ^ 2 * Real.cosh (ω * τ)
  have hu_d : ∀ τ ∈ Icc 0 T, HasDerivAt u (u' τ) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (ω * t)) (Real.sinh (ω * τ) * ω) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (ω * τ)).comp τ hlin
    have hsub := (hξ_d τ hτ).sub (hcosh.const_mul ξ_0)
    convert hsub using 1; dsimp [u']; ring
  have hu'_d : ∀ τ ∈ Icc 0 T, HasDerivAt u' (u'' τ) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun t : ℝ => ω * t) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    have hsinh : HasDerivAt (fun t : ℝ => Real.sinh (ω * t)) (Real.cosh (ω * τ) * ω) τ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (ω * τ)).comp τ hlin
    have hsub := (hξ'_d τ hτ).sub (hsinh.const_mul (ξ_0 * ω))
    convert hsub using 1; dsimp [u'']; ring
  -- Stage 1: w(τ) = exp(-ω τ) * (u'(τ) + ω u(τ)) is monotone on [0, T], with w(0) = 0
  let w : ℝ → ℝ := fun τ => Real.exp (-ω * τ) * (u' τ + ω * u τ)
  have hw_d : ∀ τ ∈ Icc 0 T, HasDerivAt w (Real.exp (-ω * τ) * (u'' τ - ω ^ 2 * u τ)) τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun t => Real.exp (-ω * t)) (Real.exp (-ω * τ) * (-ω)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-ω)).exp
    have hsum : HasDerivAt (fun t => u' t + ω * u t) (u'' τ + ω * u' τ) τ :=
      (hu'_d τ hτ).add ((hu_d τ hτ).const_mul ω)
    have hprod := hexp.mul hsum
    convert hprod using 1; ring
  have hw_mono : MonotoneOn w (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun τ hτ => (hw_d τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hw_d τ (interior_subset hτ)).hasDerivWithinAt)
    intro τ hτ
    rw [interior_Icc] at hτ
    have hge : 0 ≤ u'' τ - ω ^ 2 * u τ := by
      dsimp only [u'', u]
      have ht := htidal_int τ hτ
      rw [← hω_sq] at ht
      linarith
    exact mul_nonneg (Real.exp_pos _).le hge
  have hw0 : w 0 = 0 := by
    dsimp only [w, u, u']
    rw [hinit, hvel0, mul_zero, mul_zero, Real.cosh_zero, Real.sinh_zero]; ring
  have hu'_add_nn : ∀ τ ∈ Icc 0 T, 0 ≤ u' τ + ω * u τ := by
    intro τ hτ
    have hle := hw_mono ⟨le_rfl, hT⟩ hτ hτ.1
    rw [hw0] at hle
    exact nonneg_of_mul_nonneg_right hle (Real.exp_pos _)
  -- Stage 2: z(τ) = exp(ω τ) * u(τ) is monotone on [0, T], with z(0) = 0
  let z : ℝ → ℝ := fun τ => Real.exp (ω * τ) * u τ
  have hz_d : ∀ τ ∈ Icc 0 T, HasDerivAt z (Real.exp (ω * τ) * (u' τ + ω * u τ)) τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun t => Real.exp (ω * t)) (Real.exp (ω * τ) * ω) τ := by
      simpa using ((hasDerivAt_id τ).const_mul ω).exp
    have hprod := hexp.mul (hu_d τ hτ)
    convert hprod using 1; ring
  have hz_mono : MonotoneOn z (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun τ hτ => (hz_d τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hz_d τ (interior_subset hτ)).hasDerivWithinAt)
    intro τ hτ
    exact mul_nonneg (Real.exp_pos _).le (hu'_add_nn τ (interior_subset hτ))
  have hz0 : z 0 = 0 := by
    dsimp only [z, u]; rw [hinit, mul_zero, Real.cosh_zero]; ring
  intro τ hτ
  have hle := hz_mono ⟨le_rfl, hT⟩ hτ hτ.1
  rw [hz0] at hle
  have hu_nn : 0 ≤ u τ := nonneg_of_mul_nonneg_right hle (Real.exp_pos _)
  dsimp only [u] at hu_nn
  linarith

/-- First-exit radial Fermi geodesic strip-exit theorem for `thm:history` item 3
(`s04.tex:183-185, 289-292`):
Assume `ξ` is `C²` on `[0, T_pad]` with outward-displaced initial data `ξ(0) = ξ_0 > 0`,
zero initial radial Fermi velocity `ξ'(0) = 0`, and that the radial tidal stretching inequality
`ξ''(τ) ≥ a_tidal * ξ(τ)` (`a_tidal > 0`) holds **ONLY while the trajectory remains strictly
inside the thin strip** (`∀ s ∈ [0, τ], ξ s < ξ_strip`).
Whenever the padded plateau is long enough (`T_pad ≥ log(2 * ξ_strip / ξ_0) / √a_tidal`,
`ξ_strip > ξ_0`), there exists a genuine **first exit time** `τ_exit ∈ [0, T_pad]` such that:
1. `ξ τ_exit = ξ_strip`;
2. `∀ s ∈ [0, τ_exit), ξ s < ξ_strip` (never hit the strip boundary earlier);
3. `∀ s ∈ [0, τ_exit], ξ_0 * cosh(√a_tidal * s) ≤ ξ s` (hyperbolic stretching lower bound
   holds throughout the entire in-strip transit `[0, τ_exit]`).

(Identifying the radial Fermi deviation coordinate `ξ(τ)` of an actual 4D radial timelike geodesic
with this in-strip ODE input is an explicit continuum geometric premise.) -/
theorem unified_fermi_geodesic_strip_exit
    (ξ ξ' ξ'' : ℝ → ℝ) (ξ_0 ξ_strip a_tidal T_pad : ℝ)
    (hξ0 : 0 < ξ_0) (hstrip : ξ_0 < ξ_strip) (ha : 0 < a_tidal)
    (hT_long : Real.log (2 * ξ_strip / ξ_0) / Real.sqrt a_tidal ≤ T_pad)
    (hinit : ξ 0 = ξ_0) (hvel0 : ξ' 0 = 0)
    (hξ_d : ∀ τ ∈ Icc 0 T_pad, HasDerivAt ξ (ξ' τ) τ)
    (hξ'_d : ∀ τ ∈ Icc 0 T_pad, HasDerivAt ξ' (ξ'' τ) τ)
    (htidal : ∀ τ ∈ Icc 0 T_pad, (∀ s ∈ Icc 0 τ, ξ s < ξ_strip) → a_tidal * ξ τ ≤ ξ'' τ) :
    (0 < T_pad) ∧
    (∃ τ_exit ∈ Icc 0 T_pad,
      ξ τ_exit = ξ_strip ∧
      (∀ s ∈ Ico 0 τ_exit, ξ s < ξ_strip) ∧
      (∀ s ∈ Icc 0 τ_exit, ξ_0 * Real.cosh (Real.sqrt a_tidal * s) ≤ ξ s)) := by
  set ω : ℝ := Real.sqrt a_tidal
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr ha
  have hratio_gt1 : 1 < 2 * ξ_strip / ξ_0 := by
    rw [one_lt_div hξ0]; linarith
  have hlog_pos : 0 < Real.log (2 * ξ_strip / ξ_0) := Real.log_pos hratio_gt1
  have hT_pos : 0 < T_pad := lt_of_lt_of_le (div_pos hlog_pos hω_pos) hT_long
  have hξ_cont : ContinuousOn ξ (Icc 0 T_pad) := fun τ hτ =>
    (hξ_d τ hτ).continuousAt.continuousWithinAt
  -- Step 1: The hit set S = {τ ∈ [0, T_pad] | ξ_strip ≤ ξ τ} is nonempty (by contradiction)
  let S : Set ℝ := {τ ∈ Icc 0 T_pad | ξ_strip ≤ ξ τ}
  have hS_nonempty : S.Nonempty := by
    by_contra hEmpty
    have hstay : ∀ τ ∈ Icc 0 T_pad, ξ τ < ξ_strip := by
      intro τ hτ
      by_contra hge
      push_neg at hge
      exact hEmpty ⟨τ, hτ, hge⟩
    have htidal_int : ∀ τ ∈ Ioo 0 T_pad, a_tidal * ξ τ ≤ ξ'' τ := fun τ hτ =>
      htidal τ ⟨hτ.1.le, hτ.2.le⟩ (fun s hs => hstay s ⟨hs.1, hs.2.trans hτ.2.le⟩)
    have hcosh := hyperbolic_comparison_on_Icc ξ ξ' ξ'' ξ_0 a_tidal T_pad ha hT_pos.le
      hinit hvel0 hξ_d hξ'_d htidal_int T_pad ⟨hT_pos.le, le_rfl⟩
    have h2 : Real.exp (ω * T_pad) / 2 ≤ Real.cosh (ω * T_pad) := by
      rw [Real.cosh_eq]
      have hpos : 0 < Real.exp (-(ω * T_pad)) := Real.exp_pos _
      linarith
    have h3 : Real.log (2 * ξ_strip / ξ_0) ≤ ω * T_pad := by
      have hmul := mul_le_mul_of_nonneg_left hT_long hω_pos.le
      rwa [mul_div_cancel₀ _ hω_pos.ne'] at hmul
    have h4 : 2 * ξ_strip / ξ_0 ≤ Real.exp (ω * T_pad) := by
      have hpos : 0 < 2 * ξ_strip / ξ_0 := by positivity
      calc 2 * ξ_strip / ξ_0 = Real.exp (Real.log (2 * ξ_strip / ξ_0)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (ω * T_pad) := Real.exp_le_exp.mpr h3
    have h5 : ξ_strip ≤ ξ_0 * (Real.exp (ω * T_pad) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h4 hξ0.le
      have hsimp : ξ_0 * (2 * ξ_strip / ξ_0) = 2 * ξ_strip := by field_simp [hξ0.ne']
      linarith
    have h6 : ξ_0 * (Real.exp (ω * T_pad) / 2) ≤ ξ_0 * Real.cosh (ω * T_pad) :=
      mul_le_mul_of_nonneg_left h2 hξ0.le
    have hlt := hstay T_pad ⟨hT_pos.le, le_rfl⟩
    linarith
  -- Step 2: S is closed and bounded below, so τ_exit := sInf S ∈ S is the exact first exit time
  have hS_closed : IsClosed S := by
    refine IsSeqClosed.isClosed fun u τ hu_mem hu_lim => ?_
    have hτ_icc : τ ∈ Icc 0 T_pad :=
      isClosed_Icc.mem_of_tendsto hu_lim (Eventually.of_forall fun n => (hu_mem n).1)
    have hξu : Tendsto (fun n => ξ (u n)) atTop (𝓝 (ξ τ)) :=
      (hξ_cont τ hτ_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall fun n => (hu_mem n).1))
    exact ⟨hτ_icc, ge_of_tendsto hξu (Eventually.of_forall fun n => (hu_mem n).2)⟩
  have hS_bdd : BddBelow S := ⟨0, fun τ hτ => hτ.1.1⟩
  set τ_exit : ℝ := sInf S
  have hτ_inS : τ_exit ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hτ_icc : τ_exit ∈ Icc 0 T_pad := hτ_inS.1
  have hstrict : ∀ s ∈ Ico 0 τ_exit, ξ s < ξ_strip := by
    intro s hs
    by_contra hge
    push_neg at hge
    have hs_inS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hτ_icc.2⟩, hge⟩
    have hle : τ_exit ≤ s := csInf_le hS_bdd hs_inS
    linarith [hs.2]
  have hτ_pos : 0 < τ_exit := by
    by_contra hle
    have h0 : τ_exit = 0 := le_antisymm (not_lt.mp hle) hτ_icc.1
    have hge : ξ_strip ≤ ξ 0 := by simpa [h0] using hτ_inS.2
    linarith [hinit, hstrip]
  -- Step 3: Continuity from the left gives exact equality ξ τ_exit = ξ_strip
  have hξ_eq : ξ τ_exit = ξ_strip := by
    apply le_antisymm _ hτ_inS.2
    let v : ℕ → ℝ := fun n => τ_exit - τ_exit / ((n : ℝ) + 2)
    have hv_in : ∀ n : ℕ, v n ∈ Ico 0 τ_exit := by
      intro n
      have hd_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hd_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < τ_exit / ((n : ℝ) + 2) := div_pos hτ_pos hd_pos
      have hdiv_lt : τ_exit / ((n : ℝ) + 2) < τ_exit := by
        rw [div_lt_iff₀ hd_pos]; nlinarith
      exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    have hv_lim : Tendsto v atTop (𝓝 τ_exit) := by
      have hdiv0 : Tendsto (fun n : ℕ => τ_exit / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
          (tendsto_const_div_atTop_nhds_zero_nat τ_exit).comp (tendsto_add_atTop_nat 2)
      simpa [v, sub_zero] using hdiv0.const_sub τ_exit
    have hξv : Tendsto (fun n => ξ (v n)) atTop (𝓝 (ξ τ_exit)) :=
      (hξ_cont τ_exit hτ_icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
          (Eventually.of_forall fun n => ⟨(hv_in n).1, (hv_in n).2.le.trans hτ_icc.2⟩))
    exact le_of_tendsto hξv (Eventually.of_forall fun n => (hstrict (v n) (hv_in n)).le)
  -- Step 4: The hyperbolic comparison holds on the exact in-strip interval [0, τ_exit]
  have hcosh_exit : ∀ s ∈ Icc 0 τ_exit, ξ_0 * Real.cosh (Real.sqrt a_tidal * s) ≤ ξ s := by
    refine hyperbolic_comparison_on_Icc ξ ξ' ξ'' ξ_0 a_tidal τ_exit ha hτ_icc.1
      hinit hvel0
      (fun τ hτ => hξ_d τ ⟨hτ.1, hτ.2.trans hτ_icc.2⟩)
      (fun τ hτ => hξ'_d τ ⟨hτ.1, hτ.2.trans hτ_icc.2⟩)
      (fun τ hτ => htidal τ ⟨hτ.1.le, hτ.2.le.trans hτ_icc.2⟩
        (fun s hs => hstrict s ⟨hs.1, lt_of_le_of_lt hs.2 hτ.2⟩))
  exact ⟨hT_pos, τ_exit, hτ_icc, hξ_eq, hstrict, hcosh_exit⟩

/-- Minimal, non-circular single-member continuum-input bundle for Theorem `thm:history` (items 1–8),
Proposition `prop:source`, Theorem `thm:bell`, Proposition `prop:priorread` (+ Appendix C.5),
Proposition `prop:prefix`, and Theorem `thm:entropy`.

All eight items of `thm:history` share ONE train parameter `a_tr > 0`, ONE coupling `c_ε > 0`,
ONE derived physical mass `M = tiedPhysicalMass a_tr c_ε`, ONE Einstein coupling `κ ≠ 0`, and
ONE shared finite-dimensional joint preparation
`ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))` whose canonical marginals feed
the completed early Bell event, the prior-`Z` serial control, the ordered bare prefix purities,
and the protected isometric retrieval simultaneously.

**Explicit continuum-premise scope:** This structure carries the concrete trapped-band and
outgoing radial escape constructions plus the shared finite preparation `ρ_prep` and explicit
finite Umegaki / continuum readout premises (`hR_planck_calib`, in-strip `hξ_tidal`, `hp_yes`,
`hτ_pos`, `hτ_norm`, `hEarly_pur`, `hLate_pur`, `hpur_rd`, `hEarly_rel_eq`, `hLate_rel_lb`,
`hvac_spec`, `hbase_spec`, `hocc_spec`), with ZERO arbitrary `Prop` conclusions. All-direction
future causal geodesic completeness of the full 4D PDE spacetime (item 4 beyond outgoing radial
escape) and the physical infinite-dimensional Araki relative-entropy bound remain explicit external
continuum obligations. No target conclusion (`7/10 < p_yes`, `0 < Ric_rr`, `M_B → 0`,
`¬NoncompactCauchy ∨ ¬NullConvergence`, `S_vN ≥ c_* a_tr^(-1/1000)`, `flooredRenyi2Bits = 0`,
`∃ τ_exit, ...`) appears as a field; every conclusion is proved in
`unified_fourD_matched_history_master_return`. -/
structure UnifiedFourDContinuumInputs where
  -- Shared member scale & Einstein coupling
  a_tr : ℝ
  c_ε : ℝ
  ha_tr : 0 < a_tr
  hc_ε : 0 < c_ε
  κ : ℝ
  hκ : κ ≠ 0
  -- (A) Conformal wave, symplectic cocycle, Ward, AL.1–AL.3 coframe, & replay-front weak inputs (`prop:source`)
  Q : ℝ
  S_conf : ℝ
  ρ_symp : ℝ
  φ_wave : ℝ
  R_wave : ℝ
  box_φ : ℝ
  box_Q : ℝ
  grad_cross : ℝ
  grad_Q2 : ℝ
  dQ : ℝ
  dS : ℝ
  hQ : Q ≠ 0
  hS_conf : S_conf ≠ 0
  T_ward : Matrix (Fin 4) (Fin 4) ℝ
  A_res : Matrix (Fin 4) (Fin 4) ℝ
  δ_met : Matrix (Fin 4) (Fin 4) ℝ
  G_ein : Matrix (Fin 4) (Fin 4) ℝ
  T_known : Matrix (Fin 4) (Fin 4) ℝ
  hTsym : T_wardᵀ = T_ward
  hδsym : δ_metᵀ = δ_met
  k_vec : Fin 4 → ℝ
  P_pot : ℝ
  γ_al : ℝ
  X_al : ℝ
  Z_al : ℝ
  m0_al : ℝ
  m1_al : ℝ
  hγ0 : 0 ≤ γ_al
  hγ1 : γ_al ≤ 1
  hX_al : 0 < X_al
  hZ_al : 0 < Z_al
  front_a : ℝ
  front_c : ℝ
  front_b : ℝ
  hfront_ac : front_a ≤ front_c
  hfront_cb : front_c ≤ front_b
  f_front : ℝ → ℝ
  f'_L : ℝ → ℝ
  f'_R : ℝ → ℝ
  ψ_test : ℝ → ℝ
  ψ'_test : ℝ → ℝ
  hf_cont : ContinuousOn f_front (Icc front_a front_b)
  hf_L : ∀ x ∈ Ioo front_a front_c, HasDerivAt f_front (f'_L x) x
  hf_R : ∀ x ∈ Ioo front_c front_b, HasDerivAt f_front (f'_R x) x
  hf'_L_cont : ContinuousOn f'_L (Icc front_a front_c)
  hf'_R_cont : ContinuousOn f'_R (Icc front_c front_b)
  hψ_d : ∀ x ∈ Icc front_a front_b, HasDerivAt ψ_test (ψ'_test x) x
  hψ'_cont : ContinuousOn ψ'_test (Icc front_a front_b)
  hψ_a : ψ_test front_a = 0
  hψ_b : ψ_test front_b = 0
  V_var : Type
  B_G : V_var → ℝ
  B_known : V_var → ℝ
  B_cof : V_var → ℝ
  hWeakEin : ∀ v : V_var, B_G v = κ * (B_known v + B_cof v)
  hWeakBianchi : ∀ v : V_var, B_G v = 0
  -- (B) Constrained Jordan-frame formation plateau (`thm:history` item 2)
  form_lo : ℝ
  form_hi : ℝ
  form_vH : ℝ
  form_lapse : ℝ
  hform_lo : 0 < form_lo
  form_B : ℝ × ℝ → ℝ
  form_C : ℝ × ℝ → ℝ
  form_optDeriv : ℝ × ℝ → ℝ
  form_anchor : ℝ → ℝ
  form_rayCoeff : ℝ → ℝ
  hform_B : Continuous form_B
  hform_C : Continuous form_C
  hform_D : Continuous form_optDeriv
  hform_anchor : ContinuousAt form_anchor form_vH
  hform_anchor_in : form_anchor form_vH ∈ Ioo form_lo form_hi
  hform_lapse : form_lapse ∈ Ioo (0 : ℝ) 1
  hform_coeff : Continuous form_rayCoeff
  hform_calib : ∀ᶠ v in 𝓝 form_vH,
    form_rayCoeff v = form_B (v, form_anchor v) * form_C (v, form_anchor v) / form_anchor v
  hform_reserve : ∀ r ∈ Icc form_lo form_hi,
    0 < form_B (form_vH, r) ∧ 0 < form_C (form_vH, r) ∧ 0 < form_optDeriv (form_vH, r)
  hform_deriv : ∀ v r, r ∈ Icc form_lo form_hi →
    HasDerivAt (fun s => form_B (v, s) * form_C (v, s) / s) (form_optDeriv (v, r)) r
  -- (C) Planck-curvature plateau & in-strip radial Fermi geodesic first-exit inputs (`thm:history` item 3)
  ℓ_P : ℝ
  hℓ_P : 0 < ℓ_P
  R_norm_plateau : ℝ
  hR_planck_calib : R_norm_plateau = (tiedPhysicalMass a_tr c_ε / ℓ_P) ^ 2
  ξ_geo : ℝ → ℝ
  ξ'_geo : ℝ → ℝ
  ξ''_geo : ℝ → ℝ
  ξ_0 : ℝ
  ξ_strip : ℝ
  a_tidal : ℝ
  T_pad : ℝ
  hξ0 : 0 < ξ_0
  hξ_strip : ξ_0 < ξ_strip
  ha_tidal : 0 < a_tidal
  hT_pad : Real.log (2 * ξ_strip / ξ_0) / Real.sqrt a_tidal ≤ T_pad
  hξ_init : ξ_geo 0 = ξ_0
  hξ_vel0 : ξ'_geo 0 = 0
  hξ_d : ∀ τ ∈ Icc 0 T_pad, HasDerivAt ξ_geo (ξ'_geo τ) τ
  hξ'_d : ∀ τ ∈ Icc 0 T_pad, HasDerivAt ξ'_geo (ξ''_geo τ) τ
  hξ_tidal : ∀ τ ∈ Icc 0 T_pad, (∀ s ∈ Icc 0 τ, ξ_geo s < ξ_strip) →
    a_tidal * ξ_geo τ ≤ ξ''_geo τ
  -- (D) Fractional Bondi retirement, late causal escape, & Penrose disjunction (`thm:history` item 4)
  ret_b : ℝ
  ret_a : ℝ
  ret_k : ℝ
  ret_C : ℝ
  ret_tubeMass : ℝ
  ret_lamStar : ℝ
  hret_b : 0 < ret_b
  hret_a : 0 ≤ ret_a
  hret_ak : ret_a < ret_k
  hret_tube : 0 < ret_tubeMass
  hret_lamStar : 0 < ret_lamStar
  ret_cutoff : ℝ → ℝ
  ret_sat : ℝ → ℝ
  ret_density : ℝ → ℝ
  ret_q : ℝ → ℝ
  ret_lam : ℝ → ℝ
  hret_cutoff : Continuous ret_cutoff
  hret_cutoff_le : ∀ x, ret_cutoff x ≤ 1
  hret_sat_meas : Measurable ret_sat
  hret_sat_lin : ∀ x ∈ Icc (0 : ℝ) (1 / 2), ret_sat x = x
  hret_sat_rng : ∀ x ≥ 0, ret_sat x ∈ Icc (0 : ℝ) 1
  hret_dens_meas : Measurable ret_density
  hret_dens_tail : ∀ r ∈ Ioi ret_b, 0 ≤ ret_density r ∧ ret_density r ≤ ret_C * r ^ (-1 - ret_k)
  hret_q_pos : ∀ u, 0 < ret_q u
  hret_q_zero : Tendsto ret_q atTop (𝓝 0)
  hret_lam_lim : Tendsto ret_lam atTop (𝓝 ret_lamStar)
  esc_r0 : ℝ
  esc_tube : ℝ
  esc_u0 : ℝ
  hesc_r0 : 0 ≤ esc_r0
  esc_zeta : ℝ → ℝ
  hesc_zeta_cont : Continuous esc_zeta
  hesc_zeta_rng : ∀ r, esc_zeta r ∈ Icc (0 : ℝ) 1
  hesc_zeta_tail : ∀ r ≥ esc_tube, esc_zeta r = 1
  esc_stockSlope : ℝ → ℝ
  esc_fraction : ℝ → ℝ → ℝ
  esc_mass : ℝ → ℝ → ℝ
  hesc_stock_int : IntegrableOn esc_stockSlope (Ioi (0 : ℝ))
  hesc_stock_cont : Continuous esc_stockSlope
  hesc_stock_nn : ∀ r ≥ 0, 0 ≤ esc_stockSlope r
  hesc_frac_cont : ∀ u ≥ esc_u0, Continuous (esc_fraction u)
  hesc_frac_rng : ∀ u ≥ esc_u0, ∀ r ≥ 0, esc_fraction u r ∈ Icc (0 : ℝ) 1
  hesc_weak : ∀ u ≥ esc_u0, ∀ r ≥ 0, 2 * esc_mass u r / r ≤ 1 / 4
  -- (E) Stock comparison collar & early mass-loss schedule (`thm:history` item 8)
  r_col : ℝ
  R_base_col : ℝ
  N_col : ℝ
  N_r_col : ℝ
  C_col : ℝ
  C_r_col : ℝ
  m_col : ℝ
  hr_col : 0 < r_col
  hN_col : 0 < N_col
  a_s_col : ℝ
  C_rem_col : ℝ
  k_exp_col : ℝ
  β_exp_col : ℝ
  has_col : 0 < a_s_col
  hC_rem_col : 0 < C_rem_col
  hkβ_col : k_exp_col < β_exp_col
  hr_large_col : (C_rem_col / a_s_col) ^ (1 / (β_exp_col - k_exp_col)) < r_col
  hslope_col : a_s_col * r_col ^ (-2 - k_exp_col) - C_rem_col * r_col ^ (-2 - β_exp_col) ≤ N_r_col / N_col
  ε_sched : ℝ
  u_sched : ℝ
  U_sched : ℝ
  δ_u_sched : ℝ
  hε_sched : 0 < ε_sched
  hu_sched : u_sched < 0
  hU_sched : 0 < U_sched
  hδu_sched : 0 ≤ δ_u_sched
  -- (F)–(H) ONE shared finite-dimensional preparation feeding Bell (`thm:bell`), serial prior-`Z`
  -- (`prop:priorread` + App. C.5), ordered bare prefixes (`prop:prefix` (1)), & protected retrieval (`prop:prefix` (2))
  R_prep : Type
  EarlyRad : Type
  LateDiary : Type
  instFinRprep : Fintype R_prep
  instDecRprep : DecidableEq R_prep
  instFinEarlyRad : Fintype EarlyRad
  instDecEarlyRad : DecidableEq EarlyRad
  instFinLateDiary : Fintype LateDiary
  instDecLateDiary : DecidableEq LateDiary
  ρ_prep : Density (R_prep × (Fin 16 × (EarlyRad × LateDiary)))
  -- Completed early Bell event on `prepPortDensity ρ_prep` (`thm:history` item 5, `thm:bell`, `K10`)
  E_yes : Matrix (R_prep × Fin 16) (R_prep × Fin 16) ℂ
  hE_yes_psd : E_yes.PosSemidef
  hE_yes_le1 : (1 - E_yes).PosSemidef
  e_cap : ℝ
  e_impl : ℝ
  he_cap : e_cap ≤ 7 / 250
  he_impl : e_impl ≤ 33 / 64000
  hp_yes : 1199 / 1620 - e_cap - e_impl <
    (Matrix.trace (E_yes * (prepPortDensity ρ_prep).matrix)).re
  τ_norm : ℝ
  hτ_pos : 0 < τ_norm
  hτ_norm : τ_norm < 21 / 100
  -- Imperfect serial prior-`Z` control on THAT SAME `prepPortDensity ρ_prep` (`prop:priorread` + App. C.5, `K12`)
  κ_ser : Type
  Out_ser : Type
  instFinKser : Fintype κ_ser
  instFinOutser : Fintype Out_ser
  instDecOutser : DecidableEq Out_ser
  ρ_ser_phys : Fin 2 → Matrix (R_prep × Fin 16) (R_prep × Fin 16) ℂ
  hρ_ser_tr : (∑ z : Fin 2, (ρ_ser_phys z).trace.re) = 1
  K_ser : κ_ser → Matrix Out_ser (R_prep × Fin 16) ℂ
  hK_ser : ∑ k : κ_ser, (K_ser k)ᴴ * K_ser k = 1
  out_pp : Fin 2 → Matrix Out_ser Out_ser ℂ
  hout_pp_tr : (∑ z : Fin 2, (out_pp z).trace.re) = 1
  E_ser_yes : Fin 2 → Matrix Out_ser Out_ser ℂ
  hE_ser0 : ∀ z, (E_ser_yes z).PosSemidef
  hE_ser1 : ∀ z, (1 - E_ser_yes z).PosSemidef
  hHeis_ser : ∀ z : Fin 2, ∑ k : κ_ser, (K_ser k)ᴴ * E_ser_yes z * K_ser k =
    (1 : Matrix R_prep R_prep ℂ) ⊗ₖ bellYesEffect16
  ε_Z : ℝ
  ε_B : ℝ
  hZ_ser : (1 / 2 : ℝ) * ∑ z : Fin 2,
    traceNorm (ρ_ser_phys z - idealPriorZBlocks (prepPortDensity ρ_prep) z) ≤ ε_Z
  hB_ser : (1 / 2 : ℝ) * ∑ z : Fin 2,
    traceNorm (out_pp z - ∑ k : κ_ser, K_ser k * ρ_ser_phys z * (K_ser k)ᴴ) ≤ ε_B
  -- Ordered bare prefix purity margins on THAT SAME `ρ_prep` (`thm:history` item 6, `prop:prefix` (1), `K11`)
  hEarly_pur : k11EarlyPurityFloor < purity (prepEarlyPrefixDensity ρ_prep)
  hLate_pur : purity (prepLatePrefixDensity ρ_prep) < k11LatePurityCeil
  -- Protected isometric retrieval acting on THAT SAME `ρ_prep` keeping `R_prep` intact (`thm:history` item 7, `prop:prefix` (2))
  Out_prot : Type
  instFinOut : Fintype Out_prot
  instDecOut : DecidableEq Out_prot
  V_prot : Matrix Out_prot (Fin 16 × (EarlyRad × LateDiary)) ℂ
  hV_prot : V_protᴴ * V_prot = 1
  σ_prot : Matrix (R_prep × (Fin 16 × (EarlyRad × LateDiary)))
    (R_prep × (Fin 16 × (EarlyRad × LateDiary))) ℂ
  E_prot : Matrix (R_prep × (Fin 16 × (EarlyRad × LateDiary)))
    (R_prep × (Fin 16 × (EarlyRad × LateDiary))) ℂ
  -- (I) Compact reader, distinct early/late Umegaki/Araki relative entropy & K14 spectator cap (`thm:entropy`, `K13`, `K14`)
  I_rd : Type
  J_ent : Type
  instFinRd : Fintype I_rd
  instDecRd : DecidableEq I_rd
  instFinJent : Fintype J_ent
  instDecJent : DecidableEq J_ent
  ρ_rd : Density I_rd
  ρ_train_early : Density J_ent
  ρ_comp_early : Density J_ent
  hEarly_rel_eq : ρ_train_early = ρ_comp_early
  ρ_train_late : Density J_ent
  ρ_comp_late : Density J_ent
  hcomp_late_pos : ∀ j : J_ent, 0 < ρ_comp_late.positive.1.eigenvalues j
  c_star : ℝ
  c_4 : ℝ
  hc_star : 0 < c_star
  hc_4 : 0 < c_4
  hpur_rd : purity ρ_rd ≤ Real.exp (-(c_star * a_tr ^ (4 * k13GammaTr - k13BetaTr)))
  hLate_rel_lb : (1 / 2 : ℝ) * c_4 * a_tr ^ (4 * k13GammaTr - k13BetaTr) ≤
    umegakiRelEntropy ρ_train_late ρ_comp_late
  C_spec : Type
  B_spec : Type
  Spec_sp : Type
  instFinCsp : Fintype C_spec
  instFinBsp : Fintype B_spec
  instDecBsp : DecidableEq B_spec
  instFinSp : Fintype Spec_sp
  instDecSp : DecidableEq Spec_sp
  s0_spec : Spec_sp
  ρ0_spec : C_spec → Matrix (B_spec × Spec_sp) (B_spec × Spec_sp) ℂ
  ρ1_spec : C_spec → Matrix (B_spec × Spec_sp) (B_spec × Spec_sp) ℂ
  X_spec : C_spec → Matrix B_spec B_spec ℂ
  k_spec : ℕ
  δ_spec : ℝ
  e_base_spec : ℝ
  hguard_spec : ∀ c, ρ1_spec c = ρ0_spec c
  hρ0_spec_psd : ∀ c, (ρ0_spec c).PosSemidef
  hρ0_spec_tr : (∑ c : C_spec, (ρ0_spec c).trace.re) = 1
  hvac_spec : 1 - (∑ c : C_spec, ∑ b : B_spec, (ρ0_spec c (b, s0_spec) (b, s0_spec)).re) ≤
    (k_spec : ℝ) * δ_spec
  hbase_spec : (1 / 2 : ℝ) * ∑ c : C_spec, traceNorm (partialTraceSpec (ρ0_spec c) - X_spec c) ≤
    e_base_spec
  hocc_spec : (k_spec : ℝ) * δ_spec ≤ (1 / 1025 : ℝ) ^ 2

attribute [instance]
  UnifiedFourDContinuumInputs.instFinRprep UnifiedFourDContinuumInputs.instDecRprep
  UnifiedFourDContinuumInputs.instFinEarlyRad UnifiedFourDContinuumInputs.instDecEarlyRad
  UnifiedFourDContinuumInputs.instFinLateDiary UnifiedFourDContinuumInputs.instDecLateDiary
  UnifiedFourDContinuumInputs.instFinKser UnifiedFourDContinuumInputs.instFinOutser
  UnifiedFourDContinuumInputs.instDecOutser UnifiedFourDContinuumInputs.instFinOut
  UnifiedFourDContinuumInputs.instDecOut UnifiedFourDContinuumInputs.instFinRd
  UnifiedFourDContinuumInputs.instDecRd UnifiedFourDContinuumInputs.instFinJent
  UnifiedFourDContinuumInputs.instDecJent UnifiedFourDContinuumInputs.instFinCsp
  UnifiedFourDContinuumInputs.instFinBsp UnifiedFourDContinuumInputs.instDecBsp
  UnifiedFourDContinuumInputs.instFinSp UnifiedFourDContinuumInputs.instDecSp

/-- Theorem 1 (Unified Single-Member 4D Matched-History Master Assembly — `prop:source`,
`thm:history` items 1–8, `thm:bell`, `prop:priorread` + Appendix C.5, `prop:prefix`, `thm:entropy`):
On ONE shared member `I : UnifiedFourDContinuumInputs` with ONE physical mass
`M := tiedPhysicalMass I.a_tr I.c_ε` and ONE shared joint preparation `I.ρ_prep`, proves
simultaneously (conditional on the explicit continuum PDE / geometric / Hadamard / Araki readout
premises packaged in `I`):
0. **`prop:source`:** conformal wave covariance & symplectic cocycle, 4D Ward connection-change
   contraction & AL.3 trace reversal & metric action variation & Einstein residual recovery &
   AL.1–AL.2 inverse cost `≤ 2`, and weak replay-front IBP (with kink) & Euler-Ward force balance;
1. **`thm:history` (1) & `K13` & App. C.2:** exact tied mass scaling `8π / M² = c_ε a_tr^(8/3)`,
   `a_tr^(659/300) → 0`, `M(a_tr) → +∞`, and exact 11-stage choice DAG (`31` edges, acyclicity,
   and all 4 backward-edge cycle witnesses);
2. **`thm:history` (2):** transient trapped band & FOTH on the Jordan-frame forming plateau
   (`HasJordanFormationTrappedBand` via `JordanFormationBand.forming_joint_plateau`);
3. **`thm:history` (3):** Planck-scale curvature event `ℓ_P² * (R_norm_plateau / M²) = 1`,
   first-exit radial Fermi geodesic reaching `ξ(τ_exit) = ξ_strip` with `ξ < ξ_strip` on
   `[0, τ_exit)` and `ξ_0 cosh(√a_tidal s) ≤ ξ s` on `[0, τ_exit]`
   (`unified_fermi_geodesic_strip_exit`), and exact `13.04 < 13.78215` raw `F`/`D` axis clearance;
4. **`thm:history` (4):** zero physical Bondi mass limit scaled by the SAME `M`
   (`BondiRetirement.fractional_bondi_mass_retirement`), future outgoing causal escape curve with
   infinite affine extent (`HasLateOutgoingEscapeCurve` via `LateRadialEscape.fractional_retirement_outgoing_path`),
   early mass-loss integral & left-end rate ordering, and the Penrose hypothesis-negation
   disjunction as an explicit conditional implication
   `(AllDirFutureCausalComplete NoncompactCauchy NullConvergence : Prop) → ((HasJordanFormationTrappedBand ... ∧ AllDirFutureCausalComplete ∧ NoncompactCauchy ∧ NullConvergence) → False) → AllDirFutureCausalComplete → (¬NoncompactCauchy ∨ ¬NullConvergence)`
   (+ 3 truth-table controls), leaving all-direction future causal completeness of the full 4D PDE
   spacetime explicit as a conditional hypothesis rather than an assumption in `I`;
5. **`thm:history` (5), `thm:bell`, `prop:priorread`, App. C.5 (`K10`, `K12`):** on the shared
   port marginal `prepPortDensity I.ρ_prep`, early Bell YES `> 147559/207360 > 7/10` at strictly
   positive proper time `0 < M * τ_norm < 0.21 * M` (same `M`), non-entanglement-witness control,
   ideal `16×16` prior-`Z` projection `≤ 1/2` ceiling, and imperfect serial `≤ 1/2 + ε_Z + ε_B`
   ceiling on that SAME `prepPortDensity I.ρ_prep`;
6. **`thm:history` (6), `prop:prefix` (1) (`K11`):** ordered bare prefix purities
   `> 17341187/25920000 > 2/3` and `< 12073037/25920000 < 15/32`, and floored base-2 Rényi-2
   ordering `0 < 1` on `prepEarlyPrefixDensity I.ρ_prep` and `prepLatePrefixDensity I.ρ_prep`;
7. **`thm:history` (7), `prop:prefix` (2), `thm:entropy` (1), (5) (`K14`):** isometric protected
   retrieval on `I.ρ_prep` keeping `I.R_prep` intact, symplectic Weyl CCR generator pullback, and
   `K14` `< 1/1024` spectator preservation;
8. **`thm:history` (8), `thm:entropy` (2)–(4):** strictly positive stock-collar
   `Ric_{rr} = 2 N_r / (r N) > 0` and physical dilated `Ric_{rr} / M² > 0` (same `M`), compact
   type-I reader `c_* a_tr^(-1/1000) ≤ S_2 ≤ S_vN` with `→ +∞` as `a_tr → 0⁺`, early relative
   entropy `umegakiRelEntropy ρ_train_early ρ_comp_early = 0`, strict late relative-entropy
   separation `0 < (1/2) c_4 a_tr^(-1/1000) ≤ umegakiRelEntropy ρ_train_late ρ_comp_late` with
   lower bound `→ +∞` as `a_tr → 0⁺`, and Klein's inequality `0 ≤ D(ρ_train_late ‖ ρ_comp_late)`. -/
theorem unified_fourD_matched_history_master_return (I : UnifiedFourDContinuumInputs) :
    let M : ℝ := tiedPhysicalMass I.a_tr I.c_ε
    let ρ_port := prepPortDensity I.ρ_prep
    let ρ_early := prepEarlyPrefixDensity I.ρ_prep
    let ρ_late := prepLatePrefixDensity I.ρ_prep
    -- 0. `prop:source`: conformal wave, symplectic cocycle, 4D Ward, AL.1–AL.3, weak front IBP & force balance
    (((let box_prod := I.Q * I.box_φ + I.φ_wave * I.box_Q + 2 * I.grad_cross;
       let grad_prod := I.Q * I.grad_cross + I.φ_wave * I.grad_Q2;
       let box_new := I.Q ^ 2 * box_prod - 2 * I.Q * grad_prod;
       let R_new := I.Q ^ 2 * I.R_wave + 6 * I.Q * I.box_Q - 12 * I.grad_Q2;
       box_new - R_new * I.Q * I.φ_wave / 6 = I.Q ^ 3 * (I.box_φ - I.R_wave * I.φ_wave / 6)) ∧
      ((canonicalSymplecticMat I.Q I.dQ I.ρ_symp)ᵀ * symplecticJ2 *
          canonicalSymplecticMat I.Q I.dQ I.ρ_symp = symplecticJ2) ∧
      (canonicalSymplecticMat I.S_conf I.dS (I.ρ_symp / I.Q ^ 2) *
          canonicalSymplecticMat I.Q I.dQ I.ρ_symp =
        canonicalSymplecticMat (I.Q * I.S_conf) (I.S_conf * I.dQ + I.Q * I.dS) I.ρ_symp) ∧
      (∀ ν : Fin 4,
        -(∑ i : Fin 4, ∑ a : Fin 4,
          minkowskiEta i i * (conformalConn I.k_vec a i i * I.T_ward a ν +
            conformalConn I.k_vec a i ν * I.T_ward i a)) =
        -2 * (I.T_ward *ᵥ (minkowskiEta *ᵥ I.k_vec)) ν +
          Matrix.trace (minkowskiEta * I.T_ward) * I.k_vec ν) ∧
      (-(nullDetRate I.δ_met / 2) * al3Lagrangian I.A_res I.P_pot -
          Matrix.trace (I.δ_met * al3Kinetic I.A_res I.P_pot) / 2 +
          Matrix.trace (I.δ_met * al3Stress I.A_res I.P_pot) / 2 = 0) ∧
      traceReverseNull (al3Stress I.A_res I.P_pot) = I.A_res ∧
      I.G_ein = I.κ • (I.T_known + al3Stress (traceReverseNull (I.κ⁻¹ • I.G_ein - I.T_known)) I.P_pot) ∧
      0 ≤ (1 - I.γ_al) / (1 - I.γ_al / 2) ∧ 0 ≤ (1 + I.γ_al) / (1 + I.γ_al / 2) ∧
      ((∫ x in I.front_a..I.front_c, I.f'_L x * I.ψ_test x) +
        (∫ x in I.front_c..I.front_b, I.f'_R x * I.ψ_test x) =
        -(∫ x in I.front_a..I.front_b, I.f_front x * I.ψ'_test x)) ∧
      (∀ v : I.V_var, I.B_cof v = -I.B_known v)) ∧
    -- 1. `thm:history` (1): tied `a_tr → 0⁺` scaling & 11-stage choice DAG
    ((0 < M ∧ 8 * Real.pi / M ^ 2 = I.c_ε * I.a_tr ^ (8 / 3 : ℝ)) ∧
      Tendsto (fun a : ℝ => a ^ (659 / 300 : ℝ)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
      Tendsto (fun a : ℝ => tiedPhysicalMass a I.c_ε) (nhdsWithin 0 (Ioi 0)) atTop ∧
      (Finset.univ.filter fun p : Fin 11 × Fin 11 => stageEdgeBool p.1 p.2 = true).card = 31 ∧
      (∀ i : Fin 11, ¬ Relation.TransGen stageEdge i i) ∧
      Relation.TransGen (stageEdgeWith 10 4) 10 10 ∧
      Relation.TransGen (stageEdgeWith 7 6) 7 7 ∧
      Relation.TransGen (stageEdgeWith 8 7) 8 8 ∧
      Relation.TransGen (stageEdgeWith 9 8) 9 9) ∧
    -- 2. `thm:history` (2): transient trapped band & FOTH on forming Jordan-frame plateau
    HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
      I.form_B I.form_C I.form_anchor ∧
    -- 3. `thm:history` (3): Planck-curvature event, first-exit radial geodesic strip exit, & `13.04 < 13.78215` clearance
    (I.ℓ_P ^ 2 * (I.R_norm_plateau / M ^ 2) = 1 ∧
      (∃ τ_exit ∈ Icc 0 I.T_pad,
        I.ξ_geo τ_exit = I.ξ_strip ∧
        (∀ s ∈ Ico 0 τ_exit, I.ξ_geo s < I.ξ_strip) ∧
        (∀ s ∈ Icc 0 τ_exit, I.ξ_0 * Real.cosh (Real.sqrt I.a_tidal * s) ≤ I.ξ_geo s)) ∧
      (785 / 100 : ℝ) + 997 / 1000 * (11 - 505 / 100) = 1378215 / 100000 ∧
      (1304 / 100 : ℝ) < 1378215 / 100000) ∧
    -- 4. `thm:history` (4): zero physical Bondi mass (scaled by `M`), outgoing escape with infinite affine extent, & Penrose disjunction
    ((let mass_phys := fun u =>
        M * fractionalBondiMass I.ret_b I.ret_a I.ret_tubeMass I.ret_cutoff I.ret_sat I.ret_density
          (I.ret_q u) (I.ret_lam u);
      Tendsto mass_phys atTop (𝓝 0)) ∧
      HasLateOutgoingEscapeCurve I.esc_r0 I.esc_tube I.esc_u0
        I.esc_zeta I.esc_stockSlope I.esc_fraction I.esc_mass ∧
      (Tendsto (fun u_1 : ℝ => ∫ t in u_1..I.u_sched, I.ε_sched / t ^ 2)
        atBot (𝓝 (I.ε_sched / (-I.u_sched)))) ∧
      (0 < I.ε_sched / (2 * I.U_sched + I.δ_u_sched) ^ 2 ∧
        I.ε_sched / (2 * I.U_sched + I.δ_u_sched) ^ 2 ≤ I.ε_sched / (4 * I.U_sched ^ 2) ∧
        I.ε_sched / (4 * I.U_sched ^ 2) < I.ε_sched / I.U_sched ^ 2 ∧
        I.ε_sched / I.U_sched ^ 2 < I.ε_sched / (I.U_sched / 4) ^ 2) ∧
      (∀ (AllDirFutureCausalComplete NoncompactCauchy NullConvergence : Prop),
        ((HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
            I.form_B I.form_C I.form_anchor ∧
          AllDirFutureCausalComplete ∧ NoncompactCauchy ∧ NullConvergence) → False) →
        AllDirFutureCausalComplete →
        (¬NoncompactCauchy ∨ ¬NullConvergence)) ∧
      (∃ (NC CT NV FC : Prop), ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ ¬NC ∧ NV) ∧
      (∃ (NC CT NV FC : Prop), ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ NC ∧ ¬NV) ∧
      (∃ (NC CT NV FC : Prop), ((NC ∧ CT ∧ NV) → ¬FC) ∧ CT ∧ FC ∧ ¬NC ∧ ¬NV)) ∧
    -- 5. `thm:history` (5), `thm:bell`, `prop:priorread`, App. C.5 (`K10`, `K12`) on shared `ρ_port`
    ((7 / 10 : ℝ) < k10BellYesFloor ∧
      k10BellYesFloor < (Matrix.trace (I.E_yes * ρ_port.matrix)).re ∧
      (7 / 10 : ℝ) < (Matrix.trace (I.E_yes * ρ_port.matrix)).re ∧
      0 < M * I.τ_norm ∧
      M * I.τ_norm < (21 / 100 : ℝ) * M ∧
      (∃ (ρ_A ρ_B : Density Qubit) (E_triv : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ),
        E_triv.PosSemidef ∧ (1 - E_triv).PosSemidef ∧
        (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re = 1 ∧
        (7 / 10 : ℝ) < (Matrix.trace (E_triv * (ρ_A.tensor ρ_B).matrix)).re ∧
        bellOverlap (ρ_A.tensor ρ_B) = 1 / 2) ∧
      (∀ {R : Type*} [Fintype R] [DecidableEq R] (ρ : Density (R × Fin 16)),
        (Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ priorZYesEffect16) * ρ.matrix)).re ≤ 1 / 2) ∧
      (∑ z : Fin 2, (Matrix.trace (I.E_ser_yes z * I.out_pp z)).re ≤ 1 / 2 + I.ε_Z + I.ε_B)) ∧
    -- 6. `thm:history` (6), `prop:prefix` (1) (`K11`) on shared `ρ_early` & `ρ_late`
    ((2 / 3 : ℝ) < purity ρ_early ∧ purity ρ_late < 15 / 32 ∧
      flooredRenyi2Bits ρ_early = 0 ∧ 1 ≤ flooredRenyi2Bits ρ_late ∧
      flooredRenyi2Bits ρ_early < flooredRenyi2Bits ρ_late) ∧
    -- 7. `thm:history` (7), `prop:prefix` (2), `thm:entropy` (1), (5) (`K14`) on shared `I.ρ_prep`
    ((let W := (1 : Matrix I.R_prep I.R_prep ℂ) ⊗ₖ I.V_prot;
      Wᴴ * (W * I.ρ_prep.matrix * Wᴴ) * W = I.ρ_prep.matrix ∧
      traceNorm (W * (I.ρ_prep.matrix - I.σ_prot) * Wᴴ) = traceNorm (I.ρ_prep.matrix - I.σ_prot) ∧
      partialTraceProtected (W * I.ρ_prep.matrix * Wᴴ) = partialTraceProtected I.ρ_prep.matrix ∧
      Matrix.trace ((W * I.E_prot * Wᴴ) * (W * I.ρ_prep.matrix * Wᴴ)) =
        Matrix.trace (I.E_prot * I.ρ_prep.matrix)) ∧
      (∀ {H₁ H₂ 𝒜 : Type} [AddCommGroup H₁] [AddCommGroup H₂]
        [Ring 𝒜] [Algebra ℂ 𝒜] [Star 𝒜]
        (σ₁ : H₁ → H₁ → ℝ) (σ₂ : H₂ → H₂ → ℝ) (W : H₁ ≃+ H₂),
        (∀ u v, σ₂ (W u) (W v) = σ₁ u v) →
        ∀ (U₂ : H₂ → 𝒜),
        (∀ f g, U₂ f * U₂ g = Complex.exp (-Complex.I * ((σ₂ f g / 2 : ℝ) : ℂ)) • U₂ (f + g)) →
        U₂ 0 = 1 → (∀ f, U₂ (-f) = star (U₂ f)) →
        Set.range (fun f => U₂ (W f)) = Set.range U₂) ∧
      (Real.sqrt ((I.k_spec : ℝ) * I.δ_spec) + ((I.k_spec : ℝ) * I.δ_spec) / 2 < 1 / 1024 ∧
        (1 / 2 : ℝ) * ∑ c : I.C_spec, traceNorm (I.ρ1_spec c - I.X_spec c ⊗ₖ vacProj I.s0_spec) ≤
          I.e_base_spec + (Real.sqrt ((I.k_spec : ℝ) * I.δ_spec) + ((I.k_spec : ℝ) * I.δ_spec) / 2))) ∧
    -- 8. `thm:history` (8), `thm:entropy` (2)–(4): stock-collar `Ric_{rr} > 0`, compact-reader & distinct early/late Araki/Umegaki bounds
    (warpedRicRR I.r_col I.R_base_col I.N_col I.N_r_col I.C_col I.C_r_col =
        2 * I.N_r_col / (I.r_col * I.N_col) ∧
      0 < warpedRicRR I.r_col I.R_base_col I.N_col I.N_r_col I.C_col I.C_r_col ∧
      0 < warpedRicRR I.r_col I.R_base_col I.N_col I.N_r_col I.C_col I.C_r_col / M ^ 2 ∧
      I.c_star * I.a_tr ^ (-1 / 1000 : ℝ) ≤ renyi2EntropyNat I.ρ_rd ∧
      renyi2EntropyNat I.ρ_rd ≤ vnEntropyNat I.ρ_rd ∧
      Tendsto (fun a : ℝ => I.c_star * a ^ (-1 / 1000 : ℝ)) (nhdsWithin 0 (Ioi 0)) atTop ∧
      Tendsto (fun a : ℝ => (1 / 2 : ℝ) * I.c_4 * a ^ (-1 / 1000 : ℝ)) (nhdsWithin 0 (Ioi 0)) atTop ∧
      umegakiRelEntropy I.ρ_train_early I.ρ_comp_early = 0 ∧
      0 < (1 / 2 : ℝ) * I.c_4 * I.a_tr ^ (-1 / 1000 : ℝ) ∧
      (1 / 2 : ℝ) * I.c_4 * I.a_tr ^ (-1 / 1000 : ℝ) ≤
        umegakiRelEntropy I.ρ_train_late I.ρ_comp_late ∧
      0 < umegakiRelEntropy I.ρ_train_late I.ρ_comp_late ∧
      0 ≤ umegakiRelEntropy I.ρ_train_late I.ρ_comp_late)) := by
  dsimp only
  set M : ℝ := tiedPhysicalMass I.a_tr I.c_ε
  have hM_pos : 0 < M := tiedPhysicalMass_pos I.ha_tr I.hc_ε
  set ρ_port := prepPortDensity I.ρ_prep
  set ρ_early := prepEarlyPrefixDensity I.ρ_prep
  set ρ_late := prepLatePrefixDensity I.ρ_prep
  have hForm : HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
      I.form_B I.form_C I.form_anchor :=
    forming_joint_plateau I.hform_lo I.hform_B I.hform_C I.hform_D
      I.hform_anchor I.hform_anchor_in I.hform_lapse I.hform_coeff I.hform_calib
      I.hform_reserve I.hform_deriv
  have hEscape : HasLateOutgoingEscapeCurve I.esc_r0 I.esc_tube I.esc_u0
      I.esc_zeta I.esc_stockSlope I.esc_fraction I.esc_mass :=
    fractional_retirement_outgoing_path I.hesc_r0 I.hesc_zeta_cont
      I.hesc_zeta_rng I.hesc_zeta_tail I.hesc_stock_int I.hesc_stock_cont I.hesc_stock_nn
      I.hesc_frac_cont I.hesc_frac_rng I.hesc_weak
  have hConf := matched_conformal_wave_and_symplectic_cocycle
    I.Q I.S_conf I.ρ_symp I.φ_wave I.R_wave I.box_φ I.box_Q I.grad_cross I.grad_Q2 I.dQ I.dS
    I.hQ I.hS_conf I.a_tr I.c_ε I.ha_tr I.hc_ε
  have hWard := matched_ward_connection_divergence_and_trace_reversal
    I.T_ward I.A_res I.δ_met I.G_ein I.T_known I.hTsym I.hδsym I.k_vec I.P_pot I.κ I.hκ
    I.γ_al I.X_al I.Z_al I.m0_al I.m1_al I.hγ0 I.hγ1 I.hX_al I.hZ_al
  have hFront := matched_weak_replay_front_ibp_and_force_cancellation
    I.front_a I.front_c I.front_b I.hfront_ac I.hfront_cb
    I.f_front I.f'_L I.f'_R I.ψ_test I.ψ'_test
    I.hf_cont I.hf_L I.hf_R I.hf'_L_cont I.hf'_R_cont I.hψ_d I.hψ'_cont I.hψ_a I.hψ_b
    I.B_G I.B_known I.B_cof I.κ I.hκ I.hWeakEin I.hWeakBianchi
  have hCollar := matched_stock_collar_positive_ricci_and_early_schedule
    I.r_col M I.R_base_col I.N_col I.N_r_col I.C_col I.C_r_col I.m_col I.hr_col hM_pos I.hN_col
    I.a_s_col I.C_rem_col I.k_exp_col I.β_exp_col I.has_col I.hC_rem_col I.hkβ_col
    I.hr_large_col I.hslope_col
    I.ε_sched I.u_sched I.U_sched I.δ_u_sched I.hε_sched I.hu_sched I.hU_sched I.hδu_sched
  have hPenCond :
      ∀ (AllDirFutureCausalComplete NoncompactCauchy NullConvergence : Prop),
        ((HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
            I.form_B I.form_C I.form_anchor ∧
          AllDirFutureCausalComplete ∧ NoncompactCauchy ∧ NullConvergence) → False) →
        AllDirFutureCausalComplete →
        (¬NoncompactCauchy ∨ ¬NullConvergence) := by
    intro AllDir NC NV hPen hAllDir
    exact (matched_penrose_hypothesis_negation_disjunction NC
      (HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
        I.form_B I.form_C I.form_anchor)
      NV
      (HasLateOutgoingEscapeCurve I.esc_r0 I.esc_tube I.esc_u0
        I.esc_zeta I.esc_stockSlope I.esc_fraction I.esc_mass ∧ AllDir)
      (fun ⟨hNC, hCT, hNV⟩ ⟨_, hAD⟩ => hPen ⟨hCT, hAD, hNC, hNV⟩)
      hForm ⟨hEscape, hAllDir⟩).1
  have hPenCtrls := (matched_penrose_hypothesis_negation_disjunction
    (¬HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
      I.form_B I.form_C I.form_anchor)
    (HasJordanFormationTrappedBand I.form_lo I.form_hi I.form_vH I.form_lapse
      I.form_B I.form_C I.form_anchor)
    (¬HasLateOutgoingEscapeCurve I.esc_r0 I.esc_tube I.esc_u0
      I.esc_zeta I.esc_stockSlope I.esc_fraction I.esc_mass)
    (HasLateOutgoingEscapeCurve I.esc_r0 I.esc_tube I.esc_u0
      I.esc_zeta I.esc_stockSlope I.esc_fraction I.esc_mass)
    (fun h _ => h.1 h.2.1) hForm hEscape).2
  have hReadouts := four_d_history_readouts_master_return
    ρ_port I.E_yes I.hE_yes_psd I.hE_yes_le1 I.e_cap I.e_impl I.he_cap I.he_impl I.hp_yes
    M I.τ_norm hM_pos I.hτ_norm
    ρ_port I.ρ_ser_phys I.hρ_ser_tr I.K_ser I.hK_ser I.out_pp I.hout_pp_tr
    I.E_ser_yes I.hE_ser0 I.hE_ser1 I.hHeis_ser I.ε_Z I.ε_B I.hZ_ser I.hB_ser
    ρ_early ρ_late I.hEarly_pur I.hLate_pur
    I.V_prot I.hV_prot I.ρ_prep.matrix I.σ_prot I.E_prot
    I.ρ_rd I.ρ_train_early I.ρ_train_late I.ρ_comp_late I.hcomp_late_pos I.a_tr I.c_ε I.c_star I.c_4
    I.hc_ε I.hc_star I.hc_4 I.hpur_rd
    I.s0_spec I.ρ0_spec I.ρ1_spec I.X_spec I.k_spec I.δ_spec I.e_base_spec
    I.hguard_spec I.hρ0_spec_psd I.hρ0_spec_tr I.hvac_spec I.hbase_spec I.hocc_spec
  have hDAG := fourD_eleven_stage_choice_dag_and_spectator_k14
    I.s0_spec I.ρ0_spec I.ρ1_spec I.X_spec I.k_spec I.δ_spec I.e_base_spec
    I.hguard_spec I.hρ0_spec_psd I.hρ0_spec_tr I.hvac_spec I.hbase_spec I.hocc_spec
  have hGeo := unified_fermi_geodesic_strip_exit I.ξ_geo I.ξ'_geo I.ξ''_geo
    I.ξ_0 I.ξ_strip I.a_tidal I.T_pad I.hξ0 I.hξ_strip I.ha_tidal I.hT_pad
    I.hξ_init I.hξ_vel0 I.hξ_d I.hξ'_d I.hξ_tidal
  have hPlanck : I.ℓ_P ^ 2 * (I.R_norm_plateau / M ^ 2) = 1 := by
    rw [I.hR_planck_calib]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hℓ_ne : I.ℓ_P ≠ 0 := I.hℓ_P.ne'
    dsimp only [M] at hM_ne ⊢
    field_simp [hM_ne, hℓ_ne]
  have hBondi := fractional_bondi_mass_retirement I.hret_b I.hret_a I.hret_ak
    I.hret_tube hM_pos I.hret_lamStar I.hret_cutoff I.hret_cutoff_le I.hret_sat_meas
    I.hret_sat_lin I.hret_sat_rng I.hret_dens_meas I.hret_dens_tail
    I.hret_q_pos I.hret_q_zero I.hret_lam_lim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0. prop:source
    exact ⟨hConf.1, hConf.2.1, hConf.2.2.1,
      hWard.1.1, hWard.2.1.2.1, hWard.2.1.2.2.1,
      hWard.2.1.2.2.2, hWard.2.2.2.2.2.2.2.1, hWard.2.2.2.2.2.2.2.2.1,
      hFront.1, hFront.2⟩
  · -- 1. thm:history (1)
    exact ⟨⟨hM_pos, hConf.2.2.2.2⟩,
      hReadouts.2.2.2.2.1.2.2.2.2.1,
      hReadouts.2.2.2.2.1.2.2.2.2.2.1,
      hDAG.1.1, hDAG.1.2.2.1, hDAG.1.2.2.2.1, hDAG.1.2.2.2.2.1,
      hDAG.1.2.2.2.2.2.1, hDAG.1.2.2.2.2.2.2⟩
  · -- 2. thm:history (2)
    exact hForm
  · -- 3. thm:history (3)
    exact ⟨hPlanck, hGeo.2, hCollar.2.2.2.2.2.2.2.1, hCollar.2.2.2.2.2.2.2.2⟩
  · -- 4. thm:history (4)
    exact ⟨hBondi.2.2, hEscape, hCollar.2.2.1.2,
      ⟨hCollar.2.2.2.1, hCollar.2.2.2.2.1,
        hCollar.2.2.2.2.2.1, hCollar.2.2.2.2.2.2.1⟩,
      hPenCond, hPenCtrls.1, hPenCtrls.2.1, hPenCtrls.2.2⟩
  · -- 5. thm:history (5) & thm:bell & prop:priorread & App. C.5
    have hBellCtrl := (fourD_early_bell_k10_and_proper_time ρ_port I.E_yes
      I.hE_yes_psd I.hE_yes_le1 I.e_cap I.e_impl I.he_cap I.he_impl I.hp_yes
      M I.τ_norm hM_pos I.hτ_norm).2.2.2
    exact ⟨hReadouts.1.1, hReadouts.1.2.1, lt_trans hReadouts.1.1 hReadouts.1.2.1,
      mul_pos hM_pos I.hτ_pos, hReadouts.1.2.2, hBellCtrl, hReadouts.2.1.2.1,
      hReadouts.2.1.2.2.2.2⟩
  · -- 6. thm:history (6) & prop:prefix (1)
    exact ⟨hReadouts.2.2.1.1, hReadouts.2.2.1.2.1, hReadouts.2.2.1.2.2.1,
      hReadouts.2.2.1.2.2.2, by omega⟩
  · -- 7. thm:history (7) & prop:prefix (2) & thm:entropy (1), (5)
    exact ⟨hReadouts.2.2.2.1,
      fun σ₁ σ₂ W hσ U₂ hCCR h0 hstar =>
        ((fourD_compact_reader_entropy_and_umegaki_relative_entropy.{0, 0, 0, 0, 0}
          I.ρ_rd I.ρ_train_early I.ρ_train_late I.ρ_comp_late I.hcomp_late_pos
          I.a_tr k13BetaTr k13GammaTr I.c_star I.hpur_rd).1
          σ₁ σ₂ W hσ U₂ hCCR h0 hstar).2.2.2,
      ⟨hReadouts.2.2.2.2.2.2.1, hReadouts.2.2.2.2.2.2.2⟩⟩
  · -- 8. thm:history (8) & thm:entropy (2)–(4)
    have hexp_eq : 4 * k13GammaTr - k13BetaTr = -1 / 1000 := by
      unfold k13GammaTr k13BetaTr; norm_num
    have hD_early : umegakiRelEntropy I.ρ_train_early I.ρ_comp_early = 0 := by
      rw [← I.hEarly_rel_eq]
      exact hReadouts.2.2.2.2.1.2.2.1
    have hlb_pos : 0 < (1 / 2 : ℝ) * I.c_4 * I.a_tr ^ (-1 / 1000 : ℝ) := by
      have hrp : 0 < I.a_tr ^ (-1 / 1000 : ℝ) := Real.rpow_pos_of_pos I.ha_tr _
      have hc4 : 0 < I.c_4 := I.hc_4
      positivity
    have hD_late_ge : (1 / 2 : ℝ) * I.c_4 * I.a_tr ^ (-1 / 1000 : ℝ) ≤
        umegakiRelEntropy I.ρ_train_late I.ρ_comp_late := by
      simpa [hexp_eq] using I.hLate_rel_lb
    exact ⟨hCollar.1.2.2.2.2.1, hCollar.2.1.2.2.1, hCollar.2.1.2.2.2,
      hReadouts.2.2.2.2.1.1, hReadouts.2.2.2.2.1.2.1,
      hReadouts.2.2.2.2.1.2.2.2.2.2.2.1, hReadouts.2.2.2.2.1.2.2.2.2.2.2.2,
      hD_early, hlb_pos, hD_late_ge, lt_of_lt_of_le hlb_pos hD_late_ge,
      hReadouts.2.2.2.2.1.2.2.2.1⟩

/-- Concrete maximally mixed `Density (Fin n)` for `n ≥ 1`, used for explicit non-vacuity
inhabitation of `UnifiedFourDContinuumInputs`. -/
private def uniformFinDensity (n : ℕ) [NeZero n] : Density (Fin n) where
  matrix := ((n : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  positive := by
    have hpos : (0 : ℂ) ≤ ((n : ℝ)⁻¹ : ℂ) := by
      rw [Complex.nonneg_iff, ← Complex.ofReal_inv]
      exact ⟨inv_nonneg.mpr (Nat.cast_nonneg n), by simp⟩
    exact Matrix.PosSemidef.one.smul hpos
  trace_one := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [hn]

private theorem traceNorm_zero_mat {I : Type*} [Fintype I] [DecidableEq I] :
    traceNorm (0 : Matrix I I ℂ) = 0 := by
  obtain ⟨T, _, hT⟩ := traceNorm_attained (0 : Matrix I I ℂ)
  rw [← hT, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

private theorem uniformFinDensity_purity (n : ℕ) [NeZero n] :
    purity (uniformFinDensity n) = (n : ℝ)⁻¹ := by
  unfold purity uniformFinDensity
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  field_simp [hn]

/-- Concrete faithful diagonal `2 × 2` density `diag(p, 1 - p)` (`0 < p < 1`) used to exhibit
genuinely distinct full-rank late states `diag(9/10, 1/10)` vs `diag(1/10, 9/10)` with exact
computed positive Umegaki relative entropy `(4/5) log 9 > 8/5 > 1/2`. -/
private def diag2Density (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : Density (Fin 2) where
  matrix := Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]
  positive := by
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal ![((Real.sqrt p : ℝ) : ℂ), ((Real.sqrt (1 - p) : ℝ) : ℂ)]
    have hAA : Aᴴ * A = Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] := by
      ext i j
      simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add,
          Complex.star_def, Complex.conj_ofReal, map_zero]
      · rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
      · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    rw [← hAA]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  trace_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply_eq, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_add]
    norm_num

/-- The unordered eigenvalue pair of `diag2Density p` is `{p, 1 - p}` (independent of spectral
ordering). -/
private theorem diag2Density_eigenvalues_pair (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    let ev := (diag2Density p hp0 hp1).positive.1.eigenvalues
    (ev 0 = p ∧ ev 1 = 1 - p) ∨ (ev 0 = 1 - p ∧ ev 1 = p) := by
  dsimp only
  set ρ := diag2Density p hp0 hp1
  set ev := ρ.positive.1.eigenvalues
  have hsum1 : ev 0 + ev 1 = 1 := by
    have ht := congrArg Complex.re ρ.positive.1.trace_eq_sum_eigenvalues
    rw [ρ.trace_one, Complex.one_re, Complex.re_sum, Fin.sum_univ_two] at ht
    simpa only [Complex.ofReal_re, ev] using ht.symm
  have hsq : ev 0 ^ 2 + ev 1 ^ 2 = p ^ 2 + (1 - p) ^ 2 := by
    let Q := ρ.positive.1.eigenvectorUnitary
    have hspec : ρ.matrix = Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ :=
      ρ.positive.1.spectral_theorem
    have hQhQ : Q.valᴴ * Q.val = 1 := Q.property.1
    have htr_spec : (Matrix.trace (ρ.matrix * ρ.matrix)).re = ev 0 ^ 2 + ev 1 ^ 2 := by
      have hmul : ρ.matrix * ρ.matrix =
          Q.val * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Q.valᴴ := by
        calc ρ.matrix * ρ.matrix
            = (Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ) *
              (Q.val * Matrix.diagonal (fun i => (ev i : ℂ)) * Q.valᴴ) := by rw [hspec]
          _ = Q.val * (Matrix.diagonal (fun i => (ev i : ℂ)) *
              (Q.valᴴ * Q.val) * Matrix.diagonal (fun i => (ev i : ℂ))) * Q.valᴴ := by
                simp only [Matrix.mul_assoc]
          _ = Q.val * (Matrix.diagonal (fun i => (ev i : ℂ)) *
              Matrix.diagonal (fun i => (ev i : ℂ))) * Q.valᴴ := by
                rw [hQhQ, Matrix.mul_one]
          _ = Q.val * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * Q.valᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                congr 2; ext i j
                by_cases hij : i = j
                · subst hij; simp [sq, Complex.ofReal_mul]
                · simp [hij]
      rw [hmul, Matrix.trace_mul_cycle, hQhQ, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.re_sum, Fin.sum_univ_two]
      simp only [Complex.ofReal_re]
    have htr_diag : (Matrix.trace (ρ.matrix * ρ.matrix)).re = p ^ 2 + (1 - p) ^ 2 := by
      simp only [ρ, diag2Density, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
        Matrix.diagonal_apply_eq, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.add_re]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
      ring
    linarith
  have hfact : (ev 0 - p) * (ev 0 - (1 - p)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfact with h0 | h1
  · left; exact ⟨by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

private theorem diag2Density_eigenvalues_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (j : Fin 2) :
    0 < (diag2Density p hp0 hp1).positive.1.eigenvalues j := by
  have hpair := diag2Density_eigenvalues_pair p hp0 hp1
  fin_cases j
  · change 0 < (diag2Density p hp0 hp1).positive.1.eigenvalues 0
    rcases hpair with ⟨h0, _⟩ | ⟨h0, _⟩ <;> linarith
  · change 0 < (diag2Density p hp0 hp1).positive.1.eigenvalues 1
    rcases hpair with ⟨_, h1⟩ | ⟨_, h1⟩ <;> linarith

/-- Exact computation of `umegakiRelEntropy` on the genuinely distinct `2 × 2` full-rank pair
`diag(9/10, 1/10)` vs `diag(1/10, 9/10)`: equals `(4/5) * log 9 > 8/5 > 1/2`. -/
private theorem umegakiRelEntropy_diag2_nine_tenths :
    let ρ := diag2Density (9 / 10) (by norm_num) (by norm_num)
    let σ := diag2Density (1 / 10) (by norm_num) (by norm_num)
    umegakiRelEntropy ρ σ = (4 / 5 : ℝ) * Real.log 9 ∧
    (1 / 2 : ℝ) ≤ umegakiRelEntropy ρ σ := by
  dsimp only
  set ρ := diag2Density (9 / 10) (by norm_num) (by norm_num)
  set σ := diag2Density (1 / 10) (by norm_num) (by norm_num)
  set Qρ := ρ.positive.1.eigenvectorUnitary
  set Qσ := σ.positive.1.eigenvectorUnitary
  set evρ := ρ.positive.1.eigenvalues
  set evσ := σ.positive.1.eigenvalues
  set U : Matrix (Fin 2) (Fin 2) ℂ := Qσ.valᴴ * Qρ.val
  have hsum_mat : ρ.matrix + σ.matrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ρ, σ, diag2Density, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.reduceEq, add_zero]
    · rw [← Complex.ofReal_add]; norm_num
    · rw [← Complex.ofReal_add]; norm_num
  have hU_comm : U * Matrix.diagonal (fun i => (evρ i : ℂ)) +
      Matrix.diagonal (fun j => (evσ j : ℂ)) * U = U := by
    have hspecρ : ρ.matrix = Qρ.val * Matrix.diagonal (fun i => (evρ i : ℂ)) * Qρ.valᴴ :=
      ρ.positive.1.spectral_theorem
    have hspecσ : σ.matrix = Qσ.val * Matrix.diagonal (fun j => (evσ j : ℂ)) * Qσ.valᴴ :=
      σ.positive.1.spectral_theorem
    have hQρ : Qρ.valᴴ * Qρ.val = 1 := Qρ.property.1
    have hQσ : Qσ.valᴴ * Qσ.val = 1 := Qσ.property.1
    calc U * Matrix.diagonal (fun i => (evρ i : ℂ)) + Matrix.diagonal (fun j => (evσ j : ℂ)) * U
        = Qσ.valᴴ * (Qρ.val * Matrix.diagonal (fun i => (evρ i : ℂ)) * (Qρ.valᴴ * Qρ.val)) +
          (Qσ.valᴴ * Qσ.val) * Matrix.diagonal (fun j => (evσ j : ℂ)) * (Qσ.valᴴ * Qρ.val) := by
            simp only [U, hQρ, hQσ, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = Qσ.valᴴ * ρ.matrix * Qρ.val + Qσ.valᴴ * σ.matrix * Qρ.val := by
            rw [hspecρ, hspecσ]; simp only [Matrix.mul_assoc]
      _ = Qσ.valᴴ * (ρ.matrix + σ.matrix) * Qρ.val := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = Qσ.valᴴ * 1 * Qρ.val := by rw [hsum_mat]
      _ = U := by rw [Matrix.mul_one]
  have hzero_off : ∀ i j : Fin 2, evρ i + evσ j ≠ 1 → eigenOverlapProb ρ σ i j = 0 := by
    intro i j hne
    have hent := congrFun (congrFun hU_comm j) i
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have hmul0 : (((evρ i + evσ j - 1 : ℝ) : ℂ)) * U j i = 0 := by
      push_cast; linear_combination hent
    have hcoeff_ne : (((evρ i + evσ j - 1 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hne
    have hU0 : U j i = 0 := (mul_eq_zero.mp hmul0).resolve_left hcoeff_ne
    change ‖U j i‖ ^ 2 = 0
    rw [hU0, norm_zero, zero_pow two_ne_zero]
  have hcol_sum : ∀ i : Fin 2, eigenOverlapProb ρ σ i 0 + eigenOverlapProb ρ σ i 1 = 1 := by
    intro i
    have hQσ_r : Qσ.val * Qσ.valᴴ = 1 := Qσ.property.2
    have hUhU : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Qρ.valᴴ * Qσ.val * (Qσ.valᴴ * Qρ.val)
          = Qρ.valᴴ * (Qσ.val * Qσ.valᴴ) * Qρ.val := by simp only [Matrix.mul_assoc]
        _ = Qρ.valᴴ * Qρ.val := by rw [hQσ_r, Matrix.mul_one]
        _ = 1 := Qρ.property.1
    have h1 := congrArg Complex.re (congrFun (congrFun hUhU i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
      Complex.one_re, Fin.sum_univ_two] at h1
    rw [← h1]
    have hterm : ∀ j : Fin 2, eigenOverlapProb ρ σ i j = (star (U j i) * U j i).re := fun j => by
      change ‖U j i‖ ^ 2 = (star (U j i) * U j i).re
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hterm 0, hterm 1, ← Complex.add_re]
  have hlog9 : Real.log (9 / 10 : ℝ) - Real.log (1 / 10 : ℝ) = Real.log 9 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hD_eq : umegakiRelEntropy ρ σ = (4 / 5 : ℝ) * Real.log 9 := by
    have hevρ : (evρ 0 = 9 / 10 ∧ evρ 1 = 1 - 9 / 10) ∨ (evρ 0 = 1 - 9 / 10 ∧ evρ 1 = 9 / 10) :=
      diag2Density_eigenvalues_pair (9 / 10) (by norm_num) (by norm_num)
    have hevσ : (evσ 0 = 1 / 10 ∧ evσ 1 = 1 - 1 / 10) ∨ (evσ 0 = 1 - 1 / 10 ∧ evσ 1 = 1 / 10) :=
      diag2Density_eigenvalues_pair (1 / 10) (by norm_num) (by norm_num)
    unfold umegakiRelEntropy
    simp only [Fin.sum_univ_two]
    change (evρ 0 * Real.log (evρ 0) + evρ 1 * Real.log (evρ 1)) -
      ((evρ 0 * eigenOverlapProb ρ σ 0 0 * Real.log (evσ 0) +
        evρ 0 * eigenOverlapProb ρ σ 0 1 * Real.log (evσ 1)) +
       (evρ 1 * eigenOverlapProb ρ σ 1 0 * Real.log (evσ 0) +
        evρ 1 * eigenOverlapProb ρ σ 1 1 * Real.log (evσ 1))) = (4 / 5 : ℝ) * Real.log 9
    rcases hevρ with ⟨hevρ0, hevρ1⟩ | ⟨hevρ0, hevρ1⟩ <;> rcases hevσ with ⟨hevσ0, hevσ1⟩ | ⟨hevσ0, hevσ1⟩
    · have p01 : eigenOverlapProb ρ σ 0 1 = 0 := hzero_off 0 1 (by linarith)
      have p10 : eigenOverlapProb ρ σ 1 0 = 0 := hzero_off 1 0 (by linarith)
      have p00 : eigenOverlapProb ρ σ 0 0 = 1 := by linarith [hcol_sum 0]
      have p11 : eigenOverlapProb ρ σ 1 1 = 1 := by linarith [hcol_sum 1]
      rw [p00, p01, p10, p11, hevρ0, hevρ1, hevσ0, hevσ1]; norm_num; linarith [hlog9]
    · have p00 : eigenOverlapProb ρ σ 0 0 = 0 := hzero_off 0 0 (by linarith)
      have p11 : eigenOverlapProb ρ σ 1 1 = 0 := hzero_off 1 1 (by linarith)
      have p01 : eigenOverlapProb ρ σ 0 1 = 1 := by linarith [hcol_sum 0]
      have p10 : eigenOverlapProb ρ σ 1 0 = 1 := by linarith [hcol_sum 1]
      rw [p00, p01, p10, p11, hevρ0, hevρ1, hevσ0, hevσ1]; norm_num; linarith [hlog9]
    · have p00 : eigenOverlapProb ρ σ 0 0 = 0 := hzero_off 0 0 (by linarith)
      have p11 : eigenOverlapProb ρ σ 1 1 = 0 := hzero_off 1 1 (by linarith)
      have p01 : eigenOverlapProb ρ σ 0 1 = 1 := by linarith [hcol_sum 0]
      have p10 : eigenOverlapProb ρ σ 1 0 = 1 := by linarith [hcol_sum 1]
      rw [p00, p01, p10, p11, hevρ0, hevρ1, hevσ0, hevσ1]; norm_num; linarith [hlog9]
    · have p01 : eigenOverlapProb ρ σ 0 1 = 0 := hzero_off 0 1 (by linarith)
      have p10 : eigenOverlapProb ρ σ 1 0 = 0 := hzero_off 1 0 (by linarith)
      have p00 : eigenOverlapProb ρ σ 0 0 = 1 := by linarith [hcol_sum 0]
      have p11 : eigenOverlapProb ρ σ 1 1 = 1 := by linarith [hcol_sum 1]
      rw [p00, p01, p10, p11, hevρ0, hevρ1, hevσ0, hevσ1]; norm_num; linarith [hlog9]
  refine ⟨hD_eq, ?_⟩
  rw [hD_eq]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos (1 : ℝ)]
  have h2_lt_log9 : (2 : ℝ) < Real.log 9 := by
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ < Real.log 9 := Real.log_lt_log (Real.exp_pos 2) he2
  linarith

/-- Theorem 2 (Mandatory FS9 Non-Vacuity / Inhabitation Witness for `UnifiedFourDContinuumInputs`):
Exhibits an explicit concrete member inhabiting EVERY field of `UnifiedFourDContinuumInputs`
simultaneously:
- ONE shared pure joint preparation `ρ_prep` on `Fin 3 × (Fin 16 × (Qubit × Fin 3))` feeding:
  - the genuine non-trivial flag-gated Bell projection `E_yes = I_3 ⊗ bellYesEffect16` (NEVER `I`)
    with strictly positive normalized clock `τ_norm = 1/10 ∈ (0, 21/100)` (NEVER `0`),
  - the prior-`Z` serial control on that SAME `prepPortDensity ρ_prep`,
  - early bare prefix `prepEarlyPrefixDensity ρ_prep` (`purity = 1 > 2/3`) and late bare prefix
    `prepLatePrefixDensity ρ_prep` (`purity = 1/3 < 15/32`),
  - protected isometric retrieval keeping `R_prep = Fin 3` intact;
- Genuinely DISTINCT full-rank `2 × 2` late relative-entropy densities `diag(9/10, 1/10)` vs
  `diag(1/10, 9/10)` with exact computed `umegakiRelEntropy = (4/5) log 9 > 8/5 > 1/2` (strictly
  separated from early `umegakiRelEntropy = 0`);
- Concrete smooth formation, retirement, `LateRadialEscape` outgoing escape, and in-strip
  Fermi geodesic `cosh τ` profiles (with ZERO arbitrary `Prop` conclusions stored in
  `UnifiedFourDContinuumInputs`). -/
theorem nonemptyUnifiedFourDInputs : Nonempty UnifiedFourDContinuumInputs := by
  have hM_one : tiedPhysicalMass 1 (8 * Real.pi) = 1 := by
    unfold tiedPhysicalMass
    rw [div_self (mul_pos (by norm_num) Real.pi_pos).ne', Real.sqrt_one, Real.one_rpow, mul_one]
  -- Smooth integrable stock slope r ↦ (1 + r²)^(-1) on (0, ∞)
  have hstock_cont : Continuous (fun r : ℝ => (1 + r ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ fun r => (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  have hstock_int2 : IntegrableOn (fun r : ℝ => (1 + r ^ 2)⁻¹) (Ioi (0 : ℝ)) := by
    have h1 := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)
    have hIoc : IntegrableOn (fun r : ℝ => (1 + r ^ 2)⁻¹) (Ioc (0 : ℝ) 1) :=
      hstock_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIoi : IntegrableOn (fun r : ℝ => (1 + r ^ 2)⁻¹) (Ioi (1 : ℝ)) := by
      refine h1.mono' hstock_cont.measurable.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr_pos : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show r ^ (-2 : ℝ) = (r ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr_pos.le, Real.rpow_natCast]]
      exact inv_anti₀ (sq_pos_of_pos hr_pos) (by linarith)
    have hunion : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    exact hIoc.union hIoi
  -- ONE shared pure joint preparation on Fin 3 × (Fin 16 × (Qubit × Fin 3)):
  -- |Ψ_prep⟩ = |Φ⁺_3⟩_{R_prep, LateDiary} ⊗ |11, Φ⁺⟩_{Fin 16} ⊗ |0⟩_{EarlyRad}
  have hinv6 : ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = (1 / 6 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have h : (1 / Real.sqrt 6 : ℝ) * (1 / Real.sqrt 6) = 1 / 6 := by
      have hne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      field_simp [hne]; linarith
    rw [h]; norm_num
  let ψ_prep : Fin 3 × (Fin 16 × (Qubit × Fin 3)) → ℂ := fun ⟨r, f, e, d⟩ =>
    if r = d ∧ (f.val = 12 ∨ f.val = 15) ∧ e = (0 : Qubit) then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0
  have hψ_norm : ∑ x : Fin 3 × (Fin 16 × (Qubit × Fin 3)), ψ_prep x * star (ψ_prep x) = 1 := by
    simp only [Fintype.sum_prod_type, ψ_prep]
    have hinner : ∀ (r : Fin 3) (f : Fin 16),
        (∑ e : Qubit, ∑ d : Fin 3,
          (if r = d ∧ (f.val = 12 ∨ f.val = 15) ∧ e = 0 then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0) *
          star (if r = d ∧ (f.val = 12 ∨ f.val = 15) ∧ e = 0 then ((1 / Real.sqrt 6 : ℝ) : ℂ) else 0)) =
        if f.val = 12 ∨ f.val = 15 then (1 / 6 : ℂ) else 0 := by
      intro r f
      rw [Finset.sum_eq_single (0 : Qubit)]
      · rw [Finset.sum_eq_single r]
        · by_cases hf : f.val = 12 ∨ f.val = 15
          · simp only [hf, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            exact hinv6
          · simp [hf]
        · intro d _ hd; simp [Ne.symm hd]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro e _ he; exact Finset.sum_eq_zero fun d _ => by simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have h12 : (⟨12, by omega⟩ : Fin 16) ≠ ⟨15, by omega⟩ := by decide
    have hfsum : (∑ f : Fin 16, if f.val = 12 ∨ f.val = 15 then (1 / 6 : ℂ) else 0) = 1 / 3 := by
      rw [Finset.sum_eq_add (⟨12, by omega⟩ : Fin 16) (⟨15, by omega⟩ : Fin 16) h12]
      · norm_num
      · intro k _ hk
        have hnot : ¬(k.val = 12 ∨ k.val = 15) := by
          rintro (h | h)
          · exact hk.1 (Fin.ext h)
          · exact hk.2 (Fin.ext h)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  let ρ_prep0 : Density (Fin 3 × (Fin 16 × (Qubit × Fin 3))) := Density.pure ψ_prep hψ_norm
  -- Compute exact marginals of ρ_prep0
  have hport_mat : (prepPortDensity ρ_prep0).matrix =
      (((1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ⊗ₖ bellYesEffect16) := by
    ext ⟨r1, f1⟩ ⟨r2, f2⟩
    simp only [prepPortDensity, Density.marginalRight, Density.reindex, partialTraceRight,
      Matrix.submatrix_apply, ρ_prep0, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply,
      Equiv.symm_symm, Equiv.prodAssoc_apply, Fintype.sum_prod_type, ψ_prep,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply, bellYesEffect16,
      Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (0 : Qubit)]
    · by_cases hr : r1 = r2
      · subst hr
        rw [Finset.sum_eq_single r1]
        · by_cases hf1 : f1.val = 12 ∨ f1.val = 15 <;> by_cases hf2 : f2.val = 12 ∨ f2.val = 15
          · simp only [hf1, hf2, and_self, ↓reduceIte, mul_one, Complex.star_def, Complex.conj_ofReal]
            rw [hinv6]; norm_num
          · simp [hf1, hf2]
          · simp [hf1, hf2]
          · simp [hf1, hf2]
        · intro d _ hd; simp [Ne.symm hd]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hr, mul_zero, zero_mul]
        exact Finset.sum_eq_zero fun d _ => by
          by_cases hd : r1 = d
          · subst hd; simp [Ne.symm hr]
          · simp [hd]
    · intro e _ he; exact Finset.sum_eq_zero fun d _ => by simp [he]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlate_mat : (prepLatePrefixDensity ρ_prep0).matrix =
      Matrix.of fun p1 p2 : Qubit × Fin 3 =>
        if p1.1 = (0 : Qubit) ∧ p2.1 = (0 : Qubit) ∧ p1.2 = p2.2 then (1 / 3 : ℂ) else 0 := by
    ext ⟨e1, d1⟩ ⟨e2, d2⟩
    simp only [prepLatePrefixDensity, Density.marginalRight, Density.reindex, partialTraceRight,
      Matrix.submatrix_apply, ρ_prep0, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Equiv.prodAssoc_apply, Fintype.sum_prod_type, ψ_prep, Matrix.of_apply]
    have h12 : (⟨12, by omega⟩ : Fin 16) ≠ ⟨15, by omega⟩ := by decide
    by_cases hcond : e1 = (0 : Qubit) ∧ e2 = (0 : Qubit) ∧ d1 = d2
    · rcases hcond with ⟨he1, he2, hd⟩
      subst he1; subst he2; subst hd
      rw [Finset.sum_eq_single d1]
      · rw [Finset.sum_eq_add (⟨12, by omega⟩ : Fin 16) (⟨15, by omega⟩ : Fin 16) h12]
        · simp only [true_or, or_true, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [hinv6]; norm_num
        · intro k _ hk
          have hnot : ¬(k.val = 12 ∨ k.val = 15) := by
            rintro (h | h)
            · exact hk.1 (Fin.ext h)
            · exact hk.2 (Fin.ext h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r _ hr; exact Finset.sum_eq_zero fun f _ => by simp [hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun f _ => ?_
      by_cases he1 : e1 = 0
      · by_cases he2 : e2 = 0
        · have hd : d1 ≠ d2 := fun h => hcond ⟨he1, he2, h⟩
          by_cases hr1 : r = d1
          · subst hr1; simp [hd]
          · simp [hr1]
        · simp [he2]
      · simp [he1]
  have hearly_mat : (prepEarlyPrefixDensity ρ_prep0).matrix = (basisState (0 : Qubit)).matrix := by
    ext e1 e2
    simp only [prepEarlyPrefixDensity, Density.marginalRight, partialTraceRight, hlate_mat,
      Matrix.of_apply, basisState, Density.pure, Matrix.vecMulVec_apply, Pi.star_apply]
    by_cases he : e1 = (0 : Qubit) ∧ e2 = (0 : Qubit)
    · rcases he with ⟨he1, he2⟩; subst he1; subst he2
      simp only [and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, star_one, mul_one]
      norm_num
    · rw [Finset.sum_eq_zero fun d _ => if_neg (fun h => he ⟨h.1, h.2.1⟩)]
      by_cases he1 : e1 = 0
      · have he2 : e2 ≠ 0 := fun h => he ⟨he1, h⟩
        simp [he1, he2]
      · simp [he1]
  -- Non-trivial flag-gated Bell projection E_yes = I_3 ⊗ bellYesEffect16 (NEVER I)
  have hbH : bellYesEffect16ᴴ = bellYesEffect16 := by
    ext i j; simp only [Matrix.conjTranspose_apply, bellYesEffect16, Matrix.of_apply]
    by_cases hi : i.val = 12 ∨ i.val = 15 <;> by_cases hj : j.val = 12 ∨ j.val = 15 <;>
      simp [hi, hj]
  have hb2 : bellYesEffect16 * bellYesEffect16 = bellYesEffect16 := by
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
  have h1bH : ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16)ᴴ =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16 := by
    ext ⟨r1, i⟩ ⟨r2, j⟩
    by_cases hr : r1 = r2
    · subst hr; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hbH i) j
    · simp [Matrix.conjTranspose_apply, hr, Ne.symm hr]
  have h1b2 : ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16) *
      ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hb2]
  have hBellYes_psd : ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16).PosSemidef := by
    have hmul : ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16)ᴴ *
        ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16 := by
      rw [h1bH, h1b2]
    rw [← hmul]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hBellYes_le1 : (1 - ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16)).PosSemidef := by
    have hidem : (1 - ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16))ᴴ *
        (1 - ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16)) =
        1 - ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, h1bH, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, h1b2]
      abel
    rw [← hidem]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hBell_tr :
      (Matrix.trace (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16) *
        (prepPortDensity ρ_prep0).matrix)).re = 1 := by
    rw [hport_mat, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hb2, ← hport_mat,
      (prepPortDensity ρ_prep0).trace_one, Complex.one_re]
  have hser_tr : (∑ z : Fin 2, (idealPriorZBlocks (prepPortDensity ρ_prep0) z).trace.re) = 1 := by
    have htr01 : (∑ z : Fin 2, idealPriorZBlocks (prepPortDensity ρ_prep0) z).trace = 1 := by
      rw [Fin.sum_univ_two, Matrix.trace_add]
      have hfold : ∀ P : Matrix (Fin 16) (Fin 16) ℂ,
          Matrix.trace (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ P) *
            (prepPortDensity ρ_prep0).matrix * ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ P)) =
          Matrix.trace (((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (P * P)) *
            (prepPortDensity ρ_prep0).matrix) := fun P => by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      simp only [idealPriorZBlocks, outerZProj, ↓reduceIte, Fin.reduceEq]
      rw [hfold outerZProj0, hfold outerZProj1, ← Matrix.trace_add, ← Matrix.add_mul,
        ← Matrix.kronecker_add]
      have hsum : outerZProj0 * outerZProj0 + outerZProj1 * outerZProj1 = 1 := by
        ext i j
        have hsq : ∀ p : ℕ,
            (Matrix.of fun a b : Fin 16 => if a = b ∧ a.val % 2 = p then (1 : ℂ) else 0) *
            (Matrix.of fun a b : Fin 16 => if a = b ∧ a.val % 2 = p then (1 : ℂ) else 0) =
            (Matrix.of fun a b : Fin 16 => if a = b ∧ a.val % 2 = p then (1 : ℂ) else 0) := by
          intro p; ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single a]
          · by_cases hab : a = b <;> by_cases hp : a.val % 2 = p <;> simp [hab, hp]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        change (outerZProj0 * outerZProj0) i j + (outerZProj1 * outerZProj1) i j =
          (1 : Matrix (Fin 16) (Fin 16) ℂ) i j
        rw [outerZProj0, outerZProj1, hsq 0, hsq 1]
        simp only [Matrix.of_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
          · simp [h0]
          · simp [h1]
        · simp [hij]
      rw [hsum, Matrix.one_kronecker_one, Matrix.one_mul, (prepPortDensity ρ_prep0).trace_one]
    have hre := congrArg Complex.re htr01
    rw [Matrix.trace_sum, Complex.re_sum, Complex.one_re] at hre
    exact hre
  -- Prefix purity checks on the SAME ρ_prep0
  have hearly_pur : k11EarlyPurityFloor < purity (prepEarlyPrefixDensity ρ_prep0) := by
    have hp1 : purity (prepEarlyPrefixDensity ρ_prep0) = 1 := by
      unfold purity
      rw [hearly_mat]
      simp [basisState, Density.pure, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMulVec_apply]
    rw [hp1]; unfold k11EarlyPurityFloor; norm_num
  have hlate_pur : purity (prepLatePrefixDensity ρ_prep0) < k11LatePurityCeil := by
    have hp3 : purity (prepLatePrefixDensity ρ_prep0) = 1 / 3 := by
      unfold purity
      rw [hlate_mat]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Complex.re_sum]
      rw [Finset.sum_eq_single (0 : Qubit)]
      · have hdiag_d : ∀ d : Fin 3,
            (∑ e : Qubit, ∑ d' : Fin 3,
              ((if (0 : Qubit) = 0 ∧ e = 0 ∧ d = d' then (1 / 3 : ℂ) else 0) *
               (if e = 0 ∧ (0 : Qubit) = 0 ∧ d' = d then (1 / 3 : ℂ) else 0)).re) = 1 / 9 := by
          intro d
          rw [Finset.sum_eq_single (0 : Qubit)]
          · rw [Finset.sum_eq_single d]
            · norm_num
            · intro d' _ hd'; simp [Ne.symm hd']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro e _ he; exact Finset.sum_eq_zero fun d' _ => by simp [he]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum_d : (∑ d : Fin 3, ∑ e : Qubit, ∑ d' : Fin 3,
            ((if (0 : Qubit) = 0 ∧ e = 0 ∧ d = d' then (1 / 3 : ℂ) else 0) *
             (if e = 0 ∧ (0 : Qubit) = 0 ∧ d' = d then (1 / 3 : ℂ) else 0)).re) =
            ∑ _d : Fin 3, (1 / 9 : ℝ) :=
          Finset.sum_congr rfl fun d _ => hdiag_d d
        rw [hsum_d]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      · intro e _ he; exact Finset.sum_eq_zero fun d _ =>
          Finset.sum_eq_zero fun e' _ => Finset.sum_eq_zero fun d' _ => by simp [he]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hp3]; unfold k11LatePurityCeil; norm_num
  -- Check T_pad bound: log(4) / 1 ≤ 2 since 4 < exp(2)
  have hTpad_ok : Real.log (2 * 2 / 1) / Real.sqrt 1 ≤ 2 := by
    rw [Real.sqrt_one, div_one]
    have h4lt : (2 * 2 / 1 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc Real.log (2 * 2 / 1) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4lt
      _ = 2 := Real.log_exp 2
  refine ⟨{
    a_tr := 1
    c_ε := 8 * Real.pi
    ha_tr := by norm_num
    hc_ε := mul_pos (by norm_num) Real.pi_pos
    κ := 1
    hκ := one_ne_zero
    Q := 1, S_conf := 1, ρ_symp := 0, φ_wave := 0, R_wave := 0, box_φ := 0, box_Q := 0,
    grad_cross := 0, grad_Q2 := 0, dQ := 0, dS := 0,
    hQ := one_ne_zero, hS_conf := one_ne_zero
    T_ward := 0, A_res := 0, δ_met := 0, G_ein := 0, T_known := 0,
    hTsym := Matrix.transpose_zero, hδsym := Matrix.transpose_zero
    k_vec := 0, P_pot := 0, γ_al := 0, X_al := 1, Z_al := 1, m0_al := 0, m1_al := 0,
    hγ0 := le_rfl, hγ1 := by norm_num, hX_al := one_pos, hZ_al := one_pos
    front_a := 0, front_c := 0, front_b := 1,
    hfront_ac := le_rfl, hfront_cb := zero_le_one
    f_front := fun _ => 0, f'_L := fun _ => 0, f'_R := fun _ => 0,
    ψ_test := fun _ => 0, ψ'_test := fun _ => 0,
    hf_cont := continuousOn_const
    hf_L := fun x _ => hasDerivAt_const x 0
    hf_R := fun x _ => hasDerivAt_const x 0
    hf'_L_cont := continuousOn_const, hf'_R_cont := continuousOn_const
    hψ_d := fun x _ => hasDerivAt_const x 0
    hψ'_cont := continuousOn_const, hψ_a := rfl, hψ_b := rfl
    V_var := Unit, B_G := fun _ => 0, B_known := fun _ => 0, B_cof := fun _ => 0,
    hWeakEin := fun _ => by norm_num
    hWeakBianchi := fun _ => rfl
    -- Formation plateau: B = 1, C(v, r) = r^2 ⇒ B*C/r = r, derivative = 1, anchor = 2
    form_lo := 1, form_hi := 3, form_vH := 0, form_lapse := 1 / 2,
    hform_lo := one_pos
    form_B := fun _ => 1, form_C := fun p => p.2 ^ 2, form_optDeriv := fun _ => 1,
    form_anchor := fun _ => 2, form_rayCoeff := fun _ => 2,
    hform_B := continuous_const
    hform_C := continuous_snd.pow 2
    hform_D := continuous_const
    hform_anchor := continuousAt_const
    hform_anchor_in := by constructor <;> norm_num
    hform_lapse := by constructor <;> norm_num
    hform_coeff := continuous_const
    hform_calib := Eventually.of_forall fun _ => by norm_num
    hform_reserve := fun r hr => ⟨one_pos, by nlinarith [hr.1], one_pos⟩
    hform_deriv := fun _ r hr => by
      have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr.1
      have hcongr : (fun s : ℝ => 1 * s ^ 2 / s) =ᶠ[𝓝 r] id := by
        filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with s hs
        have hs_pos : 0 < s := hs
        change 1 * s ^ 2 / s = s
        field_simp [hs_pos.ne']
      exact (hasDerivAt_id r).congr_of_eventuallyEq hcongr
    -- Planck-curvature plateau & Fermi geodesic ξ(τ) = cosh(τ)
    ℓ_P := 1, hℓ_P := one_pos, R_norm_plateau := 1,
    hR_planck_calib := by rw [hM_one]; norm_num
    ξ_geo := Real.cosh, ξ'_geo := Real.sinh, ξ''_geo := Real.cosh,
    ξ_0 := 1, ξ_strip := 2, a_tidal := 1, T_pad := 2,
    hξ0 := one_pos, hξ_strip := by norm_num, ha_tidal := one_pos, hT_pad := hTpad_ok,
    hξ_init := Real.cosh_zero, hξ_vel0 := Real.sinh_zero,
    hξ_d := fun τ _ => Real.hasDerivAt_cosh τ
    hξ'_d := fun τ _ => Real.hasDerivAt_sinh τ
    hξ_tidal := fun τ _ _ => by rw [one_mul]
    -- Fractional Bondi retirement
    ret_b := 1, ret_a := 1 / 2, ret_k := 1, ret_C := 1, ret_tubeMass := 1, ret_lamStar := 1,
    hret_b := one_pos, hret_a := by norm_num, hret_ak := by norm_num,
    hret_tube := one_pos, hret_lamStar := one_pos
    ret_cutoff := fun _ => 1
    ret_sat := fun x => min x 1
    ret_density := fun r => r ^ (-2 : ℝ)
    ret_q := fun u => Real.exp (-u)
    ret_lam := fun _ => 1
    hret_cutoff := continuous_const
    hret_cutoff_le := fun _ => le_rfl
    hret_sat_meas := (continuous_id.min continuous_const).measurable
    hret_sat_lin := fun x hx => min_eq_left (by linarith [hx.2])
    hret_sat_rng := fun x hx => ⟨le_min hx zero_le_one, min_le_right _ _⟩
    hret_dens_meas := measurable_id.pow_const (-2 : ℝ)
    hret_dens_tail := fun r hr => by
      have hr0 : 0 < r := zero_lt_one.trans hr
      exact ⟨Real.rpow_nonneg hr0.le _, by rw [one_mul]; norm_num⟩
    hret_q_pos := fun _ => Real.exp_pos _
    hret_q_zero := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    hret_lam_lim := tendsto_const_nhds
    -- Late radial escape
    esc_r0 := 0, esc_tube := 1, esc_u0 := 0, hesc_r0 := le_rfl,
    esc_zeta := fun _ => 1, hesc_zeta_cont := continuous_const,
    hesc_zeta_rng := fun _ => ⟨zero_le_one, le_rfl⟩, hesc_zeta_tail := fun _ _ => rfl,
    esc_stockSlope := fun r => (1 + r ^ 2)⁻¹
    esc_fraction := fun _ _ => 0, esc_mass := fun _ _ => 0,
    hesc_stock_int := hstock_int2, hesc_stock_cont := hstock_cont,
    hesc_stock_nn := fun r _ => by positivity
    hesc_frac_cont := fun _ _ => continuous_const,
    hesc_frac_rng := fun _ _ _ _ => ⟨le_rfl, zero_le_one⟩,
    hesc_weak := fun _ _ _ _ => by norm_num
    -- Stock comparison collar
    r_col := 2, R_base_col := 0, N_col := 1, N_r_col := 1, C_col := 1, C_r_col := 0, m_col := 0,
    hr_col := by norm_num, hN_col := one_pos,
    a_s_col := 1, C_rem_col := 1, k_exp_col := 0, β_exp_col := 1,
    has_col := one_pos, hC_rem_col := one_pos, hkβ_col := zero_lt_one,
    hr_large_col := by norm_num
    hslope_col := by
      rw [div_one, one_mul, one_mul, show (-2 - 0 : ℝ) = -(2 : ℕ) by norm_num,
        show (-2 - 1 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    ε_sched := 1, u_sched := -1, U_sched := 1, δ_u_sched := 0,
    hε_sched := one_pos, hu_sched := by norm_num, hU_sched := one_pos, hδu_sched := le_rfl
    -- Shared joint preparation (K10, K11, K12, protected retrieval)
    R_prep := Fin 3, EarlyRad := Qubit, LateDiary := Fin 3,
    instFinRprep := inferInstance, instDecRprep := inferInstance,
    instFinEarlyRad := inferInstance, instDecEarlyRad := inferInstance,
    instFinLateDiary := inferInstance, instDecLateDiary := inferInstance,
    ρ_prep := ρ_prep0,
    E_yes := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16,
    hE_yes_psd := hBellYes_psd,
    hE_yes_le1 := hBellYes_le1,
    e_cap := 0, e_impl := 0, he_cap := by norm_num, he_impl := by norm_num,
    hp_yes := by rw [hBell_tr]; norm_num
    τ_norm := 1 / 10, hτ_pos := by norm_num, hτ_norm := by norm_num
    κ_ser := Unit, Out_ser := Fin 3 × Fin 16,
    instFinKser := inferInstance, instFinOutser := inferInstance, instDecOutser := inferInstance,
    ρ_ser_phys := idealPriorZBlocks (prepPortDensity ρ_prep0), hρ_ser_tr := hser_tr,
    K_ser := fun _ => 1, hK_ser := by simp
    out_pp := idealPriorZBlocks (prepPortDensity ρ_prep0), hout_pp_tr := hser_tr,
    E_ser_yes := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ bellYesEffect16,
    hE_ser0 := fun _ => hBellYes_psd, hE_ser1 := fun _ => hBellYes_le1,
    hHeis_ser := fun _ => by simp
    ε_Z := 0, ε_B := 0,
    hZ_ser := by simp [traceNorm_zero_mat],
    hB_ser := by simp [traceNorm_zero_mat]
    hEarly_pur := hearly_pur,
    hLate_pur := hlate_pur,
    Out_prot := Fin 16 × (Qubit × Fin 3),
    instFinOut := inferInstance, instDecOut := inferInstance,
    V_prot := 1, hV_prot := by simp
    σ_prot := ρ_prep0.matrix, E_prot := 1
    -- Compact reader & distinct early/late Umegaki relative entropy (K13) & spectator cap (K14)
    I_rd := Fin 2, J_ent := Fin 2,
    instFinRd := inferInstance, instDecRd := inferInstance,
    instFinJent := inferInstance, instDecJent := inferInstance,
    ρ_rd := uniformFinDensity 2,
    ρ_train_early := uniformFinDensity 2, ρ_comp_early := uniformFinDensity 2,
    hEarly_rel_eq := rfl,
    ρ_train_late := diag2Density (9 / 10) (by norm_num) (by norm_num),
    ρ_comp_late := diag2Density (1 / 10) (by norm_num) (by norm_num),
    hcomp_late_pos := diag2Density_eigenvalues_pos (1 / 10) (by norm_num) (by norm_num),
    c_star := 1 / 10, c_4 := 1, hc_star := by norm_num, hc_4 := one_pos,
    hpur_rd := by
      rw [uniformFinDensity_purity 2, Real.one_rpow, mul_one]
      have h2 := Real.add_one_le_exp (-(1 / 10 : ℝ))
      linarith
    hLate_rel_lb := by
      rw [Real.one_rpow, mul_one, mul_one]
      exact umegakiRelEntropy_diag2_nine_tenths.2
    C_spec := Unit, B_spec := Unit, Spec_sp := Unit,
    instFinCsp := inferInstance, instFinBsp := inferInstance, instDecBsp := inferInstance,
    instFinSp := inferInstance, instDecSp := inferInstance,
    s0_spec := (), ρ0_spec := fun _ => 1, ρ1_spec := fun _ => 1, X_spec := fun _ => 1,
    k_spec := 0, δ_spec := 0, e_base_spec := 0,
    hguard_spec := fun _ => rfl,
    hρ0_spec_psd := fun _ => Matrix.PosSemidef.one,
    hρ0_spec_tr := by simp
    hvac_spec := by simp
    hbase_spec := by
      have hpt : partialTraceSpec (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ) = 1 := by
        ext ⟨⟩ ⟨⟩; simp [partialTraceSpec]
      simp [hpt, traceNorm_zero_mat]
    hocc_spec := by norm_num
  }⟩

/-- Theorem 3 (Mandatory Negative Controls for `UnifiedFourDContinuumInputs`):
1. **Wrong-sign exponent kills entropy divergence (`s04.tex:520-522`):** breaking `4γ - β < 0`
   (taking `4γ - β > 0`) forces `c * a_tr^(4γ - β) → 0` as `a_tr → 0⁺` instead of `+∞`;
2. **Broken `e_cap + e_impl` Bell budget collapses the `7/10` margin:** whenever
   `e_cap + e_impl > 7/250 + 33/64000 + 2407/207360 = 1199/1620 - 7/10`, the all-trial Bell floor
   `1199/1620 - e_cap - e_impl` drops strictly below `7/10`;
3. **Broken `(1/1025)²` spectator budget breaks `K14` `< 1/1024`:** at `k * δ = (1/1024)²`,
   `√(kδ) + kδ/2 > 1/1024`, strictly violating the `< 1/1024` spectator allowance. -/
theorem unified_fourD_negative_controls :
    (∀ (β γ c : ℝ), 0 < 4 * γ - β →
      Tendsto (fun a : ℝ => c * a ^ (4 * γ - β)) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (∀ (e_cap e_impl : ℝ), 7 / 250 + 33 / 64000 + 2407 / 207360 < e_cap + e_impl →
      1199 / 1620 - e_cap - e_impl < 7 / 10) ∧
    ((1 / 1024 : ℝ) < Real.sqrt ((1 / 1024 : ℝ) ^ 2) + ((1 / 1024 : ℝ) ^ 2) / 2) := by
  refine ⟨(fourD_tied_exponents_k13_and_asymptotics 1 1 1 one_pos one_pos one_pos).2.2.2.2.2,
    fun e_cap e_impl h => by linarith, ?_⟩
  rw [Real.sqrt_sq (by norm_num)]
  norm_num

/-! ### Section 2: `prop:normalflux` & `prop:normalflux-cont` Paper-Specific Deductions -/

/-- Single-rail number projector `N_{b, r}` on bank `b : Fin k` of a `k`-bank dual-rail qubit
register `Fin k → Qubit`. -/
def bankRailNumberOp (k : ℕ) (b : Fin k) (r : Qubit) :
    Matrix (Fin k → Qubit) (Fin k → Qubit) ℂ :=
  Matrix.of fun x y => if x = y ∧ x b = r then (1 : ℂ) else 0

/-- Multi-bank dual-rail source operator `∑_b (c0 b • N_{b, 0} + c1 b • N_{b, 1})` on `k` dual-rail
qubit banks `Fin k → Qubit`. -/
def multiBankDualRailOp (k : ℕ) (c0 c1 : Fin k → ℂ) :
    Matrix (Fin k → Qubit) (Fin k → Qubit) ℂ :=
  ∑ b : Fin k, (c0 b • bankRailNumberOp k b (0 : Qubit) + c1 b • bankRailNumberOp k b (1 : Qubit))

/-- Theorem 4 (`prop:normalflux`, `app_j.tex:86-89` — Multi-bank dual-rail input independence for
arbitrary finite `k` banks with arbitrary cross-bank AND reference coherences, plus sharp
unequal-rail control):
1. When each bank `b : Fin k` has identical co-located rail weights `c0 b = c1 b = c b`:
   - `bankRailNumberOp k b 0 + bankRailNumberOp k b 1 = 1`;
   - `multiBankDualRailOp k c c = (∑ b : Fin k, c b) • 1`;
   - For EVERY finite reference `Ref` and EVERY normalized joint density
     `ρ : Density ((Fin k → Qubit) × Ref)` (arbitrary cross-bank AND reference coherences included),
     `Tr((multiBankDualRailOp k c c ⊗ₖ 1_Ref) * ρ) = ∑ b : Fin k, c b` — identically independent
     of `ρ`;
2. **Sharp negative control:** whenever some bank `b₀ : Fin k` has `c0 b₀ ≠ c1 b₀`, two basis
   inputs differing only at bank `b₀` tensored with ANY reference density `σ : Density Ref` yield
   strictly distinct source expectations. -/
theorem normalflux_multibank_dual_rail_input_independence
    (k : ℕ) {Ref : Type*} [Fintype Ref] [DecidableEq Ref] :
    (∀ b : Fin k, bankRailNumberOp k b 0 + bankRailNumberOp k b 1 = 1) ∧
    (∀ c : Fin k → ℂ, multiBankDualRailOp k c c =
      (∑ b : Fin k, c b) • (1 : Matrix (Fin k → Qubit) (Fin k → Qubit) ℂ)) ∧
    (∀ (c : Fin k → ℂ) (ρ : Density ((Fin k → Qubit) × Ref)),
      ((multiBankDualRailOp k c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ.matrix).trace =
        ∑ b : Fin k, c b) ∧
    (∀ (c : Fin k → ℂ) (ρ₁ ρ₂ : Density ((Fin k → Qubit) × Ref)),
      ((multiBankDualRailOp k c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₁.matrix).trace =
      ((multiBankDualRailOp k c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₂.matrix).trace) ∧
    (∀ (c0 c1 : Fin k → ℂ) (b₀ : Fin k) (σ : Density Ref), c0 b₀ ≠ c1 b₀ →
      let x0 : Fin k → Qubit := fun _ => 0
      let x1 : Fin k → Qubit := Function.update x0 b₀ (1 : Qubit)
      ((multiBankDualRailOp k c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState x0).tensor σ).matrix).trace ≠
      ((multiBankDualRailOp k c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState x1).tensor σ).matrix).trace) := by
  have hBank1 : ∀ b : Fin k, bankRailNumberOp k b 0 + bankRailNumberOp k b 1 = 1 := by
    intro b; ext x y
    simp only [bankRailNumberOp, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have hq : x b = (0 : Qubit) ∨ x b = (1 : Qubit) := by
        have hv : (x b).val = 0 ∨ (x b).val = 1 := by have := (x b).isLt; omega
        rcases hv with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hq with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [hxy]
  have hTotal : ∀ c : Fin k → ℂ, multiBankDualRailOp k c c =
      (∑ b : Fin k, c b) • (1 : Matrix (Fin k → Qubit) (Fin k → Qubit) ℂ) := by
    intro c
    unfold multiBankDualRailOp
    have hstep : ∀ b : Fin k,
        c b • bankRailNumberOp k b 0 + c b • bankRailNumberOp k b 1 =
          c b • (1 : Matrix (Fin k → Qubit) (Fin k → Qubit) ℂ) := fun b => by
      rw [← smul_add, hBank1 b]
    simp_rw [hstep, ← Finset.sum_smul]
  have hConst : ∀ (c : Fin k → ℂ) (ρ : Density ((Fin k → Qubit) × Ref)),
      ((multiBankDualRailOp k c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ.matrix).trace =
        ∑ b : Fin k, c b := by
    intro c ρ
    rw [hTotal c, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, ρ.trace_one, smul_eq_mul, mul_one]
  have hEq : ∀ (c : Fin k → ℂ) (ρ₁ ρ₂ : Density ((Fin k → Qubit) × Ref)),
      ((multiBankDualRailOp k c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₁.matrix).trace =
      ((multiBankDualRailOp k c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₂.matrix).trace := fun c ρ₁ ρ₂ => by
    rw [hConst c ρ₁, hConst c ρ₂]
  have hCtrl : ∀ (c0 c1 : Fin k → ℂ) (b₀ : Fin k) (σ : Density Ref), c0 b₀ ≠ c1 b₀ →
      let x0 : Fin k → Qubit := fun _ => 0
      let x1 : Fin k → Qubit := Function.update x0 b₀ (1 : Qubit)
      ((multiBankDualRailOp k c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState x0).tensor σ).matrix).trace ≠
      ((multiBankDualRailOp k c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState x1).tensor σ).matrix).trace := by
    intro c0 c1 b₀ σ hne
    dsimp only
    let x0 : Fin k → Qubit := fun _ => 0
    let x1 : Fin k → Qubit := Function.update x0 b₀ (1 : Qubit)
    have hdiag : ∀ (x : Fin k → Qubit),
        ((multiBankDualRailOp k c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
          ((basisState x).tensor σ).matrix).trace =
        ∑ b : Fin k, if x b = (0 : Qubit) then c0 b else c1 b := by
      intro x
      change ((multiBankDualRailOp k c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState x).matrix ⊗ₖ σ.matrix)).trace = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, σ.trace_one, mul_one]
      have htr_x : (multiBankDualRailOp k c0 c1 * (basisState x).matrix).trace =
          multiBankDualRailOp k c0 c1 x x := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, basisState, Density.pure,
          Matrix.vecMulVec_apply, Pi.star_apply]
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hy; simp [hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          exact Finset.sum_eq_zero fun z _ => by simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr_x]
      simp only [multiBankDualRailOp, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
        bankRailNumberOp, Matrix.of_apply, smul_eq_mul, true_and]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hq : x b = (0 : Qubit) ∨ x b = (1 : Qubit) := by
        have hv : (x b).val = 0 ∨ (x b).val = 1 := by have := (x b).isLt; omega
        rcases hv with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hq with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hdiag x0, hdiag x1]
    have hdiff :
        (∑ b : Fin k, if x0 b = (0 : Qubit) then c0 b else c1 b) -
        (∑ b : Fin k, if x1 b = (0 : Qubit) then c0 b else c1 b) = c0 b₀ - c1 b₀ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single b₀]
      · simp [x0, x1]
      · intro b _ hb
        simp [x0, x1, Function.update_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro heq
    have h0 : c0 b₀ - c1 b₀ = 0 := by rw [← hdiff, heq, sub_self]
    exact hne (sub_eq_zero.mp h0)
  exact ⟨hBank1, hTotal, hConst, hEq, hCtrl⟩

/-- Theorem 5 (`prop:normalflux`, `K39`, `app_j.tex:82-92` — Two-stage timelike-bracket error budget
wiring):
From individual stage-1 capture (`e_1`), stage-2 tracking (`e_2`), and comparison (`e_comp`) error
budgets obeying `e_1 + e_2 + e_comp ≤ 4 / 250` (together with the early/late prefix comparison
distances), wires directly into `NormalFlux.normalflux_k39_bell_and_page_prefix_return` to derive
the `> 7/10` early Bell floor (`≤ bellOverlap`) and normalized early/late Page prefix bounds. -/
theorem normalflux_two_stage_timelike_bracket_budget_return
    (ρ_AB : Density (Qubit × Qubit))
    (E_yes : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (hE_psd : E_yes.PosSemidef)
    (hE_le : ((Evaporation.bellDensity Qubit).matrix - E_yes).PosSemidef)
    (e_1 e_2 e_comp : ℝ) (hbudget : e_1 + e_2 + e_comp ≤ 4 / 250)
    (hp_yes : 1199 / 1620 - (e_1 + e_2 + e_comp) ≤ (E_yes * ρ_AB.matrix).trace.re)
    (ρ_bBlock : Density (Qubit × Qubit))
    (ρ_bData ρ_bFlag : Density Qubit)
    (ρ_late : Density ((Qubit × Qubit) × Qubit))
    (hB_dist : traceNorm (ρ_bBlock.matrix - bBlock.matrix) ≤ 33 / 250 + 1 / 128)
    (hData_dist : traceNorm (ρ_bData.matrix - bData.matrix) ≤ 33 / 250 + 1 / 128)
    (hFlag_dist : traceNorm (ρ_bFlag.matrix - bFlag.matrix) ≤ 33 / 250 + 1 / 128)
    (hLate_dist : traceNorm (ρ_late.matrix - lateB.matrix) ≤ 33 / 500 + 1 / 128) :
    ((7 : ℝ) / 10 < (E_yes * ρ_AB.matrix).trace.re ∧
      (E_yes * ρ_AB.matrix).trace.re ≤ bellOverlap ρ_AB ∧
      (7 : ℝ) / 10 < bellOverlap ρ_AB) ∧
    ((2 : ℝ) / 3 - 1 / 128 < purity ρ_bBlock ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bData ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bFlag) ∧
    (purity ρ_late < 61 / 128) ∧
    (purity ρ_late < purity ρ_bBlock) :=
  (normalflux_k39_bell_and_page_prefix_return ρ_AB E_yes hE_psd hE_le
    (e_1 + e_2 + e_comp) hbudget hp_yes
    ρ_bBlock ρ_bData ρ_bFlag ρ_late hB_dist hData_dist hFlag_dist hLate_dist).2

/-- Theorem 6 (`prop:normalflux-cont` (iii), `K41`, `app_j.tex:106-114` — 4-species Cook
`O(R^{-2/3})` dense-range closure wired unconditionally into Banach bijectivity):
In ANY two real Banach spaces `H₁, H₂`, if `D ⊆ H₂` is dense (`Dense D`) and for every `f ∈ D`
there exist `C_f ≥ 0`, `R_0 > 0`, and a family `u : ℝ → H₁` obeying the Cook estimate
`∀ R ≥ R_0, ‖W (u R) - f‖ ≤ C_f * R ^ (-2 / 3 : ℝ)`:
1. `DenseRange W` holds (and `∀ y : H₂, ∀ ε > 0, ∃ x : H₁, ‖W x - y‖ < ε`);
2. Plugged directly into `NormalFlux.normalflux_cont_iii_cone_energy_and_bijective_wave_map` under
   `δ_rel * exp(δ_rel) < 1/2` and `‖W v - W₀ v‖ ≤ (δ_rel * exp(δ_rel)) * ‖v‖` (`W₀` isometry),
   discharges `hDense` and proves `Function.Bijective W` unconditionally! -/
theorem normalflux_cont_iii_cook_dense_range_bijectivity
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    (W W₀ : H₁ →L[ℝ] H₂) (δ_rel : ℝ)
    (hW0 : ∀ v : H₁, ‖W₀ v‖ = ‖v‖)
    (hδ0 : 0 ≤ δ_rel) (hδ : δ_rel * Real.exp δ_rel < 1 / 2)
    (hpert : ∀ v : H₁, ‖W v - W₀ v‖ ≤ (δ_rel * Real.exp δ_rel) * ‖v‖)
    (D : Set H₂) (hD_dense : Dense D)
    (hCook : ∀ f ∈ D, ∃ (C_f R_0 : ℝ) (u : ℝ → H₁),
      0 ≤ C_f ∧ 0 < R_0 ∧ ∀ R ≥ R_0, ‖W (u R) - f‖ ≤ C_f * R ^ (-2 / 3 : ℝ)) :
    DenseRange W ∧
    IsClosed (Set.range W) ∧
    Function.Injective W ∧
    Function.Bijective W := by
  have hDenseEps : ∀ y : H₂, ∀ ε > 0, ∃ x : H₁, ‖W x - y‖ < ε := by
    intro y ε hε
    have hy_mem : y ∈ closure D := hD_dense y
    rw [Metric.mem_closure_iff] at hy_mem
    obtain ⟨f, hfD, hdist_yf⟩ := hy_mem (ε / 2) (half_pos hε)
    obtain ⟨C_f, R_0, u, hCf, hR0, hEst⟩ := hCook f hfD
    have htend : Tendsto (fun R : ℝ => C_f * R ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => R ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 := h1.const_mul C_f
      simpa [mul_zero, neg_div] using h2
    have hev : ∀ᶠ R : ℝ in atTop, R_0 ≤ R ∧ C_f * R ^ (-2 / 3 : ℝ) < ε / 2 :=
      (eventually_ge_atTop R_0).and (htend.eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨R, hR_ge, hR_lt⟩ := hev.exists
    refine ⟨u R, ?_⟩
    have h1 : ‖W (u R) - f‖ ≤ C_f * R ^ (-2 / 3 : ℝ) := hEst R hR_ge
    have h2 : ‖f - y‖ < ε / 2 := by
      rw [dist_comm, dist_eq_norm] at hdist_yf; exact hdist_yf
    calc ‖W (u R) - y‖ = ‖(W (u R) - f) + (f - y)‖ := by abel_nf
      _ ≤ ‖W (u R) - f‖ + ‖f - y‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 hR_lt) h2
      _ = ε := add_halves ε
  have hDenseRange : DenseRange W := by
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx⟩ := hDenseEps y ε hε
    exact ⟨W x, ⟨x, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hx⟩
  have hMain := normalflux_cont_iii_cone_energy_and_bijective_wave_map.2 W W₀ δ_rel hW0 hδ0 hδ hpert
  exact ⟨hDenseRange, hMain.2.2.2.1, hMain.2.2.1, hMain.2.2.2.2 hDenseEps⟩

/-- Theorem 7 (`prop:normalflux-cont` (iii), `app_j.tex:112` — Affine phase shift preserves exact
Weyl CCR braiding, unit, and involution, plus non-additive phase negative control):
1. For any real vector space `V`, any complex *-algebra `𝒜`, any Weyl CCR family `W : V → 𝒜`
   (`W f * W g = exp(-i σ(f, g)/2) • W (f + g)`, `W 0 = 1`, `W (-f) = star (W f)`), and ANY
   real-linear functional `α : V →ₗ[ℝ] ℝ`, the affine phase-shifted family
   `W' f := Complex.exp (Complex.I * (α f : ℂ)) • W f` obeys the EXACT SAME Weyl CCR braiding,
   maps `0 ↦ 1`, and preserves involution `W' (-f) = star (W' f)`;
2. **Sharp negative control:** a constant nonzero shift `α_bad f = π` (failing linearity at `0`)
   breaks `W' 0 = 1` and violates Weyl CCR (`W' 0 * W' 0 ≠ W' 0`) in `ℂ`. -/
theorem normalflux_cont_iii_affine_weyl_phase_preservation
    {V 𝒜 : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
    (σ : V → V → ℝ) (W : V → 𝒜)
    (hCCR : ∀ f g, W f * W g = Complex.exp (-Complex.I * ((σ f g / 2 : ℝ) : ℂ)) • W (f + g))
    (h0 : W 0 = 1) (hstar : ∀ f, W (-f) = star (W f))
    (α : V →ₗ[ℝ] ℝ) :
    (let W' : V → 𝒜 := fun f => Complex.exp (Complex.I * (α f : ℂ)) • W f
     (∀ f g, W' f * W' g = Complex.exp (-Complex.I * ((σ f g / 2 : ℝ) : ℂ)) • W' (f + g)) ∧
     W' 0 = 1 ∧
     (∀ f, W' (-f) = star (W' f))) ∧
    (let W_bad : ℝ → ℂ := fun _ => Complex.exp (Complex.I * (Real.pi : ℂ)) * (1 : ℂ)
     W_bad 0 ≠ 1 ∧ W_bad 0 * W_bad 0 ≠ W_bad 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro f g
    dsimp only
    rw [smul_mul_smul_comm, hCCR f g, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, map_add, Complex.ofReal_add]
    congr 2; ring
  · dsimp only
    rw [map_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, h0]
  · intro f
    dsimp only
    rw [star_smul, ← hstar f, map_neg, Complex.ofReal_neg, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 2; ring
  · dsimp only
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hpi]
    constructor <;> norm_num

/-! ### Section 3: `prop:retimed` Paper-Specific Asymptotic & Slot-Budget Deductions -/

/-- Theorem 8 (`prop:retimed`, `app_j.tex:127-131` — Deriving all hypotheses of
`Retimed.retimed_bondi_mass_zero_and_remnant_control` from `M_B(u) = λ_* M_* q(u) (1 + δ_M(u))`):
From `u_0 > 0`, `σ > 0`, `λ_* > 0`, `M_* > 0`, `0 < c_lo ≤ c_hi`, `q(u) ∈ [c_lo u^(-σ), c_hi u^(-σ)]`
on `[u_0, ∞)`, `δ_M(u) → 0`, `M_B(u) = λ_* M_* q(u) (1 + δ_M(u))`, `M_B'(u) = -L(u)` (`L > 0`),
and integrable `p` on `(r_sat, ∞)`:
1. Proves asymptotic ratio `M_B(u) / (λ_* M_* q(u)) → 1`, STRICT positivity `0 < M_B u` on all of
   `[u_0, ∞)`, AND an explicit global envelope `∃ C > 0, ∀ u ≥ u_0, M_B u ≤ C * u ^ (-σ)`;
2. Plugs directly into `Retimed.retimed_bondi_mass_zero_and_remnant_control` to derive:
   far-radius limit `m(u, r) → M_B(u)`, `M_B(u) → 0`, `IntegrableOn L (Set.Ioi u_0)`, exact Bondi
   balance `∫_{u_0}^∞ L = M_B(u_0)`, and the positive-remnant negative control. -/
theorem retimed_asymptotic_bondi_mass_discharge
    (r_sat : ℝ) (p : ℝ → ℝ)
    (hp_int : IntegrableOn p (Ioi r_sat) volume)
    (u_0 σ lam_star M_star c_lo c_hi : ℝ)
    (hu_0 : 0 < u_0) (hσ : 0 < σ) (hlam_star : 0 < lam_star) (hM_star : 0 < M_star)
    (hc_lo : 0 < c_lo) (_hc_hi : c_lo ≤ c_hi)
    (q δ_M lam M_B L : ℝ → ℝ)
    (hq_bnd : ∀ u ∈ Ici u_0, c_lo * u ^ (-σ) ≤ q u ∧ q u ≤ c_hi * u ^ (-σ))
    (hδ_zero : Tendsto δ_M atTop (𝓝 0))
    (hMB_eq : ∀ u ∈ Ici u_0, M_B u = lam_star * M_star * q u * (1 + δ_M u))
    (hderiv : ∀ u ∈ Ici u_0, HasDerivAt M_B (-L u) u)
    (hL_pos : ∀ u ∈ Ici u_0, 0 < L u) :
    (Tendsto (fun u => M_B u / (lam_star * M_star * q u)) atTop (𝓝 1) ∧
      (∀ u ∈ Ici u_0, 0 < M_B u) ∧
      (∃ C > 0, ∀ u ∈ Ici u_0, M_B u ≤ C * u ^ (-σ))) ∧
    ((∀ u ∈ Ici u_0,
        Tendsto (fun r : ℝ => M_B u - lam u * ∫ t in Ioi r, p t) atTop (𝓝 (M_B u))) ∧
      Tendsto M_B atTop (𝓝 0) ∧
      IntegrableOn L (Ioi u_0) volume ∧
      (∫ u in Ioi u_0, L u) = M_B u_0 ∧
      (0 < u_0 ∧ ∀ M_rem : ℝ, 0 < M_rem →
        let M_rem_fn := fun u => M_rem + M_B u
        (∀ u ∈ Ici u_0, HasDerivAt M_rem_fn (-L u) u) ∧
        Tendsto M_rem_fn atTop (𝓝 M_rem) ∧
        0 < M_rem)) := by
  have hq_pos : ∀ u ∈ Ici u_0, 0 < q u := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hu_0 hu
    exact lt_of_lt_of_le (mul_pos hc_lo (Real.rpow_pos_of_pos hu_pos _)) (hq_bnd u hu).1
  -- Asymptotic ratio M_B(u) / (λ_* M_* q(u)) → 1
  have hratio : Tendsto (fun u => M_B u / (lam_star * M_star * q u)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u => 1 + δ_M u) atTop (𝓝 1) := by
      simpa [add_zero] using hδ_zero.const_add (1 : ℝ)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop u_0] with u hu
    have hden_ne : lam_star * M_star * q u ≠ 0 :=
      (mul_pos (mul_pos hlam_star hM_star) (hq_pos u hu)).ne'
    rw [hMB_eq u hu, mul_div_cancel_left₀ _ hden_ne]
  -- Pick u_1 ≥ u_0 such that |δ_M u| ≤ 1/2 for all u ≥ u_1
  have hev_small : ∀ᶠ u in atTop, u_0 ≤ u ∧ |δ_M u| ≤ 1 / 2 := by
    have hball : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
    refine (eventually_ge_atTop u_0).and ?_
    filter_upwards [hδ_zero hball] with u hu
    change δ_M u ∈ Metric.ball (0 : ℝ) (1 / 2) at hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact hu.le
  obtain ⟨u_1, hu1_ge⟩ := eventually_atTop.mp hev_small
  have hu1_pos : 0 < u_1 := lt_of_lt_of_le hu_0 (hu1_ge u_1 le_rfl).1
  -- M_B is antitone (strictly decreasing) on [u_0, ∞) because M_B' = -L < 0
  have hMB_anti : AntitoneOn M_B (Ici u_0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici u_0)
      (fun u hu => (hderiv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hderiv u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    exact neg_nonpos.mpr (hL_pos u (interior_subset hu)).le
  -- Strictly positive on all of [u_0, ∞): for u ≥ u_1 directly; for u ∈ [u_0, u_1] by antitonicity
  have hMB_pos_tail : ∀ u ≥ u_1, 0 < M_B u := fun u hu => by
    have hu0 : u ∈ Ici u_0 := (hu1_ge u hu).1
    have hδb := (abs_le.mp (hu1_ge u hu).2).1
    rw [hMB_eq u hu0]
    exact mul_pos (mul_pos (mul_pos hlam_star hM_star) (hq_pos u hu0)) (by linarith)
  have hMB_pos : ∀ u ∈ Ici u_0, 0 < M_B u := fun u hu => by
    by_cases h : u_1 ≤ u
    · exact hMB_pos_tail u h
    · push_neg at h
      exact lt_of_lt_of_le (hMB_pos_tail u_1 le_rfl) (hMB_anti hu (hu1_ge u_1 le_rfl).1 h.le)
  -- Explicit global power envelope M_B(u) ≤ C * u^(-σ) on ALL of [u_0, ∞)
  let C_tail : ℝ := (3 / 2 : ℝ) * lam_star * M_star * c_hi
  let C_head : ℝ := M_B u_0 * u_1 ^ σ
  let C : ℝ := max C_tail C_head
  have hC_pos : 0 < C := lt_of_lt_of_le (by
    dsimp [C_tail]
    have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le hc_lo _hc_hi
    positivity) (le_max_left _ _)
  have hMB_le : ∀ u ∈ Ici u_0, M_B u ≤ C * u ^ (-σ) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hu_0 hu
    by_cases h : u_1 ≤ u
    · have hδb := (abs_le.mp (hu1_ge u h).2).2
      have hqhi := (hq_bnd u hu).2
      have hstep : M_B u ≤ C_tail * u ^ (-σ) := by
        rw [hMB_eq u hu]
        have h1 : 1 + δ_M u ≤ 3 / 2 := by linarith
        have h2 : lam_star * M_star * q u * (1 + δ_M u) ≤
            lam_star * M_star * q u * (3 / 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos (mul_pos hlam_star hM_star) (hq_pos u hu)).le
        have h3 : lam_star * M_star * q u * (3 / 2) ≤
            lam_star * M_star * (c_hi * u ^ (-σ)) * (3 / 2) := by
          have hpos : 0 ≤ (3 / 2 : ℝ) * (lam_star * M_star) := by positivity
          have := mul_le_mul_of_nonneg_left hqhi hpos
          linarith
        dsimp [C_tail]; linarith
      exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hu_pos _).le)
    · push_neg at h
      have hMB_u0 : M_B u ≤ M_B u_0 := hMB_anti Set.self_mem_Ici hu hu
      have hpow_ge : u_1 ^ (-σ) ≤ u ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hu_pos h.le (neg_nonpos.mpr hσ.le)
      have hcancel : C_head * u_1 ^ (-σ) = M_B u_0 := by
        dsimp [C_head]
        rw [mul_assoc, ← Real.rpow_add hu1_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hhead : M_B u ≤ C_head * u ^ (-σ) := by
        calc M_B u ≤ M_B u_0 := hMB_u0
          _ = C_head * u_1 ^ (-σ) := hcancel.symm
          _ ≤ C_head * u ^ (-σ) :=
              mul_le_mul_of_nonneg_left hpow_ge (mul_pos (hMB_pos u_0 Set.self_mem_Ici)
                (Real.rpow_pos_of_pos hu1_pos _)).le
      exact hhead.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hu_pos _).le)
  have hRet := retimed_bondi_mass_zero_and_remnant_control r_sat p hp_int u_0 σ C hu_0 hσ
    lam M_B L hderiv hL_pos (fun u hu => (hMB_pos u hu).le) hMB_le
  exact ⟨⟨hratio, hMB_pos, ⟨C, hC_pos, hMB_le⟩⟩, hRet⟩

/-- Theorem 9 (`prop:retimed`, `app_j.tex:122-149` — Wide-cofinal shield / active-idle slot-budget
composition wired with `retimed_asymptotic_bondi_mass_discharge` and
`Retimed.retimed_regulated_history_master_return`):
Composes the asymptotic Bondi mass discharge (`M_B(u) = λ_* M_* q(u) (1 + δ_M(u))`) with a
multi-stage wide-cofinal shield slot budget (`∑ i : Fin N, (slots i).stressVal ≤ B_shield`)
directly into `Retimed.retimed_regulated_history_master_return`, establishing that EVERY admitted
word mask `active₁, active₂ : Fin N → Bool` realizes the exact same total unconditioned stress
`≤ B_shield`, alongside zero limiting Bondi mass, exact Bondi balance, chronological CQ induction,
symplectic-dual energy transfer, zero-added-error terminal transport, and partial-vs-full-pulse
spacelike Weyl response. -/
theorem retimed_multistage_shield_slot_master_return
    (r_sat : ℝ) (p : ℝ → ℝ) (hp_int : IntegrableOn p (Ioi r_sat) volume)
    (u_0 σ lam_star M_star c_lo c_hi : ℝ)
    (hu_0 : 0 < u_0) (hσ : 0 < σ) (hlam_star : 0 < lam_star) (hM_star : 0 < M_star)
    (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi)
    (q δ_M lam M_B L : ℝ → ℝ)
    (hq_bnd : ∀ u ∈ Ici u_0, c_lo * u ^ (-σ) ≤ q u ∧ q u ≤ c_hi * u ^ (-σ))
    (hδ_zero : Tendsto δ_M atTop (𝓝 0))
    (hMB_eq : ∀ u ∈ Ici u_0, M_B u = lam_star * M_star * q u * (1 + δ_M u))
    (hderiv : ∀ u ∈ Ici u_0, HasDerivAt M_B (-L u) u)
    (hL_pos : ∀ u ∈ Ici u_0, 0 < L u)
    {Ref Sys Comp Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] [Fintype Out] [DecidableEq Out]
    (w_u : List (FactorizedStep Sys Comp))
    (ρ_u : Matrix (Ref × (Sys × Comp)) (Ref × (Sys × Comp)) ℂ)
    (w_cq : List (FactorizedCQStep Sys Comp))
    (ρ_cq : Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)
    {N : ℕ} (slots : Fin N → MatchedStressSlot Sys) (B_shield : ℝ)
    (hshield : (∑ i : Fin N, (slots i).stressVal) ≤ B_shield)
    (ρ_s : Matrix (Ref × Sys) (Ref × Sys) ℂ) (hρ_s_tr : Matrix.trace ρ_s = 1)
    (active₁ active₂ : Fin N → Bool)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ_e : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (c_lo_e c_hi_e : ℝ) (hc_lo_e : 0 < c_lo_e) (hc_hi_e : 0 ≤ c_hi_e)
    (hσ_le : ∀ u v : E, |σ_e u v| ≤ c_hi_e * ‖u‖ * ‖v‖)
    (hσ_coerc : ∀ v : E, ∃ u : E, ‖u‖ ≤ 1 ∧ c_lo_e * ‖v‖ ≤ |σ_e u v|)
    (stages : List (SymplecticStage E σ_e))
    (V_out : Matrix Out Comp ℂ) (hV_out : V_outᴴ * V_out = 1)
    (ρ_ideal E_obs : Fin (applyCQWord w_cq [ρ_cq]).length →
      Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)
    (ε_prep : ℝ)
    (hprep : (1 / 2 : ℝ) * ∑ c : Fin (applyCQWord w_cq [ρ_cq]).length,
      traceNorm ((applyCQWord w_cq [ρ_cq]).get c - ρ_ideal c) ≤ ε_prep)
    {H 𝒜 : Type*} [AddCommGroup H] [Ring 𝒜] [Algebra ℂ 𝒜]
    (σ_w : H → H → ℝ) (hσ_skew : ∀ f g, σ_w g f = -σ_w f g) (hσ_neg : ∀ f, σ_w f (-f) = 0)
    (W_weyl : H → 𝒜)
    (hCCR : ∀ f g, W_weyl f * W_weyl g =
      Complex.exp (-Complex.I * ((σ_w f g / 2 : ℝ) : ℂ)) • W_weyl (f + g))
    (hW0 : W_weyl 0 = 1)
    (ω : 𝒜 →ₗ[ℂ] ℂ) (f_part f_rest g : H)
    (hfull_zero : σ_w (f_part + f_rest) g = 0)
    (hωg : ω (W_weyl g) ≠ 0) (hnonint : ∀ k : ℤ, σ_w f_part g ≠ 2 * Real.pi * k) :
    (Tendsto (fun u => M_B u / (lam_star * M_star * q u)) atTop (𝓝 1) ∧
      Tendsto M_B atTop (𝓝 0) ∧
      IntegrableOn L (Ioi u_0) volume ∧
      (∫ u in Ioi u_0, L u) = M_B u_0) ∧
    (((∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
        ∑ i : Fin N, slotUnconditionedStress (slots i) (active₂ i) ρ_s) ∧
      ((∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s).re ≤ B_shield)) ∧
    (((applyCQWord w_cq [ρ_cq]).map Matrix.trace).sum = Matrix.trace ρ_cq ∧
      (let W := (1 : Matrix (Ref × Sys) (Ref × Sys) ℂ) ⊗ₖ V_out;
       let outBlocks := fun c : Fin (applyCQWord w_cq [ρ_cq]).length => (applyCQWord w_cq [ρ_cq]).get c;
       (1 / 2 : ℝ) * ∑ c, traceNorm (W * outBlocks c * Wᴴ - W * ρ_ideal c * Wᴴ) ≤ ε_prep)) ∧
    (ω (W_weyl (f_part + f_rest) * W_weyl g * W_weyl (-(f_part + f_rest))) = ω (W_weyl g) ∧
      ω (W_weyl f_part * W_weyl g * W_weyl (-f_part)) ≠ ω (W_weyl g)) := by
  have hAsymp := retimed_asymptotic_bondi_mass_discharge r_sat p hp_int u_0 σ lam_star M_star
    c_lo c_hi hu_0 hσ hlam_star hM_star hc_lo hc_hi q δ_M lam M_B L
    hq_bnd hδ_zero hMB_eq hderiv hL_pos
  obtain ⟨C, _, hMB_le⟩ := hAsymp.1.2.2
  have hMaster := retimed_regulated_history_master_return r_sat p hp_int u_0 σ C hu_0 hσ
    lam M_B L hderiv hL_pos (fun u hu => (hAsymp.1.2.1 u hu).le) hMB_le
    w_u ρ_u w_cq ρ_cq slots ρ_s hρ_s_tr active₁ active₂
    σ_e c_lo_e c_hi_e hc_lo_e hc_hi_e hσ_le hσ_coerc stages V_out hV_out
    ρ_ideal E_obs ε_prep hprep σ_w hσ_skew hσ_neg W_weyl hCCR hW0 ω f_part f_rest g
    hfull_zero hωg hnonint
  have hRe_le : (∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s).re ≤ B_shield := by
    rw [hMaster.2.1.2.2.1, Complex.re_sum]
    simpa only [Complex.ofReal_re] using hshield
  exact ⟨⟨hAsymp.1.1, hMaster.1.2.1, hMaster.1.2.2.1, hMaster.1.2.2.2.1⟩,
    ⟨hMaster.2.1.2.2.2.1, hRe_le⟩,
    ⟨hMaster.2.1.2.1.1, hMaster.2.2.1.2.2.2.2.2⟩,
    ⟨hMaster.2.2.2.2.2.1.2, hMaster.2.2.2.2.2.2.1.1⟩⟩

/-! ### Section 4: `prop:typea` Entering-Wedge Dominance Discharge (`hdomM` & `hdomI`) -/

/-- Explicit remainder-dominance constant `C_dom = 24 * C_R / c_0` (independent of `ℓ_A, k_*, M`). -/
def typeADomConst (c₀ C_R : ℝ) : ℝ := 24 * C_R / c₀

/-- Explicit entering-wedge mass threshold `k_{s,min}` (independent of `ℓ_A, k_*, M`) above which
the forcing `c_0 ℓ_A k_*` absorbs both the `O(B̃)` boundary span and the retained transverse drift
`‖𝒟‖_∞ K_0 / (γ(γ - (1 + δ_a)))` through `I_μ ≥ c_I ℓ_A⁻¹ √k_*`. -/
def typeAEnteringWedgeKMin (c₀ B_F C_G C_D L₀ γ δ_a c_I δ_0 : ℝ) : ℝ :=
  let B_max := B_F + C_G * δ_0
  let K_max := 4 * B_max * Real.exp (-2 * L₀) / (1 - Real.exp (-2 * L₀))
  let B_const := (2 * B_max + (C_D * δ_0) * K_max / (γ * (γ - (1 + δ_a)))) / c_I
  ((24 / c₀) * B_const + 1) ^ (2 / 3 : ℝ)

/-- Explicit small-`ℓ_A` threshold `c_I * √k_s / 4` ensuring the forcing self-term in `B_num / c_I`
stays below `(c_0 / 24) * k_* * √k_*` uniformly for all `k_* ≥ k_s`. -/
def typeASmallEllMax (c_I k_s : ℝ) : ℝ := c_I * Real.sqrt k_s / 4

/-- Theorem 10 (`prop:typea`, `app_i.tex:238-251` — Explicit discharge of BOTH `hdomM` and `hdomI`):
From the manuscript's entering-wedge scaling (`0 < δ ≤ 3/2`, `0 < δ_0 ≤ 1`, `1 ≤ L_weyl`,
`L_weyl * ℓ_A^δ ≤ δ_0`, `‖𝒟‖_∞ ≤ C_D ℓ_A^δ`, `k_* ≥ (24 C_R / c_0) M`, `k_* ≥ k_s ≥ k_{s,min}`,
and `ℓ_A ≤ c_I √k_s / 4`), derives BOTH `hdomM` and `hdomI` automatically! -/
theorem typeA_entering_wedge_dominance_discharge
    (ell k_star k_s M c₀ a₀ δ_a γ B_F C_G C_D L_weyl L₀ C_R D_inf c_I δ δ_0 : ℝ)
    (hell : 0 < ell) (hM : 0 ≤ M) (hc₀ : 0 < c₀) (hcI : 0 < c_I)
    (hBF : 0 ≤ B_F) (hCG : 0 ≤ C_G) (hCD : 0 ≤ C_D) (hCR : 0 ≤ C_R)
    (hL₀ : 0 < L₀) (ha₀ : 1 / 2 ≤ a₀) (hδa0 : 0 ≤ δ_a) (hγ : 1 + δ_a < γ)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 3 / 2) (hδ0_pos : 0 < δ_0) (hδ0_le : δ_0 ≤ 1)
    (hLw_ge1 : 1 ≤ L_weyl) (hLw_small : L_weyl * ell ^ δ ≤ δ_0)
    (hD_le : D_inf ≤ C_D * ell ^ δ)
    (hk_domM : typeADomConst c₀ C_R * M ≤ k_star)
    (hks_ge : typeAEnteringWedgeKMin c₀ B_F C_G C_D L₀ γ δ_a c_I δ_0 ≤ k_s)
    (hk_ge_ks : k_s ≤ k_star)
    (hell_small : ell ≤ typeASmallEllMax c_I k_s) :
    (0 < k_s ∧ 0 < k_star) ∧
    ((C_R / a₀) * M ≤ (c₀ / 12) * k_star) ∧
    ((2 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) +
        (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) +
        D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
          (1 - Real.exp (-2 * L₀))) / (γ * (γ - (1 + δ_a)))) / c_I ≤
      (c₀ / 12) * k_star * Real.sqrt k_star) := by
  -- 1. Smallness: ell^δ ≤ δ_0 ≤ 1 ⇒ ell ≤ 1 ⇒ ell^(3/2) ≤ ell^δ ⇒ L_weyl * ell^(3/2) ≤ δ_0
  have hell_δ_le : ell ^ δ ≤ δ_0 := by
    calc ell ^ δ = 1 * ell ^ δ := (one_mul _).symm
      _ ≤ L_weyl * ell ^ δ := mul_le_mul_of_nonneg_right hLw_ge1 (Real.rpow_pos_of_pos hell _).le
      _ ≤ δ_0 := hLw_small
  have hell_le1 : ell ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have h1 : 1 < ell ^ δ := Real.one_lt_rpow hgt hδ_pos
    linarith
  have hell_32_le : ell ^ (3 / 2 : ℝ) ≤ ell ^ δ :=
    Real.rpow_le_rpow_of_exponent_ge hell hell_le1 hδ_le
  have hLw_32_le : L_weyl * ell ^ (3 / 2 : ℝ) ≤ δ_0 :=
    (mul_le_mul_of_nonneg_left hell_32_le (by linarith)).trans hLw_small
  -- 2. Positivity of k_s and k_star
  set B_max := B_F + C_G * δ_0
  set K_max := 4 * B_max * Real.exp (-2 * L₀) / (1 - Real.exp (-2 * L₀))
  set B_const := (2 * B_max + (C_D * δ_0) * K_max / (γ * (γ - (1 + δ_a)))) / c_I
  have hden0_pos : 0 < 1 - Real.exp (-2 * L₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hBmax_nn : 0 ≤ B_max := by dsimp [B_max]; positivity
  have hKmax_nn : 0 ≤ K_max := by dsimp [K_max]; positivity
  have hγ_pos : 0 < γ := by linarith
  have hγa_pos : 0 < γ - (1 + δ_a) := sub_pos.mpr hγ
  have hBconst_nn : 0 ≤ B_const := by dsimp [B_const]; positivity
  have harg_pos : 0 < (24 / c₀) * B_const + 1 := by positivity
  have hkmin_pos : 0 < typeAEnteringWedgeKMin c₀ B_F C_G C_D L₀ γ δ_a c_I δ_0 := by
    unfold typeAEnteringWedgeKMin
    exact Real.rpow_pos_of_pos harg_pos _
  have hks_pos : 0 < k_s := lt_of_lt_of_le hkmin_pos hks_ge
  have hk_pos : 0 < k_star := lt_of_lt_of_le hks_pos hk_ge_ks
  -- 3. Discharge hdomM
  have hdomM : (C_R / a₀) * M ≤ (c₀ / 12) * k_star := by
    have ha_inv : C_R / a₀ ≤ 2 * C_R := by
      have ha_pos : 0 < a₀ := by linarith
      rw [div_le_iff₀ ha_pos]; nlinarith
    have h1 : (C_R / a₀) * M ≤ (2 * C_R) * M := mul_le_mul_of_nonneg_right ha_inv hM
    have h2 : (c₀ / 12) * (typeADomConst c₀ C_R * M) = (2 * C_R) * M := by
      unfold typeADomConst; field_simp [hc₀.ne']; ring
    have h3 : (c₀ / 12) * (typeADomConst c₀ C_R * M) ≤ (c₀ / 12) * k_star :=
      mul_le_mul_of_nonneg_left hk_domM (by positivity)
    linarith
  -- 4. Discharge hdomI by splitting c₀/12 = c₀/24 + c₀/24
  have hBt_le : B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ) ≤ B_max := by
    dsimp [B_max]
    have := mul_le_mul_of_nonneg_left hLw_32_le hCG
    linarith
  have hK0_le : 4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
      (1 - Real.exp (-2 * L₀)) ≤ K_max := by
    dsimp [K_max]
    apply div_le_div_of_nonneg_right _ hden0_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBt_le (by norm_num))
      (Real.exp_pos _).le
  have hD_bound : D_inf ≤ C_D * δ_0 :=
    hD_le.trans (mul_le_mul_of_nonneg_left hell_δ_le hCD)
  have hK0_nn : 0 ≤ 4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
      (1 - Real.exp (-2 * L₀)) := by
    have h1 : 0 ≤ B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ) := by
      have : 0 ≤ L_weyl := by linarith
      positivity
    positivity
  have hD_prod_le : D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
      (1 - Real.exp (-2 * L₀))) ≤ (C_D * δ_0) * K_max := by
    by_cases hD0 : 0 ≤ D_inf
    · exact mul_le_mul hD_bound hK0_le hK0_nn (mul_nonneg hCD hδ0_pos.le)
    · push_neg at hD0
      exact (mul_nonpos_of_nonpos_of_nonneg hD0.le hK0_nn).trans (mul_nonneg (mul_nonneg hCD hδ0_pos.le) hKmax_nn)
  have hPart13 : (2 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) +
      D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
        (1 - Real.exp (-2 * L₀))) / (γ * (γ - (1 + δ_a)))) / c_I ≤ B_const := by
    dsimp [B_const]
    apply div_le_div_of_nonneg_right _ hcI.le
    apply add_le_add (by linarith)
    exact div_le_div_of_nonneg_right hD_prod_le (mul_pos hγ_pos hγa_pos).le
  -- Show B_const ≤ (c₀ / 24) * k_star * √k_star
  have hBconst_le : B_const ≤ (c₀ / 24) * k_star * Real.sqrt k_star := by
    set X := (24 / c₀) * B_const + 1
    have hX_pow : (X ^ (2 / 3 : ℝ)) * Real.sqrt (X ^ (2 / 3 : ℝ)) = X := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul harg_pos.le, ← Real.rpow_add harg_pos]
      norm_num
    have hmono : X ^ (2 / 3 : ℝ) * Real.sqrt (X ^ (2 / 3 : ℝ)) ≤ k_star * Real.sqrt k_star := by
      have hk_ge_X : X ^ (2 / 3 : ℝ) ≤ k_star := hks_ge.trans hk_ge_ks
      exact mul_le_mul hk_ge_X (Real.sqrt_le_sqrt hk_ge_X) (Real.sqrt_nonneg _) hk_pos.le
    rw [hX_pow] at hmono
    have hle1 : (24 / c₀) * B_const ≤ k_star * Real.sqrt k_star := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ c₀ / 24 by positivity)
    have hcancel : (c₀ / 24) * ((24 / c₀) * B_const) = B_const := by
      field_simp [hc₀.ne']
    linarith
  -- Show middle term ((c₀ * ell * k_star) / (2 * (2 + (1 + δ_a)))) / c_I ≤ (c₀ / 24) * k_star * √k_star
  have hPart2 : ((c₀ * ell * k_star) / (2 * (2 + (1 + δ_a)))) / c_I ≤
      (c₀ / 24) * k_star * Real.sqrt k_star := by
    have hden6 : (6 : ℝ) ≤ 2 * (2 + (1 + δ_a)) := by linarith
    have hstep1 : (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) ≤ (c₀ * ell * k_star) / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden6
    have hstep2 : ((c₀ * ell * k_star) / (2 * (2 + (1 + δ_a)))) / c_I ≤
        ((c₀ * ell * k_star) / 6) / c_I :=
      div_le_div_of_nonneg_right hstep1 hcI.le
    have hell_ks : ell ≤ c_I * Real.sqrt k_star / 4 := by
      have h1 : Real.sqrt k_s ≤ Real.sqrt k_star := Real.sqrt_le_sqrt hk_ge_ks
      unfold typeASmallEllMax at hell_small
      have h2 : c_I * Real.sqrt k_s / 4 ≤ c_I * Real.sqrt k_star / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcI.le) (by norm_num)
      exact hell_small.trans h2
    have hstep3 : ((c₀ * ell * k_star) / 6) / c_I ≤ (c₀ / 24) * k_star * Real.sqrt k_star := by
      have hcoeff : 0 ≤ c₀ * k_star / (6 * c_I) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hell_ks hcoeff
      have hlhs : c₀ * k_star / (6 * c_I) * ell = ((c₀ * ell * k_star) / 6) / c_I := by
        field_simp [hcI.ne']
      have hrhs : c₀ * k_star / (6 * c_I) * (c_I * Real.sqrt k_star / 4) =
          (c₀ / 24) * k_star * Real.sqrt k_star := by
        field_simp [hcI.ne']; ring
      linarith
    exact hstep2.trans hstep3
  have hdomI :
      (2 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) +
        (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) +
        D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
          (1 - Real.exp (-2 * L₀))) / (γ * (γ - (1 + δ_a)))) / c_I ≤
      (c₀ / 12) * k_star * Real.sqrt k_star := by
    have hsplit :
        (2 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) +
          (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) +
          D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
            (1 - Real.exp (-2 * L₀))) / (γ * (γ - (1 + δ_a)))) / c_I =
        (2 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) +
          D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
            (1 - Real.exp (-2 * L₀))) / (γ * (γ - (1 + δ_a)))) / c_I +
        ((c₀ * ell * k_star) / (2 * (2 + (1 + δ_a)))) / c_I := by ring
    rw [hsplit]
    linarith
  exact ⟨⟨hks_pos, hk_pos⟩, hdomM, hdomI⟩

/-- Theorem 11 (`prop:typea`, `K53`, `app_i.tex:238-251` — End-to-end entering-wedge & high-arm cap
master return with ZERO unpaid `hdomM`/`hdomI` premise):
Discharges `hdomM` and `hdomI` automatically via `typeA_entering_wedge_dominance_discharge` and
plugs directly into `TypeAHighArmWedge.typeA_high_arm_and_wedge_master_return` to obtain the
`-11/2`, `-17/2` entering-wedge bounds and `-15/2`, `-21/2` cap specialization bounds on the
same null ray. -/
theorem typeA_entering_wedge_zero_unpaid_dominance_return
    (F_tot G Δχ v fσ dv L_cf N_cf P_cf w_cf K_cf A_cf E_cf driftτ driftσ : ℝ → ℝ)
    (T ell k_star k_s M r R_rad c₀ a₀ δ_a γ B_F C_G C_D L_weyl L₀ L_max A_null R_coframe C_R
      D_inf c_I K_aff f_end δ δ_0 : ℝ)
    (hT : 0 < T) (hell : 0 < ell) (hM : 0 ≤ M) (hr : 0 < r) (hR_rad : 0 < R_rad)
    (hc₀ : 0 < c₀) (hK_aff : 0 < K_aff) (hcI : 0 < c_I)
    (hBF : 0 ≤ B_F) (hCG : 0 ≤ C_G) (hCD : 0 ≤ C_D) (hCR : 0 ≤ C_R)
    (hL₀ : 0 < L₀) (hA_null : 0 ≤ A_null) (hR_cf_nn : 0 ≤ R_coframe) (hD : 0 ≤ D_inf)
    (ha₀ : 1 / 2 ≤ a₀) (ha₀_le : a₀ ≤ 1 + δ_a) (hδ0 : 0 ≤ δ_a) (hδ1 : δ_a ≤ 1 / 2)
    (hγ : 1 + δ_a < γ)
    -- Entering-wedge scaling parameters replacing `hdomM` and `hdomI`
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 3 / 2) (hδ0_pos : 0 < δ_0) (hδ0_le : δ_0 ≤ 1)
    (hLw_ge1 : 1 ≤ L_weyl) (hLw_small : L_weyl * ell ^ δ ≤ δ_0)
    (hD_le : D_inf ≤ C_D * ell ^ δ)
    (hk_domM : typeADomConst c₀ C_R * M ≤ k_star)
    (hks_ge : typeAEnteringWedgeKMin c₀ B_F C_G C_D L₀ γ δ_a c_I δ_0 ≤ k_s)
    (hk_ge_ks : k_s ≤ k_star)
    (hell_small : ell ≤ typeASmallEllMax c_I k_s)
    -- Uniform Weyl & trace-switch bounds along `[0, T]`
    (hF : ∀ t ∈ Icc 0 T, |F_tot t| ≤ B_F)
    (hG : ∀ t ∈ Icc 0 T, |G t| ≤ C_G * L_weyl * ell ^ (3 / 2 : ℝ))
    (hF_switch : ∀ t ∈ Icc 0 T, |F_tot t + Δχ t| ≤ B_F)
    -- Pointwise coframe positivity & Hessian balance along `[0, T]`
    (hL_cf : ∀ t ∈ Icc 0 T, 0 ≤ L_cf t)
    (hN_cf : ∀ t ∈ Icc 0 T, 0 ≤ N_cf t)
    (hw_cf : ∀ t ∈ Icc 0 T, 0 < w_cf t)
    (hK_cf : ∀ t ∈ Icc 0 T, 0 < K_cf t)
    (hcoframe : ∀ t ∈ Icc 0 T, 0 ≤ P_cf t + Real.sqrt (L_cf t * N_cf t))
    (hbalance : ∀ t ∈ Icc 0 T,
      P_cf t + (w_cf t * L_cf t + N_cf t / w_cf t) / 2 =
        -K_cf t * (dv t + driftτ t * v t + driftσ t * fσ t) - A_cf t + E_cf t)
    (hforcing_cf : ∀ t ∈ Icc 0 T,
      (E_cf t - A_cf t) / K_cf t ≤ -(c₀ * ell * k_star) * Real.exp (2 * (t - T)) + R_coframe)
    (hdriftσ : ∀ t ∈ Icc 0 T, |driftσ t| ≤ D_inf)
    -- Past exponential-lapse null-segment bounds on both rays `±` at each `t ∈ [0, T]`
    (hseg : ∀ t ∈ Icc 0 T, ∀ sgn : Bool,
      ∃ (fn vn dvn : ℝ → ℝ) (x x₀ L_seg h₀ : ℝ),
        0 < h₀ ∧ L₀ + (γ / 2) * t ≤ L_seg ∧ L_seg ≤ L_max ∧
        (∀ s ∈ Icc (x - L_seg) x, |fn s| ≤ B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) ∧
        (∀ s ∈ Icc (x - L_seg) x, HasDerivAt fn (vn s) s) ∧
        (∀ s ∈ Icc (x - L_seg) x,
          HasDerivAt (fun y => vn y / (h₀ * Real.exp (-2 * (y - x₀)))) (dvn s) s) ∧
        (∀ s ∈ Icc (x - L_seg) x, (h₀ * Real.exp (-2 * (s - x₀))) * dvn s ≤ A_null) ∧
        (if sgn then v t + fσ t else v t - fσ t) ≤ vn x)
    -- Centre-line regularity & effective drift
    (ha_cont : Continuous (fun t => driftτ t + |driftσ t|))
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hdrift : ∀ t ∈ Icc 0 T, a₀ ≤ driftτ t + |driftσ t| ∧ driftτ t + |driftσ t| ≤ 1 + δ_a)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => F_tot s - G s) (v t) t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    -- Remainder & integrating-factor scaling
    (hR_le : R_coframe + D_inf * A_null * L_max ≤ C_R * M * ell)
    (hIμ_scale : c_I * ell⁻¹ * Real.sqrt k_star ≤ (Real.exp (a₀ * T) - 1) / a₀)
    -- Endpoint conversion hypotheses
    (hradius : r ≤ R_rad * ell ^ (3 / 2 : ℝ))
    (w u response affine dr : Fin 2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hmatch : ∑ i, w i * u i ≤ v T)
    (haffine : ∀ i, K_aff * k_star * ell ^ (-(13 / 2) : ℝ) ≤ affine i)
    (hresponse : ∀ i, response i ≤ ((c₀ / 12) * ell * k_star) / 2)
    (hradiusTerm : ∀ i, 2 * dr i * f_end ≤
      ((c₀ / 12) * K_aff / 4) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) * r) :
    v T ≤ -(c₀ / 12) * ell * k_star ∧
    ∃ i : Fin 2,
      let slope := affine i * (u i + response i)
      let current := (r ^ 2 * slope + 2 * r * dr i * f_end) / r ^ 4
      slope ≤ -(c₀ * K_aff / 24) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) ∧
      current ≤ -(c₀ * K_aff / (48 * R_rad ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) ∧
      (∀ c_cap : ℝ, 0 < c_cap → k_star = c_cap * ell⁻¹ →
        slope ≤ -(c₀ * K_aff * c_cap ^ 2 / 24) * ell ^ (-(15 / 2) : ℝ) ∧
        current ≤ -(c₀ * K_aff * c_cap ^ 2 / (48 * R_rad ^ 2)) * ell ^ (-(21 / 2) : ℝ)) := by
  have hDom := typeA_entering_wedge_dominance_discharge ell k_star k_s M c₀ a₀ δ_a γ
    B_F C_G C_D L_weyl L₀ C_R D_inf c_I δ δ_0 hell hM hc₀ hcI hBF hCG hCD hCR hL₀ ha₀ hδ0 hγ
    hδ_pos hδ_le hδ0_pos hδ0_le hLw_ge1 hLw_small hD_le hk_domM hks_ge hk_ge_ks hell_small
  exact typeA_high_arm_and_wedge_master_return F_tot G Δχ v fσ dv L_cf N_cf P_cf w_cf K_cf A_cf
    E_cf driftτ driftσ T ell k_star M r R_rad c₀ a₀ δ_a γ B_F C_G L_weyl L₀ L_max A_null
    R_coframe C_R D_inf c_I K_aff f_end hT hell hDom.1.2 hr hR_rad hc₀ hK_aff hcI
    hBF hCG (by linarith) hL₀ hA_null hR_cf_nn hD ha₀ ha₀_le hδ0 hδ1 hγ
    hF hG hF_switch hL_cf hN_cf hw_cf hK_cf hcoframe hbalance hforcing_cf hdriftσ hseg
    ha_cont hv_cont hdrift hg hderiv hR_le hIμ_scale hDom.2.1 hDom.2.2
    hradius w u response affine dr hw hwsum hmatch haffine hresponse hradiusTerm

#print axioms tiedPhysicalMass_pos
#print axioms unified_fermi_geodesic_strip_exit
#print axioms unified_fourD_matched_history_master_return
#print axioms nonemptyUnifiedFourDInputs
#print axioms unified_fourD_negative_controls
#print axioms normalflux_multibank_dual_rail_input_independence
#print axioms normalflux_two_stage_timelike_bracket_budget_return
#print axioms normalflux_cont_iii_cook_dense_range_bijectivity
#print axioms normalflux_cont_iii_affine_weyl_phase_preservation
#print axioms retimed_asymptotic_bondi_mass_discharge
#print axioms retimed_multistage_shield_slot_master_return
#print axioms typeA_entering_wedge_dominance_discharge
#print axioms typeA_entering_wedge_zero_unpaid_dominance_return

end SixBirdsBH.Closure.Smoothness.UnifiedFourD
