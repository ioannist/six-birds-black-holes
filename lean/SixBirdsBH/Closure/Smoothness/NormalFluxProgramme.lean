import SixBirdsBH.Closure.Smoothness.FilteredPortSource
import SixBirdsBH.Access.MonogamyBound
import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Normal-Flux Finite Programme and Scoped Continuations (`prop:normalflux`, `prop:normalflux-cont`, `K39`–`K41`)

Public Lean mechanization of the algebraic, geometric, ODE/Grönwall, functional-analytic,
operator-algebraic, and spectral-entropy core of Propositions `prop:normalflux` and
`prop:normalflux-cont` (i)–(iv) (`paper/manuscript/appendices/app_o.tex:1185-1242`,
`app_j.tex:72-120`) and constants `K39`, `K40`, `K41` (`app_k_table.tex:68-72`).

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Proposition `prop:normalflux` (`K39`) — Radial collar sign-change law, Ward-to-Euler hinge, single-qubit dual-rail scalar equality, and `K39` comparison margins:**
   - Radial collar sign-change & spatial-transversality law (`θ_+ = C(r)/r`, `θ_- = -2/r`): at a
     root `r_H > 0` with `C r_H = 0` and strict radial derivative `C'(r_H) > 0`, `θ_+(r_H) = 0`,
     `θ_-(r_H) < 0`, `HasDerivAt θ_+ (C'(r_H)/r_H) r_H` with `-(C'(r_H)/r_H) < 0`, an inner
     collar (`θ_+ < 0, θ_- < 0`), and an outer collar (`θ_+ > 0, θ_- < 0`). (Earning the actual
     inward-null expansion derivative in the time-dependent conformal geometry remains an open
     public obligation.)
   - Linear right-inverse Ward-to-Euler hinge: invertible linear coframe differential `dX` +
     supplied Einstein (`divG = 0`), remaining Euler (`E_rem = 0`), and total Noether/Ward
     identity ⇒ sourced `X`-Euler equations `E_X = 0`;
   - Single-excitation dual-rail scalar equality (`O_rail = c • (N_0 + N_1)` on `Qubit`): exact
     input independence `Tr((O_rail ⊗ I_Ref) ρ) = c` for EVERY normalized joint density
     `ρ : Density (Qubit × Ref)` (arbitrary cross-rail and reference coherences included), plus
     sharp non-identical-rail control (`c_0 ≠ c_1`). (Compressing the actual quadratic source and
     its variations across all banks and contexts remains a separate open input.)
   - Finite-dimensional trace-distance purity stability `|purity ρ - purity σ| ≤ traceNorm (ρ - σ)`,
     exact `K39` early Bell YES floor `> 7/10` (`1199/1620 - 4/250 > 7/10`) and `p_yes ≤ bellOverlap`
     given the supplied positive effect `E_yes.PosSemidef`, supplied physical effect domination
     `(bellDensity - E_yes).PosSemidef`, and supplied all-trial source-comparison inequality
     `hp_yes : 1199/1620 - e_tot ≤ Tr(E_yes ρ_AB)` with `e_tot ≤ 4/250`, plus density-level
     conditioned-quantum Page prefix purity bounds (`> 2/3 - 1/128` early and `< 61/128` late)
     from `FilteredPortSource` (`bBlock`, `bData`, `bFlag`, `lateB`) under the supplied trace-norm
     distances `≤ 33/250 + 1/128` (early) and `≤ 33/500 + 1/128` (late).
2. **Proposition `prop:normalflux-cont` (i) — Future relative-stress weighted energy & integrable outgoing null flux:**
   - Under the supplied differential inequality `E' + F_out ≤ w E + s` on `[u_0, ∞)` (after an
     external onset gap `u_cut < u_0`) with `E, F_out, s ≥ 0`, uniformly bounded cumulative weight
     `0 ≤ Λ(u) ≤ W` (`Λ' = w`, `Λ(u_0) = 0`), and uniformly bounded cumulative source
     `S_int(u) ≤ S` (`S_int' = s`, `S_int(u_0) = 0`):
     uniform future energy bound `E(U) ≤ e^W (E(u_0) + S)`, uniform finite-horizon null-flux
     bound `∫_{u_0}^U F_out ≤ e^W (E(u_0) + S)`, AND global `L¹` integrability
     `IntegrableOn F_out (Set.Ici u_0) volume`.
3. **Proposition `prop:normalflux-cont` (ii) (`K40`) — Held-memory floor & commuting-decoder ceiling:**
   - General C*-algebraic commuting-decoder monogamy lift (in any C*-algebra `𝒜`, finite- or
     infinite-dimensional) for held material `D`, untouched reference `R`, and any commuting
     unital 4-positive (CP) qubit-output decoder `𝒟` of the simultaneous field (enlarged by
     arbitrary operations commuting with `D` and `R`): `held + decoder ≤ 3/2`, and given the
     supplied prepared-memory overlap `hHeld : 1 - e ≤ held` with `e ≤ 1/64000`,
     `63999/64000 ≤ held` and `decoder ≤ 32001/64000` (`K40`).
4. **Proposition `prop:normalflux-cont` (iii) (`K41`) — Small-variation cone energy, two-space Cook closed-range bijectivity, Weyl CCR generator pullback, & independent finite-dimensional unitary spectrum preservation:**
   - Two-sided outgoing-cone Grönwall energy equivalence `e^{-δ_rel} E_0 ≤ E(u) ≤ e^{δ_rel} E_0`
     (for any `E ≥ 0` obeying `|E'| ≤ α E` and `0 ≤ Λ ≤ δ_rel`);
   - Small-variation `δ_rel * exp(δ_rel) < 1/2` (`K41`) perturbation coercivity between ANY two
     real Banach spaces `H₁, H₂`: for ANY linear isometry `W₀ : H₁ →L[ℝ] H₂` (`‖W₀ v‖ = ‖v‖`,
     not assumed surjective) and ANY `W : H₁ →L[ℝ] H₂` obeying the supplied perturbation bound
     `∀ v, ‖W v - W₀ v‖ ≤ (δ_rel * Real.exp δ_rel) * ‖v‖`, proves strict coefficient bound
     `1/2 < 1 - δ_rel e^{δ_rel}` and `(1 - δ_rel e^{δ_rel}) ‖v‖ ≤ ‖W v‖ ≤ (1 + δ_rel e^{δ_rel}) ‖v‖`
     (hence `(1/2) ‖v‖ < (1 - δ_rel e^{δ_rel}) ‖v‖` for `v ≠ 0`, `≤` for all `v`),
     injectivity, closed range `IsClosed (Set.range W)`, and (genuinely needing supplied Cook
     dense range `hDense` in `H₂`) exact bijectivity `Function.Bijective W`;
   - Separate Weyl CCR generator pullback: a supplied symplectic additive equivalence `W : H₁ ≃+ H₂`
     preserves the CCR relations and equality of generator ranges `Set.range U₁ = Set.range U₂`;
   - Separate finite-dimensional unitary transport: `ρ ↦ U ρ Uᴴ` (`ρ : Density I`) preserves every
     trace power `Tr((ρ')^k) = Tr(ρ^k)`, purity, characteristic polynomial `charpoly`, and base-2
     von Neumann entropy `vnEntropyBits`. (The normal extension, affine phase match, and transport
     of the actual trace-class outgoing density remain open public obligations.)
5. **Proposition `prop:normalflux-cont` (iv) — Finite-dimensional field-OFF operator-bound entropy separation:**
   - For ANY finite-dimensional field density `ρ_field` obeying the supplied operator ceiling
     `ρ_field ≤ (1 / N_sq) • 1` (`N_sq > 0`, uniform over prior correlations with the rest) and
     ANY finite native output density `ρ_nat` of dimension `d_out = Fintype.card J ≥ 1`:
     `vnEntropyBits ρ_field ≥ renyi2EntropyBits ρ_field ≥ log_2 N_sq` and
     `log_2 d_out ≥ vnEntropyBits ρ_nat`; hence for `N_sq > d_out`,
     `vnEntropyBits ρ_field ≥ log_2 N_sq > log_2 d_out ≥ vnEntropyBits ρ_nat`,
     paired with the pure-state negative control (`S = 0 < log_2 N_sq` for `N_sq > 1`: a pure
     squeeze alone does not yield the bound without the operator ceiling `ρ_field ≤ I / N_sq`).

**Remaining written-analysis inputs (external to this Lean module, matching `app_j.tex:72-120`):**
constructing the specific 4D asymptotically flat spacetime metric and earning the actual inward-null
expansion derivative in the time-dependent conformal geometry, 5-field local action with positive
kinetic form, massless heat-kernel ground state and renormalized stress tensor, compressing the
actual quadratic source and its variations across all banks and contexts, two-stage timelike-bracket
capture dynamics deriving `hp_yes`, `e_tot ≤ 4/250`, physical effect domination
`(bellDensity - E_yes).PosSemidef`, and the early/late prefix trace-norm distances
(`≤ 33/250 + 1/128`, `≤ 33/500 + 1/128`), the weighted future relative-stress PDE multiplier and
onset-gap role deriving `hineq` on `[u_0, ∞)` in (i) (`app_j.tex:94-103`), deriving `e ≤ 1/64000`
and `hHeld` on the refined member in (ii), deriving the two-space perturbation bound
`‖W v - W₀ v‖ ≤ (δ_rel e^{δ_rel}) ‖v‖`, 4-species Cook `O(R^{-2/3})` dense-range construction,
normal extension, affine phase match, and transport of the actual trace-class outgoing density in
(iii), and the infinite-dimensional field-OFF squeezing calibration supplying `ρ_field ≤ I / N_sq`
together with the infinite-dimensional trace-class entropy return from that operator ceiling in (iv)
remain in the written analysis of `app_j.tex`.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Closure.Smoothness.FilteredPortSource
open SixBirdsBH.Replica.Scrambling

namespace SixBirdsBH.Closure.Smoothness.NormalFlux

attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

/-! ### Part 0: Proposition `prop:normalflux` (`K39`) -/

/-- Theorem 1 (`prop:normalflux` — radial collar sign-change law & linear Ward-to-Euler hinge):
1. **(Radial collar sign-change & spatial-transversality law):** If `C : ℝ → ℝ` has `C r_H = 0` at
   `r_H > 0` and strict radial derivative `HasDerivAt C dC r_H` with `dC > 0`, then `θ_+(r) = C r / r`
   and `θ_-(r) = -2 / r` satisfy `θ_+(r_H) = 0`, `θ_-(r_H) < 0`, `HasDerivAt θ_+ (dC / r_H) r_H`,
   `-(dC / r_H) < 0`, and there exists `δ > 0` such that:
   - on `(r_H - δ, r_H)` (inner collar): `r > 0`, `θ_+(r) < 0`, and `θ_-(r) < 0`;
   - on `(r_H, r_H + δ)` (outer collar): `θ_+(r) > 0` and `θ_-(r) < 0`.
   (Note: earning the actual inward-null expansion derivative in the time-dependent conformal
   geometry is a separate geometric calculation retained outside this radial collar lemma.)
2. **(Linear right-inverse Ward-to-Euler hinge):** For any invertible linear coframe differential
   `dX` on `Fin k → ℝ` (with right inverse `dX_inv`), supplied Einstein (`divG = 0`), remaining
   Euler equations (`E_rem = 0`), and the total Noether/Ward identity force the sourced `X`-Euler
   equations `E_X = 0` identically. -/
theorem normalflux_foth_outer_sign_and_ward_euler :
    (∀ (C : ℝ → ℝ) (r_H dC : ℝ), 0 < r_H → C r_H = 0 → 0 < dC → HasDerivAt C dC r_H →
      let θp : ℝ → ℝ := fun r => C r / r
      let θm : ℝ → ℝ := fun r => -2 / r
      θp r_H = 0 ∧ θm r_H < 0 ∧
      HasDerivAt θp (dC / r_H) r_H ∧ -(dC / r_H) < 0 ∧
      ∃ δ > 0,
        (∀ r, r_H - δ < r → r < r_H → 0 < r ∧ θp r < 0 ∧ θm r < 0) ∧
        (∀ r, r_H < r → r < r_H + δ → 0 < θp r ∧ θm r < 0)) ∧
    (∀ (k : ℕ) (dX dX_inv : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)),
      (∀ v, dX (dX_inv v) = v) →
      ∀ (E_X : Fin k → ℝ) (E_rem divG : (Fin k → ℝ) → ℝ),
        (∀ ξ, (∑ a : Fin k, E_X a * dX ξ a) + E_rem ξ = divG ξ) →
        (∀ ξ, divG ξ = 0) →
        (∀ ξ, E_rem ξ = 0) →
        E_X = 0) := by
  constructor
  · intro C r_H dC hrH hC0 hdC hderiv
    dsimp only
    have hrH_ne : r_H ≠ 0 := ne_of_gt hrH
    have hθp0 : C r_H / r_H = 0 := by rw [hC0, zero_div]
    have hθm0 : -2 / r_H < 0 := div_neg_of_neg_of_pos (by norm_num) hrH
    have hθp_deriv : HasDerivAt (fun r => C r / r) (dC / r_H) r_H := by
      have hd := hderiv.div (hasDerivAt_id r_H) hrH_ne
      convert hd using 1
      dsimp only [id]
      rw [hC0, mul_one, sub_zero, sq, mul_div_mul_right dC r_H hrH_ne]
    have hneg_inward : -(dC / r_H) < 0 := neg_lt_zero.mpr (div_pos hdC hrH)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hev : ∀ᶠ r in nhdsWithin r_H {r_H}ᶜ,
        |(r - r_H)⁻¹ * (C r - C r_H) - dC| < dC / 2 := by
      have hball : Metric.ball dC (dC / 2) ∈ nhds dC :=
        Metric.ball_mem_nhds dC (half_pos hdC)
      filter_upwards [hslope hball] with r hr
      simpa [Metric.mem_ball, Real.dist_eq, slope_def_field, smul_eq_mul, div_eq_inv_mul] using hr
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev
    let δ : ℝ := min δ₁ (r_H / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos hrH)
    refine ⟨hθp0, hθm0, hθp_deriv, hneg_inward, δ, hδ_pos, ?_, ?_⟩
    · intro r hlo hhi
      have hr_pos : 0 < r := by
        have : δ ≤ r_H / 2 := min_le_right _ _
        linarith
      have hdist : dist r r_H < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have : δ ≤ δ₁ := min_le_left _ _
        constructor <;> linarith
      have hne : r ≠ r_H := ne_of_lt hhi
      have hq := hδ₁ hdist hne
      rw [hC0, sub_zero, abs_lt] at hq
      have hpos_q : 0 < (r - r_H)⁻¹ * C r := by linarith [hq.1]
      have hneg_diff : r - r_H < 0 := sub_neg.mpr hhi
      have hC_neg : C r < 0 := by
        have hmul := mul_neg_of_neg_of_pos hneg_diff hpos_q
        rwa [mul_inv_cancel_left₀ (ne_of_lt hneg_diff)] at hmul
      exact ⟨hr_pos, div_neg_of_neg_of_pos hC_neg hr_pos, div_neg_of_neg_of_pos (by norm_num) hr_pos⟩
    · intro r hlo hhi
      have hr_pos : 0 < r := lt_trans hrH hlo
      have hdist : dist r r_H < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have : δ ≤ δ₁ := min_le_left _ _
        constructor <;> linarith
      have hne : r ≠ r_H := ne_of_gt hlo
      have hq := hδ₁ hdist hne
      rw [hC0, sub_zero, abs_lt] at hq
      have hpos_q : 0 < (r - r_H)⁻¹ * C r := by linarith [hq.1]
      have hpos_diff : 0 < r - r_H := sub_pos.mpr hlo
      have hC_pos : 0 < C r := by
        have hmul := mul_pos hpos_diff hpos_q
        rwa [mul_inv_cancel_left₀ (ne_of_gt hpos_diff)] at hmul
      exact ⟨div_pos hC_pos hr_pos, div_neg_of_neg_of_pos (by norm_num) hr_pos⟩
  · intro k dX dX_inv hinv E_X E_rem divG hWard hEin hRem
    funext a
    let e_a : Fin k → ℝ := fun i => if i = a then 1 else 0
    have hW := hWard (dX_inv e_a)
    rw [hinv e_a, hEin, hRem, add_zero] at hW
    have hsum : (∑ i : Fin k, E_X i * e_a i) = E_X a := by
      rw [Finset.sum_eq_single a]
      · simp [e_a]
      · intro i _ hne; simp [e_a, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsum]
    exact hW

/-- Single-excitation dual-rail source operator `c_0 N_0 + c_1 N_1` on `Qubit = span{|10⟩, |01⟩}`. -/
def dualRailSourceOp (c0 c1 : ℂ) : Matrix Qubit Qubit ℂ :=
  c0 • Matrix.single (0 : Qubit) 0 1 + c1 • Matrix.single (1 : Qubit) 1 1

/-- Theorem 2 (`prop:normalflux` — single-excitation dual-rail scalar equality + sharp control):
1. When the two rails on one single-excitation `Qubit` have identical scalar weight `c0 = c1 = c`,
   `dualRailSourceOp c c = c • 1`, so for EVERY finite reference `Ref` and EVERY normalized joint
   density `ρ : Density (Qubit × Ref)` (with arbitrary cross-rail and reference coherences),
   `Tr((dualRailSourceOp c c ⊗ₖ 1) * ρ) = c` — identically independent of `ρ`. (Compressing the
   actual quadratic source and its variations across all banks and contexts is a separate input.)
2. **Sharp negative control:** whenever `c0 ≠ c1`, for ANY reference density `σ : Density Ref`,
   the two computational-basis inputs `basisState 0 ⊗ σ` and `basisState 1 ⊗ σ` give strictly
   distinct expectations `c0 ≠ c1`. -/
theorem normalflux_colocated_rail_input_independence
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref] :
    (∀ c : ℂ, dualRailSourceOp c c = c • (1 : Matrix Qubit Qubit ℂ)) ∧
    (∀ (c : ℂ) (ρ : Density (Qubit × Ref)),
      ((dualRailSourceOp c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ.matrix).trace = c) ∧
    (∀ (c : ℂ) (ρ₁ ρ₂ : Density (Qubit × Ref)),
      ((dualRailSourceOp c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₁.matrix).trace =
      ((dualRailSourceOp c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₂.matrix).trace) ∧
    (∀ (c0 c1 : ℂ) (σ : Density Ref),
      ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState (0 : Qubit)).tensor σ).matrix).trace = c0 ∧
      ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState (1 : Qubit)).tensor σ).matrix).trace = c1 ∧
      (c0 ≠ c1 →
        ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
          ((basisState (0 : Qubit)).tensor σ).matrix).trace ≠
        ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
          ((basisState (1 : Qubit)).tensor σ).matrix).trace)) := by
  have hId : ∀ c : ℂ, dualRailSourceOp c c = c • (1 : Matrix Qubit Qubit ℂ) := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dualRailSourceOp]
  have hConst : ∀ (c : ℂ) (ρ : Density (Qubit × Ref)),
      ((dualRailSourceOp c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ.matrix).trace = c := by
    intro c ρ
    rw [hId c, Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, ρ.trace_one, smul_eq_mul, mul_one]
  have hEq : ∀ (c : ℂ) (ρ₁ ρ₂ : Density (Qubit × Ref)),
      ((dualRailSourceOp c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₁.matrix).trace =
      ((dualRailSourceOp c c ⊗ₖ (1 : Matrix Ref Ref ℂ)) * ρ₂.matrix).trace := by
    intro c ρ₁ ρ₂
    rw [hConst c ρ₁, hConst c ρ₂]
  have hCtrl : ∀ (c0 c1 : ℂ) (σ : Density Ref),
      ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState (0 : Qubit)).tensor σ).matrix).trace = c0 ∧
      ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState (1 : Qubit)).tensor σ).matrix).trace = c1 ∧
      (c0 ≠ c1 →
        ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
          ((basisState (0 : Qubit)).tensor σ).matrix).trace ≠
        ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
          ((basisState (1 : Qubit)).tensor σ).matrix).trace) := by
    intro c0 c1 σ
    have hdiag : ∀ (b : Qubit),
        ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
          ((basisState b).tensor σ).matrix).trace =
          (dualRailSourceOp c0 c1 * (basisState b).matrix).trace := by
      intro b
      change ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState b).matrix ⊗ₖ σ.matrix)).trace = _
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, σ.trace_one, mul_one]
    have h0 : ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState (0 : Qubit)).tensor σ).matrix).trace = c0 := by
      rw [hdiag 0]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, dualRailSourceOp, basisState, Density.pure,
        Matrix.vecMulVec_apply, Matrix.single_apply]
    have h1 : ((dualRailSourceOp c0 c1 ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        ((basisState (1 : Qubit)).tensor σ).matrix).trace = c1 := by
      rw [hdiag 1]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, dualRailSourceOp, basisState, Density.pure,
        Matrix.vecMulVec_apply, Matrix.single_apply]
    exact ⟨h0, h1, fun hne => by rw [h0, h1]; exact hne⟩
  exact ⟨hId, hConst, hEq, hCtrl⟩

/-- Helper: operator-norm bound `‖Matrix.diagonal v‖ ≤ c` whenever `0 ≤ c` and
`∀ i, ‖v i‖ ≤ c`. -/
private theorem nf_l2_opNorm_diagonal_le {I : Type*} [Fintype I] [DecidableEq I]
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

private theorem nf_density_sub_half_opNorm_le {I : Type*} [Fintype I] [DecidableEq I]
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
    apply nf_l2_opNorm_diagonal_le _ (1 / 2) (by norm_num)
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

/-- Finite-dimensional trace-distance purity stability for all normalized density matrices. -/
theorem nf_density_purity_stability {I : Type*} [Fintype I] [DecidableEq I]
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
      _ ≤ 1 / 2 + 1 / 2 :=
          add_le_add (nf_density_sub_half_opNorm_le ρ) (nf_density_sub_half_opNorm_le σ)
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

/-- Theorem 3 (`prop:normalflux` & `K39` — early unconditioned Bell YES `> 7/10` and normalized
Page prefix purities `> 2/3 - 1/128` early and `< 61/128` late):
1. Trace-distance purity stability `|purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)`;
2. (`K39` Bell YES) For any positive effect `E_yes` (`hE_psd : E_yes.PosSemidef`) obeying the
   supplied physical effect domination `(bellDensity - E_yes).PosSemidef` on any `ρ_AB`, given
   supplied `p_yes ≥ 1199/1620 - e_tot` with `e_tot ≤ 4/250`, proves
   `7/10 < 1199/1620 - 4/250 ≤ p_yes ≤ bellOverlap ρ_AB`;
3. (`K39` Page prefix purities) For any normalized stopped prefix densities `ρ_bBlock`, `ρ_bData`,
   `ρ_bFlag` within supplied trace-norm distance `≤ 33/250 + 1/128` of `FilteredPortSource.{bBlock,
   bData, bFlag}` and `ρ_late` within `≤ 33/500 + 1/128` of `FilteredPortSource.lateB` (exercising
   the sharp `K39` `± 1/128` margin beyond the `33/250`, `33/500` comparison allowance):
   - `2/3 - 1/128 < purity ρ_bBlock`, `2/3 - 1/128 < purity ρ_bData`, `2/3 - 1/128 < purity ρ_bFlag`,
   - `purity ρ_late < 61/128`,
   - `purity ρ_late < purity ρ_bBlock`. -/
theorem normalflux_k39_bell_and_page_prefix_return
    (ρ_AB : Density (Qubit × Qubit))
    (E_yes : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (_hE_psd : E_yes.PosSemidef)
    (hE_le : ((Evaporation.bellDensity Qubit).matrix - E_yes).PosSemidef)
    (e_tot : ℝ) (he_tot : e_tot ≤ 4 / 250)
    (hp_yes : 1199 / 1620 - e_tot ≤ (E_yes * ρ_AB.matrix).trace.re)
    (ρ_bBlock : Density (Qubit × Qubit))
    (ρ_bData ρ_bFlag : Density Qubit)
    (ρ_late : Density ((Qubit × Qubit) × Qubit))
    (hB_dist : traceNorm (ρ_bBlock.matrix - bBlock.matrix) ≤ 33 / 250 + 1 / 128)
    (hData_dist : traceNorm (ρ_bData.matrix - bData.matrix) ≤ 33 / 250 + 1 / 128)
    (hFlag_dist : traceNorm (ρ_bFlag.matrix - bFlag.matrix) ≤ 33 / 250 + 1 / 128)
    (hLate_dist : traceNorm (ρ_late.matrix - lateB.matrix) ≤ 33 / 500 + 1 / 128) :
    (∀ {I : Type} [Fintype I] [DecidableEq I] (ρ σ : Density I),
      |purity ρ - purity σ| ≤ traceNorm (ρ.matrix - σ.matrix)) ∧
    ((7 : ℝ) / 10 < (E_yes * ρ_AB.matrix).trace.re ∧
      (E_yes * ρ_AB.matrix).trace.re ≤ bellOverlap ρ_AB ∧
      (7 : ℝ) / 10 < bellOverlap ρ_AB) ∧
    ((2 : ℝ) / 3 - 1 / 128 < purity ρ_bBlock ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bData ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bFlag) ∧
    (purity ρ_late < 61 / 128) ∧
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
  have hB_err : |purity ρ_bBlock - purity bBlock| ≤ 33 / 250 + 1 / 128 :=
    (nf_density_purity_stability ρ_bBlock bBlock).trans hB_dist
  have hData_err : |purity ρ_bData - purity bData| ≤ 33 / 250 + 1 / 128 :=
    (nf_density_purity_stability ρ_bData bData).trans hData_dist
  have hFlag_err : |purity ρ_bFlag - purity bFlag| ≤ 33 / 250 + 1 / 128 :=
    (nf_density_purity_stability ρ_bFlag bFlag).trans hFlag_dist
  have hLate_err : |purity ρ_late - purity lateB| ≤ 33 / 500 + 1 / 128 :=
    (nf_density_purity_stability ρ_late lateB).trans hLate_dist
  have hB_lo : purity bBlock - (33 / 250 + 1 / 128) ≤ purity ρ_bBlock := by
    linarith [(abs_le.mp hB_err).1]
  have hD_lo : purity bData - (33 / 250 + 1 / 128) ≤ purity ρ_bData := by
    linarith [(abs_le.mp hData_err).1]
  have hF_lo : purity bFlag - (33 / 250 + 1 / 128) ≤ purity ρ_bFlag := by
    linarith [(abs_le.mp hFlag_err).1]
  have hL_hi : purity ρ_late ≤ purity lateB + (33 / 500 + 1 / 128) := by
    linarith [(abs_le.mp hLate_err).2]
  refine ⟨fun ρ σ => nf_density_purity_stability ρ σ,
    ⟨by linarith, hLeBell, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-! ### Part (i): Future relative-stress weighted energy & integrable outgoing null flux -/

/-- Theorem 4 (`prop:normalflux-cont` (i) — weighted future energy estimate and integrable
outgoing null flux):
On the future half-line `[u_0, ∞)` (carrying the external onset-gap parameter `u_cut < u_0`, whose
PDE role in establishing `hineq` on `[u_0, ∞)` is in the written analysis), suppose:
- `E, E', F_out, w, s : ℝ → ℝ` with `E', F_out, w, s` continuous on `[u_0, ∞)` and `E, F_out, s ≥ 0`;
- `HasDerivAt E (E' u) u` and `E' u + F_out u ≤ w u * E u + s u` for all `u ≥ u_0`;
- Cumulative weight `Λ` (`Λ u_0 = 0`, `HasDerivAt Λ (w u) u`, `0 ≤ Λ u ≤ W`) and cumulative
  source `S_int` (`S_int u_0 = 0`, `HasDerivAt S_int (s u) u`, `S_int u ≤ S`) are uniformly
  bounded on `[u_0, ∞)`.
Then:
1. For EVERY `U ≥ u_0`, `E U ≤ Real.exp W * (E u_0 + S)`;
2. For EVERY `U ≥ u_0`, `∫ u in u_0..U, F_out u ≤ Real.exp W * (E u_0 + S)`;
3. `F_out` is globally `L¹`-integrable on the entire future `[u_0, ∞)`:
   `MeasureTheory.IntegrableOn F_out (Set.Ici u_0) MeasureTheory.volume`. -/
theorem normalflux_cont_i_future_weighted_energy_and_null_flux
    (u_cut u_0 W S : ℝ) (_hgap : u_cut < u_0)
    (E E' F_out w s Λ S_int : ℝ → ℝ)
    (hE_nn : ∀ u ≥ u_0, 0 ≤ E u)
    (hF_nn : ∀ u ≥ u_0, 0 ≤ F_out u)
    (hs_nn : ∀ u ≥ u_0, 0 ≤ s u)
    (hE_deriv : ∀ u ≥ u_0, HasDerivAt E (E' u) u)
    (hΛ_0 : Λ u_0 = 0)
    (hΛ_deriv : ∀ u ≥ u_0, HasDerivAt Λ (w u) u)
    (hΛ_bounds : ∀ u ≥ u_0, 0 ≤ Λ u ∧ Λ u ≤ W)
    (hS_0 : S_int u_0 = 0)
    (hS_deriv : ∀ u ≥ u_0, HasDerivAt S_int (s u) u)
    (hS_bound : ∀ u ≥ u_0, S_int u ≤ S)
    (hE'_cont : ContinuousOn E' (Set.Ici u_0))
    (hF_cont : ContinuousOn F_out (Set.Ici u_0))
    (hw_cont : ContinuousOn w (Set.Ici u_0))
    (hs_cont : ContinuousOn s (Set.Ici u_0))
    (hineq : ∀ u ≥ u_0, E' u + F_out u ≤ w u * E u + s u) :
    (∀ U ≥ u_0, E U ≤ Real.exp W * (E u_0 + S)) ∧
    (∀ U ≥ u_0, ∫ u in u_0..U, F_out u ≤ Real.exp W * (E u_0 + S)) ∧
    MeasureTheory.IntegrableOn F_out (Set.Ici u_0) MeasureTheory.volume := by
  have hE_cont : ContinuousOn E (Set.Ici u_0) := fun u hu =>
    (hE_deriv u hu).continuousAt.continuousWithinAt
  have hΛ_cont : ContinuousOn Λ (Set.Ici u_0) := fun u hu =>
    (hΛ_deriv u hu).continuousAt.continuousWithinAt
  have hMain : ∀ U ≥ u_0,
      Real.exp (-Λ U) * E U + ∫ u in u_0..U, Real.exp (-Λ u) * F_out u ≤ E u_0 + S := by
    intro U hU
    have hsub_uIcc : Set.uIcc u_0 U ⊆ Set.Ici u_0 := by
      rw [Set.uIcc_of_le hU]
      exact fun u hu => hu.1
    let g : ℝ → ℝ := fun u => Real.exp (-Λ u) * E u
    let g' : ℝ → ℝ := fun u => Real.exp (-Λ u) * (E' u - w u * E u)
    have hg_deriv : ∀ u ∈ Set.uIcc u_0 U, HasDerivAt g (g' u) u := by
      intro u hu
      have hu0 : u_0 ≤ u := hsub_uIcc hu
      have h1 : HasDerivAt (fun x => Real.exp (-Λ x)) (Real.exp (-Λ u) * (-w u)) u :=
        (hΛ_deriv u hu0).neg.exp
      have hprod := h1.mul (hE_deriv u hu0)
      convert hprod using 1
      dsimp only [g']
      ring
    have hg'_cont : ContinuousOn g' (Set.uIcc u_0 U) := by
      have hexp_c : ContinuousOn (fun u => Real.exp (-Λ u)) (Set.uIcc u_0 U) :=
        Real.continuous_exp.comp_continuousOn (hΛ_cont.mono hsub_uIcc).neg
      exact hexp_c.mul ((hE'_cont.mono hsub_uIcc).sub ((hw_cont.mono hsub_uIcc).mul (hE_cont.mono hsub_uIcc)))
    have hFTC_g : ∫ u in u_0..U, g' u = g U - g u_0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_cont.intervalIntegrable
    have hFTC_s : ∫ u in u_0..U, s u = S_int U - S_int u_0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hS_deriv u (hsub_uIcc hu))
        (hs_cont.mono hsub_uIcc).intervalIntegrable
    have hF_exp_cont : ContinuousOn (fun u => Real.exp (-Λ u) * F_out u) (Set.uIcc u_0 U) :=
      (Real.continuous_exp.comp_continuousOn (hΛ_cont.mono hsub_uIcc).neg).mul
        (hF_cont.mono hsub_uIcc)
    have hpt : ∀ u ∈ Set.Icc u_0 U, g' u + Real.exp (-Λ u) * F_out u ≤ s u := by
      intro u hu
      have hu0 : u_0 ≤ u := hu.1
      have hexp_pos : 0 < Real.exp (-Λ u) := Real.exp_pos _
      have hexp_le1 : Real.exp (-Λ u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [(hΛ_bounds u hu0).1]
      have h1 : E' u - w u * E u + F_out u ≤ s u := by linarith [hineq u hu0]
      have h2 : Real.exp (-Λ u) * (E' u - w u * E u + F_out u) ≤ Real.exp (-Λ u) * s u :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
      have h3 : Real.exp (-Λ u) * s u ≤ 1 * s u :=
        mul_le_mul_of_nonneg_right hexp_le1 (hs_nn u hu0)
      dsimp only [g']
      linarith
    have hint_le : ∫ u in u_0..U, (g' u + Real.exp (-Λ u) * F_out u) ≤ ∫ u in u_0..U, s u :=
      intervalIntegral.integral_mono_on hU
        (hg'_cont.intervalIntegrable.add hF_exp_cont.intervalIntegrable)
        (hs_cont.mono hsub_uIcc).intervalIntegrable hpt
    rw [intervalIntegral.integral_add hg'_cont.intervalIntegrable hF_exp_cont.intervalIntegrable,
      hFTC_g, hFTC_s, hS_0, sub_zero] at hint_le
    have hg0 : g u_0 = E u_0 := by
      dsimp only [g]
      rw [hΛ_0, neg_zero, Real.exp_zero, one_mul]
    rw [hg0] at hint_le
    linarith [hS_bound U hU]
  have hE_bound : ∀ U ≥ u_0, E U ≤ Real.exp W * (E u_0 + S) := by
    intro U hU
    have hFint_nn : 0 ≤ ∫ u in u_0..U, Real.exp (-Λ u) * F_out u :=
      intervalIntegral.integral_nonneg hU fun u hu =>
        mul_nonneg (le_of_lt (Real.exp_pos _)) (hF_nn u hu.1)
    have hstep : Real.exp (-Λ U) * E U ≤ E u_0 + S := by linarith [hMain U hU]
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos (Λ U)))
    have hcancel : Real.exp (Λ U) * (Real.exp (-Λ U) * E U) = E U := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hRHS_nn : 0 ≤ E u_0 + S := by
      have h0 := hS_bound u_0 le_rfl
      rw [hS_0] at h0
      linarith [hE_nn u_0 le_rfl]
    have hexp_mono : Real.exp (Λ U) ≤ Real.exp W := Real.exp_le_exp.mpr (hΛ_bounds U hU).2
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp_mono hRHS_nn)
  have hF_bound : ∀ U ≥ u_0, ∫ u in u_0..U, F_out u ≤ Real.exp W * (E u_0 + S) := by
    intro U hU
    have hsub_uIcc : Set.uIcc u_0 U ⊆ Set.Ici u_0 := by
      rw [Set.uIcc_of_le hU]
      exact fun u hu => hu.1
    have hF_exp_cont : ContinuousOn (fun u => Real.exp (-Λ u) * F_out u) (Set.uIcc u_0 U) :=
      (Real.continuous_exp.comp_continuousOn (hΛ_cont.mono hsub_uIcc).neg).mul
        (hF_cont.mono hsub_uIcc)
    have hF_low : ∫ u in u_0..U, Real.exp (-W) * F_out u ≤
        ∫ u in u_0..U, Real.exp (-Λ u) * F_out u := by
      refine intervalIntegral.integral_mono_on hU
        ((hF_cont.mono hsub_uIcc).intervalIntegrable.const_mul _)
        hF_exp_cont.intervalIntegrable fun u hu => ?_
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (hΛ_bounds u hu.1).2)) (hF_nn u hu.1)
    rw [intervalIntegral.integral_const_mul] at hF_low
    have hE_term_nn : 0 ≤ Real.exp (-Λ U) * E U :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn U hU)
    have hstep : Real.exp (-W) * ∫ u in u_0..U, F_out u ≤ E u_0 + S := by
      linarith [hMain U hU]
    have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos W))
    have hcancel : Real.exp W * (Real.exp (-W) * ∫ u in u_0..U, F_out u) =
        ∫ u in u_0..U, F_out u := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hcancel] at hmul
  have hF_int : MeasureTheory.IntegrableOn F_out (Set.Ici u_0) MeasureTheory.volume := by
    let φ : ℕ → ℝ := fun n => u_0 + (n : ℝ)
    have hφ_tend : Filter.Tendsto φ Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ u_0 tendsto_natCast_atTop_atTop
    have hIoi : MeasureTheory.IntegrableOn F_out (Set.Ioi u_0) MeasureTheory.volume := by
      refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (Real.exp W * (E u_0 + S)) u_0 ?_ hφ_tend ?_
      · intro n
        exact (hF_cont.mono (fun u hu => hu.1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · filter_upwards with n
        have hU : u_0 ≤ φ n := by dsimp only [φ]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hnorm_eq : ∫ x in u_0..φ n, ‖F_out x‖ = ∫ x in u_0..φ n, F_out x :=
          intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hU] at hu
            exact Real.norm_of_nonneg (hF_nn u hu.1)
        rw [hnorm_eq]
        exact hF_bound (φ n) hU
    exact hIoi.congr_set_ae MeasureTheory.Ioi_ae_eq_Ici.symm
  exact ⟨hE_bound, hF_bound, hF_int⟩

/-! ### Part (ii): Held-memory `63999/64000` & commuting-decoder `32001/64000` (`K40`) -/

/-- Index equivalence `((D, R), Dec) ≃ Fin 8` matching `MonogamyMatrix.tripleIndex`. -/
def nfTripleIdx : (Qubit × Qubit) × Qubit ≃ Fin 8 :=
  (Equiv.prodAssoc Qubit Qubit Qubit).trans tripleIndex

/-- Held-material-`D` to reference-`R` Bell overlap in any C*-algebra `𝒜`. -/
def nfHeldMemoryBellOverlap {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ)
    (ι_D ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜) : ℝ :=
  (ω (∑ a : Qubit, ∑ b : Qubit,
    (2 : ℂ)⁻¹ • (ι_D (Matrix.single a b 1) * ι_R (Matrix.single a b 1)))).re

/-- Commuting simultaneous-field decoder to reference-`R` Bell overlap in `𝒜`. -/
def nfDecoderBellOverlap {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ)
    (ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜) : ℝ :=
  (ω (∑ a : Qubit, ∑ b : Qubit,
    (2 : ℂ)⁻¹ • (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1)))).re

private def nfFunctionalMatrix {J : Type*} [Fintype J] [DecidableEq J]
    (φ : Matrix J J ℂ →ₗ[ℂ] ℂ) : Matrix J J ℂ :=
  fun i j => φ (Matrix.single j i 1)

private theorem nf_functional_matrix_pairing {J : Type*} [Fintype J] [DecidableEq J]
    (φ : Matrix J J ℂ →ₗ[ℂ] ℂ) (X : Matrix J J ℂ) :
    (nfFunctionalMatrix φ * X).trace = φ X := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, nfFunctionalMatrix, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- Theorem 5 (`prop:normalflux-cont` (ii) & `K40` — C*-algebraic commuting-decoder monogamy):
For ANY C*-algebra `𝒜` (finite- or infinite-dimensional), ANY normalized state `ω : 𝒜 →ₚ[ℂ] ℂ`,
ANY commuting unital qubit *-subalgebras `ι_D, ι_R : M₂(ℂ) →⋆ₐ[ℂ] 𝒜` (held material `D` and
untouched reference `R`), and ANY unital 4-positive (CP) qubit-output decoder `𝒟` commuting
with both `ι_D` and `ι_R` (including arbitrary enlargements commuting with held `D` and `R`):
1. There exists an explicit induced 3-qubit density `ρ : Density (Fin 8)` reproducing both
   Bell overlaps;
2. `nfHeldMemoryBellOverlap ω ι_D ι_R + nfDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2`;
3. For any total handoff/capture error `e ≤ 1 / 64000` with `1 - e ≤ nfHeldMemoryBellOverlap`,
   `63999 / 64000 ≤ nfHeldMemoryBellOverlap ω ι_D ι_R` and
   `nfDecoderBellOverlap ω ι_R 𝒟 ≤ 1 / 2 + e ≤ 32001 / 64000` (`K40`). -/
theorem normalflux_cont_ii_held_memory_monogamy_k40
    {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι_D ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (hDR : ∀ X Y, Commute (ι_D X) (ι_R Y))
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜)
    (h𝒟1 : 𝒟 1 = 1)
    (h𝒟star : ∀ X, 𝒟 (star X) = star (𝒟 X))
    (h𝒟D : ∀ X Y, Commute (ι_D X) (𝒟 Y))
    (h𝒟R : ∀ X Y, Commute (ι_R X) (𝒟 Y))
    (h𝒟_cp4 : ∀ (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ),
      Y.PosSemidef →
      ∀ (v : Qubit × Qubit → 𝒜),
        0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          star (v p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * v q)
    (e : ℝ) (he : e ≤ 1 / 64000)
    (hHeld : 1 - e ≤ nfHeldMemoryBellOverlap ω ι_D ι_R) :
    (∃ ρ : Density (Fin 8),
      infallFidelity ρ = nfHeldMemoryBellOverlap ω ι_D ι_R ∧
      exteriorFidelity ρ = nfDecoderBellOverlap ω ι_R 𝒟) ∧
    nfHeldMemoryBellOverlap ω ι_D ι_R + nfDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2 ∧
    63999 / 64000 ≤ nfHeldMemoryBellOverlap ω ι_D ι_R ∧
    nfDecoderBellOverlap ω ι_R 𝒟 ≤ 1 / 2 + e ∧
    nfDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000 := by
  let E_DR (p q : Qubit × Qubit) : 𝒜 :=
    ι_D (Matrix.single p.1 q.1 1) * ι_R (Matrix.single p.2 q.2 1)
  have hEDR_star : ∀ p q, star (E_DR p q) = E_DR q p := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [E_DR, star_mul, ← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_single, star_one]
    exact (hDR _ _).eq.symm
  have hEDR_mul : ∀ p q r s, E_DR p q * E_DR r s = if q = r then E_DR p s else 0 := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨r1, r2⟩ ⟨s1, s2⟩
    simp only [E_DR]
    calc (ι_D (Matrix.single p1 q1 1) * ι_R (Matrix.single p2 q2 1)) *
          (ι_D (Matrix.single r1 s1 1) * ι_R (Matrix.single r2 s2 1))
        = (ι_D (Matrix.single p1 q1 1) * ι_D (Matrix.single r1 s1 1)) *
          (ι_R (Matrix.single p2 q2 1) * ι_R (Matrix.single r2 s2 1)) := by
            rw [mul_assoc, ← mul_assoc (ι_R _), (hDR _ _).eq.symm, mul_assoc, ← mul_assoc]
      _ = ι_D (Matrix.single p1 q1 1 * Matrix.single r1 s1 1) *
          ι_R (Matrix.single p2 q2 1 * Matrix.single r2 s2 1) := by rw [map_mul, map_mul]
      _ = if (q1, q2) = (r1, r2) then E_DR (p1, p2) (s1, s2) else 0 := by
            by_cases h1 : q1 = r1 <;> by_cases h2 : q2 = r2
            · subst h1; subst h2; simp [Matrix.single_mul_single_same, E_DR]
            · subst h1; simp [Matrix.single_mul_single_of_ne, h2]
            · simp [Matrix.single_mul_single_of_ne, h1]
            · simp [Matrix.single_mul_single_of_ne, h1]
  have hEDR_sum : ∑ p : Qubit × Qubit, E_DR p p = 1 := by
    have hM1 : ∑ a : Qubit, (Matrix.single a a (1 : ℂ) : Matrix Qubit Qubit ℂ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two]
    calc ∑ p : Qubit × Qubit, E_DR p p
        = ∑ a : Qubit, ∑ b : Qubit, ι_D (Matrix.single a a 1) * ι_R (Matrix.single b b 1) :=
            Fintype.sum_prod_type _
      _ = (∑ a : Qubit, ι_D (Matrix.single a a 1)) * (∑ b : Qubit, ι_R (Matrix.single b b 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ι_D 1 * ι_R 1 := by rw [← map_sum, ← map_sum, hM1]
      _ = 1 := by rw [map_one, map_one, one_mul]
  have hEDR_comm_D : ∀ p q Z, Commute (E_DR p q) (𝒟 Z) := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩ Z
    exact (h𝒟D _ Z).mul_left (h𝒟R _ Z)
  let blockOf (p q : Qubit × Qubit) : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ :=
    { toFun := fun X => Matrix.of fun a b => X (nfTripleIdx (p, a)) (nfTripleIdx (q, b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ_DRD : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] 𝒜 :=
    ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
      (LinearMap.mulLeft ℂ (E_DR p q)).comp (𝒟.comp (blockOf p q))
  have hΦ_apply : ∀ X, Φ_DRD X =
      ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
        E_DR p q * 𝒟 (Matrix.of fun a b => X (nfTripleIdx (p, a)) (nfTripleIdx (q, b))) := by
    intro X
    simp only [Φ_DRD, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, blockOf,
      LinearMap.coe_mk, AddHom.coe_mk]
  have hΦ_one : Φ_DRD 1 = 1 := by
    rw [hΦ_apply]
    have hblk : ∀ p q : Qubit × Qubit,
        (Matrix.of fun a b => (1 : Matrix (Fin 8) (Fin 8) ℂ) (nfTripleIdx (p, a)) (nfTripleIdx (q, b))) =
          if p = q then 1 else 0 := by
      intro p q; ext a b
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, Matrix.of_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
          Prod.mk.injEq, true_and]
      · simp only [hpq, ↓reduceIte, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, false_and]
    simp_rw [hblk]
    have hrow : ∀ p : Qubit × Qubit,
        (∑ q : Qubit × Qubit, E_DR p q * 𝒟 (if p = q then 1 else 0)) = E_DR p p := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, h𝒟1, mul_one]
      · intro q _ hne; simp only [hne.symm, ↓reduceIte, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hrow]
    exact hEDR_sum
  have hΦ_star : ∀ X, Φ_DRD (star X) = star (Φ_DRD X) := by
    intro X
    rw [hΦ_apply, hΦ_apply, star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hblk_star :
        (Matrix.of fun a b => (star X) (nfTripleIdx (q, a)) (nfTripleIdx (p, b))) =
          star (Matrix.of fun a b => X (nfTripleIdx (p, a)) (nfTripleIdx (q, b))) := by
      ext a b; simp
    have hc := hEDR_comm_D q p (star (Matrix.of fun a b => X (nfTripleIdx (p, a)) (nfTripleIdx (q, b))))
    rw [h𝒟star] at hc
    rw [hblk_star, h𝒟star, star_mul, hEDR_star p q, hc.eq]
  have hΦ_pos : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, X.PosSemidef → 0 ≤ Φ_DRD X := by
    intro X hX
    let Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ :=
      X.submatrix nfTripleIdx nfTripleIdx
    have hcp := h𝒟_cp4 Y (hX.submatrix nfTripleIdx) (fun p => E_DR (0, 0) p)
    have heq : (∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
        star (E_DR (0, 0) p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * E_DR (0, 0) q) =
        Φ_DRD X := by
      rw [hΦ_apply]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hEDR_star (0, 0) p, mul_assoc, (hEDR_comm_D (0, 0) q _).eq.symm, ← mul_assoc,
        hEDR_mul p (0, 0) (0, 0) q, if_pos rfl]
      rfl
    rw [← heq]; exact hcp
  let φ : Matrix (Fin 8) (Fin 8) ℂ →ₗ[ℂ] ℂ := ω.toLinearMap.comp Φ_DRD
  have hφ_pos : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, X.PosSemidef → 0 ≤ φ X :=
    fun X hX => ω.map_nonneg (hΦ_pos X hX)
  have hφ_star : ∀ X : Matrix (Fin 8) (Fin 8) ℂ, φ (star X) = star (φ X) := by
    intro X; change ω (Φ_DRD (star X)) = star (ω (Φ_DRD X)); rw [hΦ_star X, map_star]
  have hρ_psd : (nfFunctionalMatrix φ).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      change star (φ (Matrix.single i j 1)) = φ (Matrix.single j i 1)
      rw [← hφ_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
    · intro x
      have he := nf_functional_matrix_pairing φ (Matrix.vecMulVec x (star x))
      rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at he
      rw [he]
      exact hφ_pos _ (Matrix.posSemidef_vecMulVec_self_star x)
  have hρ_tr : (nfFunctionalMatrix φ).trace = 1 := by
    have h1 := nf_functional_matrix_pairing φ 1
    rw [Matrix.mul_one] at h1
    rw [h1]; change ω (Φ_DRD 1) = 1; rw [hΦ_one, hω]
  let ρ : Density (Fin 8) := ⟨nfFunctionalMatrix φ, hρ_psd, hρ_tr⟩
  have hInfall_Φ : Φ_DRD infallProjector =
      ∑ a : Qubit, ∑ b : Qubit,
        (2 : ℂ)⁻¹ • (ι_D (Matrix.single a b 1) * ι_R (Matrix.single a b 1)) := by
    rw [hΦ_apply]
    have hblk : ∀ p q : Qubit × Qubit,
        (Matrix.of fun a b => infallProjector (nfTripleIdx (p, a)) (nfTripleIdx (q, b))) =
          (if p.1 = p.2 ∧ q.1 = q.2 then (2 : ℂ)⁻¹ else 0) • (1 : Matrix Qubit Qubit ℂ) := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩; ext a b
      simp only [infallProjector, nfTripleIdx, relocate, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, bell_density_entry]
      split_ifs <;> simp
    simp_rw [hblk, map_smul, h𝒟1, mul_smul_comm, mul_one]
    simp only [E_DR, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte, zero_smul, add_zero,
      zero_add, Fin.reduceEq, and_false, false_and, and_self]
  have hExt_Φ : Φ_DRD exteriorProjector =
      ∑ a : Qubit, ∑ b : Qubit,
        (2 : ℂ)⁻¹ • (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1)) := by
    rw [hΦ_apply]
    have hblk : ∀ p q : Qubit × Qubit,
        (Matrix.of fun a b => exteriorProjector (nfTripleIdx (p, a)) (nfTripleIdx (q, b))) =
          if p.1 = q.1 then (2 : ℂ)⁻¹ • Matrix.single p.2 q.2 (1 : ℂ) else 0 := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩; ext a b
      simp only [exteriorProjector, nfTripleIdx, relocate, Equiv.trans_apply,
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
    have hM1 : ∑ m : Qubit, ι_D (Matrix.single m m 1) = 1 := by
      have h1 : ∑ m : Qubit, (Matrix.single m m (1 : ℂ) : Matrix Qubit Qubit ℂ) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, Fin.sum_univ_two]
      rw [← map_sum, h1, map_one]
    calc ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          E_DR p q * 𝒟 (if p.1 = q.1 then (2 : ℂ)⁻¹ • Matrix.single p.2 q.2 1 else 0)
        = ∑ m : Qubit, ∑ a : Qubit, ∑ n : Qubit, ∑ b : Qubit,
            E_DR (m, a) (n, b) *
              𝒟 (if m = n then (2 : ℂ)⁻¹ • Matrix.single a b 1 else 0) := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ m : Qubit, ∑ a : Qubit, ∑ b : Qubit,
            E_DR (m, a) (m, b) * ((2 : ℂ)⁻¹ • 𝒟 (Matrix.single a b 1)) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single m]
          · simp only [↓reduceIte, map_smul]
          · intro n _ hne; simp only [hne.symm, ↓reduceIte, map_zero, mul_zero, Finset.sum_const_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a : Qubit, ∑ b : Qubit,
            (2 : ℂ)⁻¹ • ((∑ m : Qubit, ι_D (Matrix.single m m 1)) *
              (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [E_DR, mul_smul_comm, ← Finset.smul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ a : Qubit, ∑ b : Qubit,
            (2 : ℂ)⁻¹ • (ι_R (Matrix.single a b 1) * 𝒟 (Matrix.single a b 1)) := by
          simp only [hM1, one_mul]
  have hInfall : infallFidelity ρ = nfHeldMemoryBellOverlap ω ι_D ι_R := by
    unfold infallFidelity nfHeldMemoryBellOverlap
    rw [Matrix.trace_mul_comm]
    change ((nfFunctionalMatrix φ * infallProjector).trace).re = _
    rw [nf_functional_matrix_pairing]
    change (ω (Φ_DRD infallProjector)).re = _
    rw [hInfall_Φ]
  have hExt : exteriorFidelity ρ = nfDecoderBellOverlap ω ι_R 𝒟 := by
    unfold exteriorFidelity nfDecoderBellOverlap
    rw [Matrix.trace_mul_comm]
    change ((nfFunctionalMatrix φ * exteriorProjector).trace).re = _
    rw [nf_functional_matrix_pairing]
    change (ω (Φ_DRD exteriorProjector)).re = _
    rw [hExt_Φ]
  have hMono : nfHeldMemoryBellOverlap ω ι_D ι_R + nfDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2 := by
    rw [← hInfall, ← hExt]
    exact all_density_monogamy ρ
  refine ⟨⟨ρ, hInfall, hExt⟩, hMono, by linarith, by linarith, by linarith⟩

/-! ### Part (iii): Small-variation `δ_rel e^{δ_rel} < 1/2` (`K41`), Cook bijectivity & spectrum preservation -/

/-- Theorem 6 (`prop:normalflux-cont` (iii) & `K41` — outgoing-cone Grönwall energy equivalence,
closed-range coercivity under `δ_rel * exp(δ_rel) < 1/2`, and Cook dense-range ⇒ bijectivity):
1. **(Two-sided outgoing-cone energy equivalence):** If `E ≥ 0` satisfies `|E' u| ≤ α u * E u`
   on `[u_0, ∞)` with cumulative variation `Λ u_0 = 0`, `HasDerivAt Λ (α u) u`, and
   `0 ≤ Λ u ≤ δ_rel`, then for EVERY `U ≥ u_0`:
   `Real.exp (-δ_rel) * E u_0 ≤ E U ∧ E U ≤ Real.exp δ_rel * E u_0`;
2. **(Two-space Banach closed-range + Cook dense-range ⇒ bijective one-particle wave map):** For ANY
   two real Banach spaces `H₁, H₂`, ANY linear isometry `W₀ : H₁ →L[ℝ] H₂` (`∀ v, ‖W₀ v‖ = ‖v‖`,
   NOT assumed surjective), ANY continuous linear wave map `W : H₁ →L[ℝ] H₂`, and ANY `δ_rel ≥ 0`
   satisfying `δ_rel * Real.exp δ_rel < 1 / 2` (`K41`), given the supplied perturbation bound
   `∀ v, ‖W v - W₀ v‖ ≤ (δ_rel * Real.exp δ_rel) * ‖v‖`:
   - Two-sided uniform coercivity & boundedness:
     `1 / 2 < 1 - δ_rel * Real.exp δ_rel` and
     `(1 - δ_rel * Real.exp δ_rel) * ‖v‖ ≤ ‖W v‖ ≤ (1 + δ_rel * Real.exp δ_rel) * ‖v‖`;
   - Exact injectivity (`Function.Injective W`);
   - Exact closed range (`IsClosed (Set.range W)`);
   - Combined with supplied Cook dense range in `H₂` (`∀ y : H₂, ∀ ε > 0, ∃ x : H₁, ‖W x - y‖ < ε`),
     which is genuinely indispensable because `W₀` is not assumed surjective, exact bijectivity
     (`Function.Bijective W`)! -/
theorem normalflux_cont_iii_cone_energy_and_bijective_wave_map :
    (∀ (u_0 δ_rel : ℝ) (E E' α Λ : ℝ → ℝ),
      (∀ u ≥ u_0, 0 ≤ E u) →
      (∀ u ≥ u_0, HasDerivAt E (E' u) u) →
      (∀ u ≥ u_0, |E' u| ≤ α u * E u) →
      Λ u_0 = 0 →
      (∀ u ≥ u_0, HasDerivAt Λ (α u) u) →
      (∀ u ≥ u_0, 0 ≤ Λ u ∧ Λ u ≤ δ_rel) →
      ∀ U ≥ u_0, Real.exp (-δ_rel) * E u_0 ≤ E U ∧ E U ≤ Real.exp δ_rel * E u_0) ∧
    (∀ {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
      (W W₀ : H₁ →L[ℝ] H₂) (δ_rel : ℝ),
      (∀ v : H₁, ‖W₀ v‖ = ‖v‖) →
      0 ≤ δ_rel → δ_rel * Real.exp δ_rel < 1 / 2 →
      (∀ v : H₁, ‖W v - W₀ v‖ ≤ (δ_rel * Real.exp δ_rel) * ‖v‖) →
      (1 / 2 < 1 - δ_rel * Real.exp δ_rel) ∧
      (∀ v : H₁, (1 - δ_rel * Real.exp δ_rel) * ‖v‖ ≤ ‖W v‖ ∧
        ‖W v‖ ≤ (1 + δ_rel * Real.exp δ_rel) * ‖v‖) ∧
      Function.Injective W ∧
      IsClosed (Set.range W) ∧
      ((∀ y : H₂, ∀ ε > 0, ∃ x : H₁, ‖W x - y‖ < ε) → Function.Bijective W)) := by
  constructor
  · intro u_0 δ_rel E E' α Λ hE_nn hE_d hE_bnd hΛ0 hΛ_d hΛ_b U hU
    have hUpper : E U ≤ Real.exp (Λ U) * E u_0 := by
      let g : ℝ → ℝ := fun u => Real.exp (-Λ u) * E u
      have hg_deriv : ∀ u ≥ u_0, HasDerivAt g (Real.exp (-Λ u) * (E' u - α u * E u)) u := by
        intro u hu0
        have h1 : HasDerivAt (fun x => Real.exp (-Λ x) * E x)
            (Real.exp (-Λ u) * (-α u) * E u + Real.exp (-Λ u) * E' u) u :=
          (hΛ_d u hu0).neg.exp.mul (hE_d u hu0)
        convert h1 using 1; ring
      have hanti : AntitoneOn g (Set.Icc u_0 U) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u_0 U)
        · exact fun u hu => (hg_deriv u hu.1).continuousAt.continuousWithinAt
        · exact fun u hu => (hg_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu0 : u_0 ≤ u := (interior_subset hu).1
          rw [(hg_deriv u hu0).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (by linarith [(abs_le.mp (hE_bnd u hu0)).2])
      have hle := hanti ⟨le_rfl, hU⟩ ⟨hU, le_rfl⟩ hU
      dsimp only [g] at hle
      rw [hΛ0, neg_zero, Real.exp_zero, one_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (Λ U)))
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    have hLower : Real.exp (-Λ U) * E u_0 ≤ E U := by
      let h : ℝ → ℝ := fun u => Real.exp (Λ u) * E u
      have hh_deriv : ∀ u ≥ u_0, HasDerivAt h (Real.exp (Λ u) * (E' u + α u * E u)) u := by
        intro u hu0
        have h1 : HasDerivAt (fun x => Real.exp (Λ x) * E x)
            (Real.exp (Λ u) * α u * E u + Real.exp (Λ u) * E' u) u :=
          (hΛ_d u hu0).exp.mul (hE_d u hu0)
        convert h1 using 1; ring
      have hmono : MonotoneOn h (Set.Icc u_0 U) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc u_0 U)
        · exact fun u hu => (hh_deriv u hu.1).continuousAt.continuousWithinAt
        · exact fun u hu => (hh_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu0 : u_0 ≤ u := (interior_subset hu).1
          rw [(hh_deriv u hu0).deriv]
          exact mul_nonneg (le_of_lt (Real.exp_pos _))
            (by linarith [(abs_le.mp (hE_bnd u hu0)).1])
      have hle := hmono ⟨le_rfl, hU⟩ ⟨hU, le_rfl⟩ hU
      dsimp only [h] at hle
      rw [hΛ0, Real.exp_zero, one_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-Λ U)))
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hE0_nn : 0 ≤ E u_0 := hE_nn u_0 le_rfl
    exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hΛ_b U hU).2)) hE0_nn).trans hLower,
      hUpper.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hΛ_b U hU).2) hE0_nn)⟩
  · intro H₁ H₂ _ _ _ _ _ _ W W₀ δ_rel hW0 _ hδ hpert
    set η : ℝ := δ_rel * Real.exp δ_rel
    have hc_pos : 0 < 1 - η := by linarith
    have hBounds : ∀ v : H₁, (1 - η) * ‖v‖ ≤ ‖W v‖ ∧ ‖W v‖ ≤ (1 + η) * ‖v‖ := by
      intro v
      have hp := hpert v
      have hW0v : ‖W₀ v‖ = ‖v‖ := hW0 v
      have hlow : ‖W₀ v‖ - ‖W v‖ ≤ ‖W v - W₀ v‖ := by
        have h1 : ‖W₀ v‖ - ‖W v‖ ≤ ‖W₀ v - W v‖ := norm_sub_norm_le (W₀ v) (W v)
        rwa [norm_sub_rev] at h1
      have hhigh : ‖W v‖ - ‖W₀ v‖ ≤ ‖W v - W₀ v‖ := norm_sub_norm_le (W v) (W₀ v)
      constructor <;> linarith
    have hInj : Function.Injective W := by
      intro u v huv
      have hdiff : W (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have h0 : (1 - η) * ‖u - v‖ ≤ 0 := by
        have h := (hBounds (u - v)).1
        rw [hdiff, norm_zero] at h
        exact h
      have hnorm0 : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hClosed : IsClosed (Set.range W) := by
      rw [← isSeqClosed_iff_isClosed]
      intro yseq y hyseq htend
      choose xseq hxseq using hyseq
      have hCauchy_y : CauchySeq yseq := htend.cauchySeq
      have hCauchy_x : CauchySeq xseq := by
        rw [Metric.cauchySeq_iff] at hCauchy_y ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hCauchy_y ((1 - η) * ε) (mul_pos hc_pos hε)
        refine ⟨N, fun m hm n hn => ?_⟩
        have hdist_y := hN m hm n hn
        rw [dist_eq_norm, ← hxseq m, ← hxseq n, ← map_sub] at hdist_y
        have hlb := (hBounds (xseq m - xseq n)).1
        rw [dist_eq_norm]
        nlinarith
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hCauchy_x
      have hWx : Filter.Tendsto (fun n => W (xseq n)) Filter.atTop (nhds (W x)) :=
        (W.continuous.tendsto x).comp hx
      have hWy : Filter.Tendsto (fun n => W (xseq n)) Filter.atTop (nhds y) := by
        simpa only [hxseq] using htend
      exact ⟨x, tendsto_nhds_unique hWx hWy⟩
    refine ⟨by linarith, hBounds, hInj, hClosed, ?_⟩
    intro hDense
    refine ⟨hInj, fun y => ?_⟩
    have hmem : y ∈ closure (Set.range W) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hx⟩ := hDense y ε hε
      exact ⟨W x, ⟨x, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact hx⟩
    rwa [hClosed.closure_eq] at hmem

/-- Base-2 von Neumann entropy `S_vN(ρ) = ∑_i (-λ_i log λ_i) / log 2` of a finite density. -/
def vnEntropyBits {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) : ℝ :=
  (∑ i : I, Real.negMulLog (ρ.positive.1.eigenvalues i)) / Real.log 2

/-- Base-2 Rényi-2 entropy `S_2(ρ) = -log(Tr(ρ²)) / log 2` of a finite density. -/
def renyi2EntropyBits {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) : ℝ :=
  -Real.log (purity ρ) / Real.log 2

/-- Theorem 7 (`prop:normalflux-cont` (iii) — separate laws: symplectic Weyl CCR generator
pullback & finite-dimensional unitary spectrum preservation):
1. **(Weyl CCR generator pullback):** For any supplied symplectic additive equivalence `W : H₁ ≃+ H₂`
   preserving `σ₂ (W u) (W v) = σ₁ u v` and any Weyl CCR family `U₂ : H₂ → 𝒜` (`U₂(f) U₂(g) =
   exp(-i σ₂(f,g)/2) U₂(f+g)`), the pullback `U₁(f) := U₂(W f)` obeys the exact CCR law for
   `σ₁`, maps `0 ↦ 1`, preserves adjoints `U₁(-f) = star (U₁ f)`, and has identical generator range
   `Set.range U₁ = Set.range U₂`;
2. **(Independent finite-dimensional unitary spectrum preservation):** For any finite density
   `ρ : Density I` and unitary `U : Matrix.unitaryGroup I ℂ`, `ρ' := U ρ Uᴴ` is a valid normalized
   `Density I` with identical trace powers `Tr((ρ')^k) = Tr(ρ^k)` (`∀ k`), identical purity and
   `renyi2EntropyBits`, identical `charpoly`, and identical `vnEntropyBits`.
   (Note: normal extension to the outgoing von Neumann algebra, affine phase match, and transport
   of the actual infinite-dimensional trace-class density are separate open obligations.) -/
theorem normalflux_cont_iii_weyl_isomorphism_and_spectrum_preservation :
    (∀ {H₁ H₂ 𝒜 : Type*} [AddCommGroup H₁] [AddCommGroup H₂] [Ring 𝒜] [Algebra ℂ 𝒜] [Star 𝒜]
      (σ₁ : H₁ → H₁ → ℝ) (σ₂ : H₂ → H₂ → ℝ)
      (W : H₁ ≃+ H₂) (_hσ : ∀ u v, σ₂ (W u) (W v) = σ₁ u v)
      (U₂ : H₂ → 𝒜)
      (_hCCR : ∀ f g, U₂ f * U₂ g =
        Complex.exp (-Complex.I * ((σ₂ f g / 2 : ℝ) : ℂ)) • U₂ (f + g))
      (_h0 : U₂ 0 = 1)
      (_hstar : ∀ f, U₂ (-f) = star (U₂ f)),
      let U₁ : H₁ → 𝒜 := fun f => U₂ (W f)
      (∀ f g, U₁ f * U₁ g =
        Complex.exp (-Complex.I * ((σ₁ f g / 2 : ℝ) : ℂ)) • U₁ (f + g)) ∧
      U₁ 0 = 1 ∧
      (∀ f, U₁ (-f) = star (U₁ f)) ∧
      Set.range U₁ = Set.range U₂) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I]
      (ρ : Density I) (U : Matrix.unitaryGroup I ℂ),
      ∃ ρ' : Density I,
        ρ'.matrix = U.val * ρ.matrix * U.valᴴ ∧
        (∀ k : ℕ, (ρ'.matrix ^ k).trace = (ρ.matrix ^ k).trace) ∧
        purity ρ' = purity ρ ∧
        renyi2EntropyBits ρ' = renyi2EntropyBits ρ ∧
        ρ'.matrix.charpoly = ρ.matrix.charpoly ∧
        vnEntropyBits ρ' = vnEntropyBits ρ) := by
  constructor
  · intro H₁ H₂ 𝒜 _ _ _ _ _ σ₁ σ₂ W hσ U₂ hCCR h0 hstar
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f g
      rw [hCCR (W f) (W g), hσ f g, ← map_add]
    · rw [map_zero, h0]
    · intro f
      rw [map_neg, hstar (W f)]
    · ext a
      constructor
      · rintro ⟨f, rfl⟩; exact ⟨W f, rfl⟩
      · rintro ⟨g, rfl⟩; exact ⟨W.symm g, by simp⟩
  · intro I _ _ ρ U
    have hUUh : U.val * U.valᴴ = 1 := U.property.2
    have hUhU : U.valᴴ * U.val = 1 := U.property.1
    have hpsd' : (U.val * ρ.matrix * U.valᴴ).PosSemidef := by
      simpa only [Matrix.mul_assoc] using ρ.positive.mul_mul_conjTranspose_same U.val
    have htr' : (U.val * ρ.matrix * U.valᴴ).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, ρ.trace_one]
    let ρ' : Density I := ⟨U.val * ρ.matrix * U.valᴴ, hpsd', htr'⟩
    have hpow : ∀ k : ℕ, ρ'.matrix ^ k = U.val * (ρ.matrix ^ k) * U.valᴴ := by
      intro k
      induction k with
      | zero => simp [pow_zero, hUUh]
      | succ n ih =>
        calc ρ'.matrix ^ (n + 1)
            = ρ'.matrix ^ n * ρ'.matrix := pow_succ _ _
          _ = (U.val * ρ.matrix ^ n * U.valᴴ) * (U.val * ρ.matrix * U.valᴴ) := by rw [ih]
          _ = U.val * ρ.matrix ^ n * ((U.valᴴ * U.val) * ρ.matrix) * U.valᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U.val * (ρ.matrix ^ n * ρ.matrix) * U.valᴴ := by
                rw [hUhU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = U.val * ρ.matrix ^ (n + 1) * U.valᴴ := by rw [pow_succ]
    have htr_pow : ∀ k : ℕ, (ρ'.matrix ^ k).trace = (ρ.matrix ^ k).trace := by
      intro k
      rw [hpow k, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]
    have hpurity : purity ρ' = purity ρ := by
      unfold purity
      have h2 := htr_pow 2
      simp only [sq] at h2
      rw [h2]
    have hrenyi : renyi2EntropyBits ρ' = renyi2EntropyBits ρ := by
      unfold renyi2EntropyBits; rw [hpurity]
    have hchar : ρ'.matrix.charpoly = ρ.matrix.charpoly := by
      change (U.val * ρ.matrix * U.valᴴ).charpoly = ρ.matrix.charpoly
      rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUhU, Matrix.mul_one]
    have hvn : vnEntropyBits ρ' = vnEntropyBits ρ := by
      have hcp : ∀ M : Matrix I I ℂ, (hM : M.IsHermitian) →
          M.charpoly = ∏ i : I, (Polynomial.X - Polynomial.C (hM.eigenvalues i : ℂ)) := by
        intro M hM
        let Q : Matrix.unitaryGroup I ℂ := hM.eigenvectorUnitary
        have hQhQ : Q.valᴴ * Q.val = 1 := Q.property.1
        have hspec : M = Q.val * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Q.valᴴ :=
          hM.spectral_theorem
        have hdiag_cp : M.charpoly =
            (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))).charpoly := by
          conv_lhs => rw [hspec]
          rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQhQ, Matrix.mul_one]
        rw [hdiag_cp, Matrix.charpoly_diagonal]
      have hprod_eq :
          (∏ i : I, (Polynomial.X - Polynomial.C (ρ'.positive.1.eigenvalues i : ℂ))) =
          (∏ i : I, (Polynomial.X - Polynomial.C (ρ.positive.1.eigenvalues i : ℂ))) := by
        rw [← hcp ρ'.matrix ρ'.positive.1, ← hcp ρ.matrix ρ.positive.1, hchar]
      have hroots_fn : ∀ (f : I → ℂ),
          (∏ i : I, (Polynomial.X - Polynomial.C (f i))).roots =
          Multiset.map f Finset.univ.val := by
        intro f
        have hpeq : (∏ i : I, (Polynomial.X - Polynomial.C (f i))) =
            ((Multiset.map f Finset.univ.val).map (fun a => Polynomial.X - Polynomial.C a)).prod := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
        rw [hpeq, Polynomial.roots_multiset_prod_X_sub_C]
      have hroots :
          Multiset.map (fun i => (ρ'.positive.1.eigenvalues i : ℂ)) Finset.univ.val =
          Multiset.map (fun i => (ρ.positive.1.eigenvalues i : ℂ)) Finset.univ.val := by
        rw [← hroots_fn (fun i => (ρ'.positive.1.eigenvalues i : ℂ)),
          ← hroots_fn (fun i => (ρ.positive.1.eigenvalues i : ℂ)), hprod_eq]
      have hroots_re :
          Multiset.map (fun i => ρ'.positive.1.eigenvalues i) Finset.univ.val =
          Multiset.map (fun i => ρ.positive.1.eigenvalues i) Finset.univ.val := by
        have hm := congrArg (Multiset.map Complex.re) hroots
        simpa [Multiset.map_map, Function.comp_def] using hm
      unfold vnEntropyBits
      congr 1
      have hsum_eq :
          (Multiset.map Real.negMulLog
            (Multiset.map (fun i => ρ'.positive.1.eigenvalues i) Finset.univ.val)).sum =
          (Multiset.map Real.negMulLog
            (Multiset.map (fun i => ρ.positive.1.eigenvalues i) Finset.univ.val)).sum :=
        congrArg (fun m => (Multiset.map Real.negMulLog m).sum) hroots_re
      calc ∑ i : I, Real.negMulLog (ρ'.positive.1.eigenvalues i)
          = (Multiset.map Real.negMulLog
              (Multiset.map (fun i => ρ'.positive.1.eigenvalues i) Finset.univ.val)).sum := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl
        _ = (Multiset.map Real.negMulLog
              (Multiset.map (fun i => ρ.positive.1.eigenvalues i) Finset.univ.val)).sum := hsum_eq
        _ = ∑ i : I, Real.negMulLog (ρ.positive.1.eigenvalues i) := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_map]; rfl
    exact ⟨ρ', rfl, htr_pow, hpurity, hrenyi, hchar, hvn⟩

/-! ### Part (iv): Field-OFF operator-bound entropy separation -/

/-- Helper: trace of `ρ²` equals `∑_i (ev i)²`. -/
private theorem purity_eq_sum_sq_eigenvalues {I : Type*} [Fintype I] [DecidableEq I]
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
private theorem sum_eigenvalues_eq_one {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) :
    ∑ i : I, ρ.positive.1.eigenvalues i = 1 := by
  have ht := congrArg Complex.re ρ.positive.1.trace_eq_sum_eigenvalues
  rw [ρ.trace_one, Complex.one_re] at ht
  simpa only [Complex.re_sum, Complex.ofReal_re] using ht.symm

/-- Theorem 8 (`prop:normalflux-cont` (iv) — field-OFF operator-bound entropy separation and
pure-squeeze negative control):
1. **(Operator bound ⇒ eigenvalue ceiling):** If `ρ_field : Density I` satisfies
   `((N_sq⁻¹ : ℝ) : ℂ) • 1 - ρ_field.matrix` is `PosSemidef` (`N_sq > 0`), then EVERY
   eigenvalue `λ_i` satisfies `0 ≤ λ_i ≤ N_sq⁻¹`, `purity ρ_field ≤ N_sq⁻¹`, and
   `Real.log N_sq / Real.log 2 ≤ renyi2EntropyBits ρ_field`;
2. **(Universal `S_vN ≥ S_2`):** For EVERY finite density `ρ : Density I`,
   `renyi2EntropyBits ρ ≤ vnEntropyBits ρ`;
3. **(Universal native-dimension ceiling):** For EVERY finite density `ρ_nat : Density J`
   (`[Nonempty J]`), `vnEntropyBits ρ_nat ≤ Real.log (Fintype.card J : ℝ) / Real.log 2`;
4. **(Strict entropy separation for `N_sq > d_out`):** Whenever `(Fintype.card J : ℝ) < N_sq`
   and `ρ_field ≤ (1 / N_sq) • 1`,
   `vnEntropyBits ρ_field ≥ renyi2EntropyBits ρ_field ≥ Real.log N_sq / Real.log 2 >
     Real.log (Fintype.card J : ℝ) / Real.log 2 ≥ vnEntropyBits ρ_nat`;
5. **(Sharp pure-state negative control, `app_j.tex:119`):** For any pure basis state
   `basisState i₀ : Density I`, `purity = 1`, `renyi2EntropyBits = 0`, `vnEntropyBits = 0`,
   so for any `N_sq > 1`, `vnEntropyBits (basisState i₀) = 0 < Real.log N_sq / Real.log 2`
   (a pure squeezed state alone cannot give the bound without the operator ceiling `ρ ≤ I/N_sq`). -/
theorem normalflux_cont_iv_field_off_operator_bound_entropy_separation
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ_field : Density I) (ρ_nat : Density J) (N_sq : ℝ) (_hN_pos : 0 < N_sq)
    (hop : (((N_sq⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ) - ρ_field.matrix).PosSemidef) :
    (∀ i : I, 0 ≤ ρ_field.positive.1.eigenvalues i ∧
      ρ_field.positive.1.eigenvalues i ≤ N_sq⁻¹) ∧
    (0 < purity ρ_field ∧ purity ρ_field ≤ N_sq⁻¹) ∧
    (Real.log N_sq / Real.log 2 ≤ renyi2EntropyBits ρ_field) ∧
    (renyi2EntropyBits ρ_field ≤ vnEntropyBits ρ_field) ∧
    (vnEntropyBits ρ_nat ≤ Real.log (Fintype.card J : ℝ) / Real.log 2) ∧
    ((Fintype.card J : ℝ) < N_sq →
      Real.log (Fintype.card J : ℝ) / Real.log 2 < Real.log N_sq / Real.log 2 ∧
      vnEntropyBits ρ_nat < vnEntropyBits ρ_field) ∧
    (∀ (i₀ : I),
      purity (basisState i₀) = 1 ∧
      renyi2EntropyBits (basisState i₀) = 0 ∧
      vnEntropyBits (basisState i₀) = 0 ∧
      (1 < N_sq → vnEntropyBits (basisState i₀) < Real.log N_sq / Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsumI : ∑ i : I, ρ_field.positive.1.eigenvalues i = 1 := sum_eigenvalues_eq_one ρ_field
  have hsumJ : ∑ j : J, ρ_nat.positive.1.eigenvalues j = 1 := sum_eigenvalues_eq_one ρ_nat
  have hev_bnd : ∀ i : I, 0 ≤ ρ_field.positive.1.eigenvalues i ∧
      ρ_field.positive.1.eigenvalues i ≤ N_sq⁻¹ := by
    intro i
    refine ⟨ρ_field.positive.eigenvalues_nonneg i, ?_⟩
    let Q : Matrix.unitaryGroup I ℂ := ρ_field.positive.1.eigenvectorUnitary
    let v : I → ℂ := fun k => Q.val k i
    have hv_norm : dotProduct (star v) v = 1 := by
      have h1 := congrFun (congrFun Q.property.1 i) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, v] using h1
    have hmul_v : ρ_field.matrix *ᵥ v = (ρ_field.positive.1.eigenvalues i : ℂ) • v := by
      have hspec : ρ_field.matrix =
          Q.val * Matrix.diagonal (fun k => (ρ_field.positive.1.eigenvalues k : ℂ)) * Q.valᴴ :=
        ρ_field.positive.1.spectral_theorem
      let e_i : I → ℂ := Pi.single i (1 : ℂ)
      have hcol : Q.valᴴ *ᵥ v = e_i := by
        ext j
        have h1 := congrFun (congrFun Q.property.1 j) i
        simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
          Matrix.one_apply, Pi.single_apply, v, e_i] using h1
      calc ρ_field.matrix *ᵥ v
          = (Q.val * Matrix.diagonal (fun k => (ρ_field.positive.1.eigenvalues k : ℂ))) *ᵥ
              (Q.valᴴ *ᵥ v) := by
                conv_lhs => rw [hspec]
                rw [← Matrix.mulVec_mulVec]
        _ = Q.val *ᵥ (Matrix.diagonal (fun k => (ρ_field.positive.1.eigenvalues k : ℂ)) *ᵥ
              e_i) := by rw [hcol, ← Matrix.mulVec_mulVec]
        _ = Q.val *ᵥ ((ρ_field.positive.1.eigenvalues i : ℂ) • e_i) := by
              congr 1; ext j
              by_cases hji : j = i
              · subst hji; simp [Matrix.mulVec_diagonal, e_i]
              · simp [Matrix.mulVec_diagonal, hji, e_i]
        _ = (ρ_field.positive.1.eigenvalues i : ℂ) • (Q.val *ᵥ e_i) := by
              rw [Matrix.mulVec_smul]
        _ = (ρ_field.positive.1.eigenvalues i : ℂ) • v := by
              congr 1; ext j
              simp [Matrix.mulVec, dotProduct, Pi.single_apply, v, e_i]
    have hquad : 0 ≤ (star v ⬝ᵥ ((((N_sq⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ) - ρ_field.matrix) *ᵥ v)).re := by
      have hnn := hop.dotProduct_mulVec_nonneg v
      exact (Complex.le_def.mp hnn).1
    have hval : (star v ⬝ᵥ ((((N_sq⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ) - ρ_field.matrix) *ᵥ v)) =
        ((N_sq⁻¹ - ρ_field.positive.1.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul_v,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, Complex.ofReal_sub]
    rw [hval, Complex.ofReal_re] at hquad
    linarith
  have hpurity_pos : 0 < purity ρ_field := by
    rw [purity_eq_sum_sq_eigenvalues]
    have hex : ∃ i : I, 0 < ρ_field.positive.1.eigenvalues i := by
      by_contra h
      push_neg at h
      have h0 : ∑ i : I, ρ_field.positive.1.eigenvalues i ≤ 0 :=
        Finset.sum_nonpos fun i _ => h i
      linarith
    obtain ⟨i0, hi0⟩ := hex
    have hle : (ρ_field.positive.1.eigenvalues i0) ^ 2 ≤
        ∑ i : I, (ρ_field.positive.1.eigenvalues i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ i0)
    have hsq_pos : 0 < (ρ_field.positive.1.eigenvalues i0) ^ 2 := sq_pos_of_pos hi0
    linarith
  have hpurity_le : purity ρ_field ≤ N_sq⁻¹ := by
    rw [purity_eq_sum_sq_eigenvalues]
    calc ∑ i : I, (ρ_field.positive.1.eigenvalues i) ^ 2
        ≤ ∑ i : I, N_sq⁻¹ * ρ_field.positive.1.eigenvalues i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hev_bnd i).2 (hev_bnd i).1
      _ = N_sq⁻¹ * ∑ i : I, ρ_field.positive.1.eigenvalues i := (Finset.mul_sum _ _ _).symm
      _ = N_sq⁻¹ := by rw [hsumI, mul_one]
  have hRenyi_ge : Real.log N_sq / Real.log 2 ≤ renyi2EntropyBits ρ_field := by
    unfold renyi2EntropyBits
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
    have hlog := Real.log_le_log hpurity_pos hpurity_le
    rw [Real.log_inv] at hlog
    linarith
  have hVN_ge_Renyi : renyi2EntropyBits ρ_field ≤ vnEntropyBits ρ_field := by
    unfold renyi2EntropyBits vnEntropyBits
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
    set P : ℝ := purity ρ_field
    have hP_eq : P = ∑ i : I, (ρ_field.positive.1.eigenvalues i) ^ 2 :=
      purity_eq_sum_sq_eigenvalues ρ_field
    have hterm : ∀ i : I,
        ρ_field.positive.1.eigenvalues i * Real.log (ρ_field.positive.1.eigenvalues i) -
          ρ_field.positive.1.eigenvalues i * Real.log P ≤
        (ρ_field.positive.1.eigenvalues i) ^ 2 / P - ρ_field.positive.1.eigenvalues i := by
      intro i
      set evi := ρ_field.positive.1.eigenvalues i
      by_cases h0 : evi = 0
      · simp [h0]
      · have hpos : 0 < evi := lt_of_le_of_ne (ρ_field.positive.eigenvalues_nonneg i) (Ne.symm h0)
        have hdiv_pos : 0 < evi / P := div_pos hpos hpurity_pos
        have hlog_le := Real.log_le_sub_one_of_pos hdiv_pos
        rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hpurity_pos)] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hpos)
        calc evi * Real.log evi - evi * Real.log P
            = evi * (Real.log evi - Real.log P) := by ring
          _ ≤ evi * (evi / P - 1) := hmul
          _ = evi ^ 2 / P - evi := by ring
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hsumI, one_mul, ← hP_eq, div_self (ne_of_gt hpurity_pos), sub_self] at hsum_le
    have hneg_sum : ∑ i : I, Real.negMulLog (ρ_field.positive.1.eigenvalues i) =
        -(∑ i : I, ρ_field.positive.1.eigenvalues i * Real.log (ρ_field.positive.1.eigenvalues i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Real.negMulLog; ring
    linarith
  have hNat_le : vnEntropyBits ρ_nat ≤ Real.log (Fintype.card J : ℝ) / Real.log 2 := by
    unfold vnEntropyBits
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
    set d : ℝ := (Fintype.card J : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hterm : ∀ j : J,
        Real.negMulLog (ρ_nat.positive.1.eigenvalues j) -
          ρ_nat.positive.1.eigenvalues j * Real.log d ≤
        d⁻¹ - ρ_nat.positive.1.eigenvalues j := by
      intro j
      set evj := ρ_nat.positive.1.eigenvalues j
      by_cases h0 : evj = 0
      · simp only [h0, Real.negMulLog_zero, zero_mul, sub_zero]
        exact inv_nonneg.mpr (le_of_lt hd_pos)
      · have hpos : 0 < evj := lt_of_le_of_ne (ρ_nat.positive.eigenvalues_nonneg j) (Ne.symm h0)
        have hprod_pos : 0 < d * evj := mul_pos hd_pos hpos
        have hlog_le := Real.log_le_sub_one_of_pos (inv_pos.mpr hprod_pos)
        rw [Real.log_inv, Real.log_mul (ne_of_gt hd_pos) (ne_of_gt hpos)] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hpos)
        calc Real.negMulLog evj - evj * Real.log d
            = evj * (-(Real.log d + Real.log evj)) := by unfold Real.negMulLog; ring
          _ ≤ evj * ((d * evj)⁻¹ - 1) := hmul
          _ = d⁻¹ - evj := by
                have : evj * (d * evj)⁻¹ = d⁻¹ := by
                  rw [mul_inv, mul_comm d⁻¹ evj⁻¹, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
                linarith [show evj * ((d * evj)⁻¹ - 1) = evj * (d * evj)⁻¹ - evj by ring]
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumJ, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    have hdd : d * d⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hd_pos)
    linarith
  have hSep : (Fintype.card J : ℝ) < N_sq →
      Real.log (Fintype.card J : ℝ) / Real.log 2 < Real.log N_sq / Real.log 2 ∧
      vnEntropyBits ρ_nat < vnEntropyBits ρ_field := by
    intro hlt
    have hd_pos : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hlog_lt : Real.log (Fintype.card J : ℝ) / Real.log 2 < Real.log N_sq / Real.log 2 :=
      div_lt_div_of_pos_right (Real.log_lt_log hd_pos hlt) hlog2_pos
    exact ⟨hlog_lt, by linarith⟩
  have hPure : ∀ (i₀ : I),
      purity (basisState i₀) = 1 ∧
      renyi2EntropyBits (basisState i₀) = 0 ∧
      vnEntropyBits (basisState i₀) = 0 ∧
      (1 < N_sq → vnEntropyBits (basisState i₀) < Real.log N_sq / Real.log 2) := by
    intro i₀
    have hM_eq : (basisState i₀).matrix = Matrix.single i₀ i₀ (1 : ℂ) := by
      ext i j
      simp only [basisState, Density.pure, Matrix.vecMulVec_apply, Matrix.single_apply,
        Pi.star_apply]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi; subst hj; simp
      · subst hi; rw [if_pos rfl, if_neg hj, if_neg (fun h => hj h.2.symm)]; simp
      · subst hj; rw [if_neg hi, if_pos rfl, if_neg (fun h => hi h.1.symm)]; simp
      · rw [if_neg hi, if_neg hj, if_neg (fun h => hi h.1.symm)]; simp
    have hp1 : purity (basisState i₀) = 1 := by
      unfold purity
      rw [hM_eq, Matrix.single_mul_single_same, one_mul, Matrix.trace_single_eq_same, Complex.one_re]
    have hr0 : renyi2EntropyBits (basisState i₀) = 0 := by
      unfold renyi2EntropyBits; rw [hp1, Real.log_one, neg_zero, zero_div]
    have hvn0 : vnEntropyBits (basisState i₀) = 0 := by
      -- Since ∑ λ_i = 1 and ∑ λ_i² = 1 with λ_i ≥ 0, ∑ λ_i(1 - λ_i) = 0 ⇒ every λ_i ∈ {0, 1}.
      have hs1 := sum_eigenvalues_eq_one (basisState i₀)
      have hs2 : ∑ i : I, ((basisState i₀).positive.1.eigenvalues i) ^ 2 = 1 := by
        rw [← purity_eq_sum_sq_eigenvalues, hp1]
      have hzero : ∀ i : I, (basisState i₀).positive.1.eigenvalues i = 0 ∨
          (basisState i₀).positive.1.eigenvalues i = 1 := by
        have hsum0 : ∑ i : I, (basisState i₀).positive.1.eigenvalues i *
            (1 - (basisState i₀).positive.1.eigenvalues i) = 0 := by
          have : (∑ i : I, (basisState i₀).positive.1.eigenvalues i *
              (1 - (basisState i₀).positive.1.eigenvalues i)) =
              (∑ i : I, (basisState i₀).positive.1.eigenvalues i) -
              (∑ i : I, ((basisState i₀).positive.1.eigenvalues i) ^ 2) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hs1, hs2, sub_self]
        have hterm_nn : ∀ i ∈ (Finset.univ : Finset I),
            0 ≤ (basisState i₀).positive.1.eigenvalues i *
              (1 - (basisState i₀).positive.1.eigenvalues i) := by
          intro i _
          have h0 := (basisState i₀).positive.eigenvalues_nonneg i
          have h1 : (basisState i₀).positive.1.eigenvalues i ≤ 1 := by
            rw [← hs1]
            exact Finset.single_le_sum (fun k _ => (basisState i₀).positive.eigenvalues_nonneg k)
              (Finset.mem_univ i)
          exact mul_nonneg h0 (by linarith)
        have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
        intro i
        have hmul0 := hall i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hmul0 with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      unfold vnEntropyBits
      have hsum_zero : ∑ i : I, Real.negMulLog ((basisState i₀).positive.1.eigenvalues i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases hzero i with h | h <;> simp [h]
      rw [hsum_zero, zero_div]
    refine ⟨hp1, hr0, hvn0, fun hN1 => ?_⟩
    rw [hvn0]
    exact div_pos (Real.log_pos hN1) hlog2_pos
  exact ⟨hev_bnd, ⟨hpurity_pos, hpurity_le⟩, hRenyi_ge, hVN_ge_Renyi, hNat_le, hSep, hPure⟩

/-! ### Master Return Theorem (`prop:normalflux` & `prop:normalflux-cont`, `K39`–`K41`) -/

/-- Theorem 9 (Master return for Propositions `prop:normalflux` and `prop:normalflux-cont` (i)–(iv)
and constants `K39`–`K41`, each continuation on its own domain):
Exports the selected headline returns across all 5 components directly (keeping the abstract Banach
wave map and finite-dimensional matrix unitary transport separate):
- **`prop:normalflux` (`K39`):** early Bell YES `> 7/10`, `p_yes ≤ bellOverlap` (given positive
  effect `0 ≤ E_yes ≤ bellDensity` and `hp_yes`), and normalized Page prefix purities `> 2/3 - 1/128`
  early and `< 61/128` late (with radial collar sign-change / Ward-Euler in
  `normalflux_foth_outer_sign_and_ward_euler`, single-qubit dual-rail scalar equality in
  `normalflux_colocated_rail_input_independence`, and trace-distance purity stability in
  `normalflux_k39_bell_and_page_prefix_return` also exported as standalone audited theorems);
- **`prop:normalflux-cont` (i):** uniform future relative-stress energy bound
  `E(U) ≤ e^W (E(u_0) + S)`, uniform finite-horizon outgoing null-flux bound, and global
  `IntegrableOn F_out (Set.Ici u_0) volume`;
- **`prop:normalflux-cont` (ii) (`K40`):** C*-algebraic commuting-decoder monogamy sum `≤ 3/2`,
  `63999/64000 ≤ held`, and `decoder ≤ 32001/64000`;
- **`prop:normalflux-cont` (iii) (`K41`):** two-space Banach closed-range + Cook dense-range ⇒
  bijective one-particle wave map (`W, W₀ : H₁ →L[ℝ] H₂`), and separate finite-dimensional unitary
  preservation of `charpoly`, trace powers, purity, and `vnEntropyBits` for ANY finite-dimensional
  `ρ_iii : Density K` independent of Part (iv)'s `ρ_field`;
- **`prop:normalflux-cont` (iv):** finite-dimensional field-OFF operator ceiling
  `ρ_field ≤ (1 / N_sq) • 1` ⇒ `S_vN(ρ_field) ≥ S_2(ρ_field) ≥ log_2 N_sq > log_2 d_out ≥ S_vN(ρ_nat)`
  for `N_sq > d_out`, plus the pure-state negative control (`S = 0 < log_2 N_sq` for `N_sq > 1`). -/
theorem normal_flux_programme_master_return
    -- `prop:normalflux` K39 inputs
    (ρ_AB : Density (Qubit × Qubit))
    (E_yes : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
    (hE_psd : E_yes.PosSemidef)
    (hE_le : ((Evaporation.bellDensity Qubit).matrix - E_yes).PosSemidef)
    (e_tot : ℝ) (he_tot : e_tot ≤ 4 / 250)
    (hp_yes : 1199 / 1620 - e_tot ≤ (E_yes * ρ_AB.matrix).trace.re)
    (ρ_bBlock : Density (Qubit × Qubit))
    (ρ_bData ρ_bFlag : Density Qubit)
    (ρ_late : Density ((Qubit × Qubit) × Qubit))
    (hB_dist : traceNorm (ρ_bBlock.matrix - bBlock.matrix) ≤ 33 / 250 + 1 / 128)
    (hData_dist : traceNorm (ρ_bData.matrix - bData.matrix) ≤ 33 / 250 + 1 / 128)
    (hFlag_dist : traceNorm (ρ_bFlag.matrix - bFlag.matrix) ≤ 33 / 250 + 1 / 128)
    (hLate_dist : traceNorm (ρ_late.matrix - lateB.matrix) ≤ 33 / 500 + 1 / 128)
    -- Part (i) inputs
    (u_cut u_0 W S : ℝ) (hgap : u_cut < u_0)
    (E E' F_out w s Λ S_int : ℝ → ℝ)
    (hE_nn : ∀ u ≥ u_0, 0 ≤ E u)
    (hF_nn : ∀ u ≥ u_0, 0 ≤ F_out u)
    (hs_nn : ∀ u ≥ u_0, 0 ≤ s u)
    (hE_deriv : ∀ u ≥ u_0, HasDerivAt E (E' u) u)
    (hΛ_0 : Λ u_0 = 0)
    (hΛ_deriv : ∀ u ≥ u_0, HasDerivAt Λ (w u) u)
    (hΛ_bounds : ∀ u ≥ u_0, 0 ≤ Λ u ∧ Λ u ≤ W)
    (hS_0 : S_int u_0 = 0)
    (hS_deriv : ∀ u ≥ u_0, HasDerivAt S_int (s u) u)
    (hS_bound : ∀ u ≥ u_0, S_int u ≤ S)
    (hE'_cont : ContinuousOn E' (Set.Ici u_0))
    (hF_cont : ContinuousOn F_out (Set.Ici u_0))
    (hw_cont : ContinuousOn w (Set.Ici u_0))
    (hs_cont : ContinuousOn s (Set.Ici u_0))
    (hineq : ∀ u ≥ u_0, E' u + F_out u ≤ w u * E u + s u)
    -- Part (ii) K40 inputs
    {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : 𝒜 →ₚ[ℂ] ℂ) (hω : ω 1 = 1)
    (ι_D ι_R : Matrix Qubit Qubit ℂ →⋆ₐ[ℂ] 𝒜)
    (hDR : ∀ X Y, Commute (ι_D X) (ι_R Y))
    (𝒟 : Matrix Qubit Qubit ℂ →ₗ[ℂ] 𝒜)
    (h𝒟1 : 𝒟 1 = 1)
    (h𝒟star : ∀ X, 𝒟 (star X) = star (𝒟 X))
    (h𝒟D : ∀ X Y, Commute (ι_D X) (𝒟 Y))
    (h𝒟R : ∀ X Y, Commute (ι_R X) (𝒟 Y))
    (h𝒟_cp4 : ∀ (Y : Matrix ((Qubit × Qubit) × Qubit) ((Qubit × Qubit) × Qubit) ℂ),
      Y.PosSemidef →
      ∀ (v : Qubit × Qubit → 𝒜),
        0 ≤ ∑ p : Qubit × Qubit, ∑ q : Qubit × Qubit,
          star (v p) * 𝒟 (Matrix.of fun a b => Y (p, a) (q, b)) * v q)
    (e_k40 : ℝ) (he_k40 : e_k40 ≤ 1 / 64000)
    (hHeld : 1 - e_k40 ≤ nfHeldMemoryBellOverlap ω ι_D ι_R)
    -- Part (iv) inputs
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ_field : Density I) (ρ_nat : Density J) (N_sq : ℝ) (hN_pos : 0 < N_sq)
    (hop : (((N_sq⁻¹ : ℝ) : ℂ) • (1 : Matrix I I ℂ) - ρ_field.matrix).PosSemidef)
    (hN_gt : (Fintype.card J : ℝ) < N_sq) :
    -- `prop:normalflux` K39 return
    ((7 : ℝ) / 10 < (E_yes * ρ_AB.matrix).trace.re ∧
      (E_yes * ρ_AB.matrix).trace.re ≤ bellOverlap ρ_AB ∧
      (7 : ℝ) / 10 < bellOverlap ρ_AB ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bBlock ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bData ∧
      (2 : ℝ) / 3 - 1 / 128 < purity ρ_bFlag ∧
      purity ρ_late < 61 / 128 ∧
      purity ρ_late < purity ρ_bBlock) ∧
    -- Part (i) return
    ((∀ U ≥ u_0, E U ≤ Real.exp W * (E u_0 + S)) ∧
      (∀ U ≥ u_0, ∫ u in u_0..U, F_out u ≤ Real.exp W * (E u_0 + S)) ∧
      MeasureTheory.IntegrableOn F_out (Set.Ici u_0) MeasureTheory.volume) ∧
    -- Part (ii) K40 return
    (nfHeldMemoryBellOverlap ω ι_D ι_R + nfDecoderBellOverlap ω ι_R 𝒟 ≤ 3 / 2 ∧
      63999 / 64000 ≤ nfHeldMemoryBellOverlap ω ι_D ι_R ∧
      nfDecoderBellOverlap ω ι_R 𝒟 ≤ 32001 / 64000) ∧
    -- Part (iii) K41 return (two-space bijectivity + independent finite-dim spectrum preservation)
    ((∀ {H₁ H₂ : Type} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
        [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
        (W_op W₀ : H₁ →L[ℝ] H₂) (δ_rel : ℝ),
        (∀ v : H₁, ‖W₀ v‖ = ‖v‖) →
        0 ≤ δ_rel → δ_rel * Real.exp δ_rel < 1 / 2 →
        (∀ v : H₁, ‖W_op v - W₀ v‖ ≤ (δ_rel * Real.exp δ_rel) * ‖v‖) →
        (∀ y : H₂, ∀ ε > 0, ∃ x : H₁, ‖W_op x - y‖ < ε) →
        Function.Bijective W_op) ∧
      (∀ {K : Type} [Fintype K] [DecidableEq K] (ρ_iii : Density K) (U : Matrix.unitaryGroup K ℂ),
        ∃ ρ' : Density K,
          ρ'.matrix = U.val * ρ_iii.matrix * U.valᴴ ∧
          (∀ k : ℕ, (ρ'.matrix ^ k).trace = (ρ_iii.matrix ^ k).trace) ∧
          purity ρ' = purity ρ_iii ∧
          ρ'.matrix.charpoly = ρ_iii.matrix.charpoly ∧
          vnEntropyBits ρ' = vnEntropyBits ρ_iii)) ∧
    -- Part (iv) return + pure-state negative control
    (vnEntropyBits ρ_nat ≤ Real.log (Fintype.card J : ℝ) / Real.log 2 ∧
      Real.log (Fintype.card J : ℝ) / Real.log 2 < Real.log N_sq / Real.log 2 ∧
      Real.log N_sq / Real.log 2 ≤ renyi2EntropyBits ρ_field ∧
      renyi2EntropyBits ρ_field ≤ vnEntropyBits ρ_field ∧
      vnEntropyBits ρ_nat < vnEntropyBits ρ_field ∧
      (∀ i₀ : I, vnEntropyBits (basisState i₀) = 0 ∧
        (1 < N_sq → vnEntropyBits (basisState i₀) < Real.log N_sq / Real.log 2))) := by
  have h3 := normalflux_k39_bell_and_page_prefix_return ρ_AB E_yes hE_psd hE_le e_tot he_tot hp_yes
    ρ_bBlock ρ_bData ρ_bFlag ρ_late hB_dist hData_dist hFlag_dist hLate_dist
  have h4 := normalflux_cont_i_future_weighted_energy_and_null_flux u_cut u_0 W S hgap
    E E' F_out w s Λ S_int hE_nn hF_nn hs_nn hE_deriv hΛ_0 hΛ_deriv hΛ_bounds
    hS_0 hS_deriv hS_bound hE'_cont hF_cont hw_cont hs_cont hineq
  have h5 := normalflux_cont_ii_held_memory_monogamy_k40 ω hω ι_D ι_R hDR 𝒟 h𝒟1 h𝒟star
    h𝒟D h𝒟R h𝒟_cp4 e_k40 he_k40 hHeld
  have h8 := normalflux_cont_iv_field_off_operator_bound_entropy_separation
    ρ_field ρ_nat N_sq hN_pos hop
  have h8sep := h8.2.2.2.2.2.1 hN_gt
  refine ⟨⟨h3.2.1.1, h3.2.1.2.1, h3.2.1.2.2, h3.2.2.1.1, h3.2.2.1.2.1, h3.2.2.1.2.2,
      h3.2.2.2.1, h3.2.2.2.2⟩,
    h4,
    ⟨h5.2.1, h5.2.2.1, h5.2.2.2.2⟩,
    ⟨fun W_op W₀ δ_rel hW0 hδ0 hδ hpert hdense =>
        (normalflux_cont_iii_cone_energy_and_bijective_wave_map.2 W_op W₀ δ_rel hW0 hδ0 hδ hpert).2.2.2.2 hdense,
      fun ρ_iii U => by
        obtain ⟨ρ', hmat, htr, hpur, _, hcp, hvn⟩ :=
          normalflux_cont_iii_weyl_isomorphism_and_spectrum_preservation.{0, 0, 0, 0}.2 ρ_iii U
        exact ⟨ρ', hmat, htr, hpur, hcp, hvn⟩⟩,
    ⟨h8.2.2.2.2.1, h8sep.1, h8.2.2.1, h8.2.2.2.1, h8sep.2,
      fun i₀ => ⟨(h8.2.2.2.2.2.2 i₀).2.2.1, (h8.2.2.2.2.2.2 i₀).2.2.2⟩⟩⟩

#print axioms normalflux_foth_outer_sign_and_ward_euler
#print axioms normalflux_colocated_rail_input_independence
#print axioms normalflux_k39_bell_and_page_prefix_return
#print axioms normalflux_cont_i_future_weighted_energy_and_null_flux
#print axioms normalflux_cont_ii_held_memory_monogamy_k40
#print axioms normalflux_cont_iii_cone_energy_and_bijective_wave_map
#print axioms normalflux_cont_iii_weyl_isomorphism_and_spectrum_preservation
#print axioms normalflux_cont_iv_field_off_operator_bound_entropy_separation
#print axioms normal_flux_programme_master_return

end SixBirdsBH.Closure.Smoothness.NormalFlux
