import SixBirdsBH.Replica.Scrambling.MatrixTraceNorm
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Retimed Regulated Construction (`prop:retimed`)

Public Lean mechanization of the asymptotic, chronological-CQ-word, multi-step inverse-replay,
unconditioned matched-profile stress, symplectic-dual energy, zero-added-error terminal CQ block
transport, and partial-vs-full-pulse spacelike Weyl response core of Proposition `prop:retimed`
(`paper/manuscript/appendices/app_o.tex:1247-1263`, `app_j.tex:122-149`).

## Scope & Honest Separation
This module proves unconditionally (on standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Late Bondi mass asymptotics, integrable positive outgoing loss, and positive-remnant
   negative control (`retimed_bondi_mass_zero_and_remnant_control`):**
   - For `u_0 > 0` and every `u ≥ u_0`, given `m(u, r) = M_B(u) - λ(u) * ∫_r^∞ p` with `p`
     integrable on `(r_sat, ∞)`, `m(u, r) → M_B(u)` as `r → +∞`;
   - Under `M_B'(u) = -L(u)` (`L > 0`) and `0 ≤ M_B(u) ≤ C * u^(-σ)` (`σ > 0`) on `[u_0, ∞)`:
     `M_B(u) → 0` as `u → +∞`, `L` is globally integrable on `Set.Ioi u_0`, and exact total
     radiated energy equals `∫ u in Set.Ioi u_0, L u = M_B u_0`;
   - **Explicit positive-remnant negative control (`app_j.tex:130-131`):** for EVERY `M_rem > 0`,
     the shifted Bondi mass `M_rem + M_B(u)` has the EXACT SAME positive globally integrable loss
     `L(u)` with `∫_{u_0}^∞ L = M_B(u_0)`, yet `M_rem + M_B(u) → M_rem > 0`.
2. **Formal multi-step adjoint replay, abstract chronological CQ (gate + measurement) fold, and
   conditional matched-slot scalar stress identity
   (`retimed_chronological_capture_inverse_replay_and_stress`):**
   - **Formal multi-step adjoint replay (`reverseReplay`):** for any list `w_u` of unitary
     factorized steps `I_Ref ⊗ (U_sys ⊗ U_comp)`, its reversed adjoint list `reverseReplay w_u`
     satisfies `foldFull (reverseReplay w_u) * foldFull w_u = 1` and exact round-trip restoration
     `W_rep * (W_cap * ρ * W_capᴴ) * W_repᴴ = ρ` for every joint matrix `ρ`. (Identifying `w_u`
     and `reverseReplay w_u` with the scheduled physical reverse switch and narrowed-mask capture
     remains an open public obligation.)
   - **Abstract chronological CQ fold (`applyCQWord`, left-to-right list order):** for any finite
     list `w_cq` of `FactorizedCQStep`s (`m = 1` unitary gates and `m ≥ 2` Kraus measurements on
     `Sys`, unitary evolution on `Comp`, and `I_Ref` on untouched references `Ref`), the output
     CQ block list `applyCQWord w_cq [ρ]` preserves total trace identically AND preserves the
     unconditioned expectation of EVERY untouched-reference observable `A_Ref ⊗ I_{Sys × Comp}`.
     (Encoding the original legal 6-wire catalogue words and actual cuts remains an open public
     obligation.)
   - **Conditional fixed-`N`-slot matched scalar stress identity (`app_j.tex:137-139`):** on a
     fixed `N`-slot schedule with arbitrary active/idle word mask `active : Fin N → Bool`, where
     by definition both the active CPTP Kraus branch and the idle branch evaluate the same scalar
     operator `c i • I_Sys`, trace preservation gives total unconditioned expectation
     `∑ i : Fin N, c i` on ANY normalized joint matrix `ρ` (`Tr ρ = 1`), independently of
     `active` — paired with a `2×2` diagonal unequal-expectation negative control (`c0 ≠ c1`).
     (Slotwise physical active/idle source matching remains an open public obligation.)
3. **Symplectic-dual operator norm transfer & zero-added-error isometric image transport of CQ
   blocks (`retimed_symplectic_energy_and_zero_error_terminal_transport`):**
   - Given a real normed space `E`, bilinear symplectic pairing `σ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` with
     boundedness `|σ u v| ≤ c_hi * ‖u‖ * ‖v‖` and coercivity `∀ v, ∃ u, ‖u‖ ≤ 1 ∧ c_lo * ‖v‖ ≤ |σ u v|`
     (`0 < c_lo`), and finite linear stages `(T_k, T_k^*, C_k)` obeying `σ (T_k u) v = σ u (T_k^* v)`
     and `‖T_k u‖ ≤ C_k ‖u‖` (`0 ≤ C_k`): proves forward bound `‖foldStageFwd stages v‖ ≤ (∏ C_k) ‖v‖`
     (note list-order convention: `foldStageFwd [T₁, T₂]` applies `T₂` first, opposite to
     `applyCQWord`'s left-to-right order, so any chronology adapter reverses the stage list),
     exact reversed-order symplectic adjoint identity `σ (foldStageFwd stages u) v = σ u (foldStageDual stages v)`,
     AND symplectic-dual norm transfer `‖foldStageDual stages v‖ ≤ (c_hi / c_lo) * (∏ C_k) * ‖v‖`;
   - For ANY finite CQ family of subnormalized output blocks `ρ_prep, ρ_ideal : C → Matrix (RC × In) (RC × In) ℂ`
     with common preparation half trace-distance error `(1/2) ∑_c ‖ρ_prep c - ρ_ideal c‖_1 ≤ ε_prep`,
     and ANY isometric map `V_out : Matrix Out In ℂ` (`V_outᴴ * V_out = 1`, which preserves blocks
     and distances on its image and admits non-surjective embeddings such as `x ↦ (x, 0)`) lifted
     as `W = I_RC ⊗ V_out`: proves exact subnormalized block trace preservation, exact untouched-`RC`
     marginal preservation, exact complementary correlation preservation on the image, and zero
     additional transport error `(1/2) ∑_c ‖W (ρ_prep c - ρ_ideal c) Wᴴ‖_1 = (1/2) ∑_c ‖ρ_prep c - ρ_ideal c‖_1 ≤ ε_prep`.
     (Constructing the complete normal onto map from the last free cut remains an open obligation.)
4. **Abstract Weyl CCR partial-vs-full-pulse response & finite `2×2` Pauli conjugation control
   (`retimed_partial_pulse_spacelike_weyl_response`):**
   - In ANY Weyl CCR algebra `(𝒜, W, σ)` (`σ` skew-symmetric with `σ f (-f) = 0`,
     `W f * W g = exp(-i σ(f,g)/2) • W (f + g)`, `W 0 = 1`), proves exact braiding, conjugation
     `W f * W g * W (-f) = exp(-i σ(f,g)) • W g`, exact commutator-phase modulus
     `‖exp(-i σ(f_part, g)) - 1‖ = 2 * |Real.sin (σ f_part g / 2)| > 0`, zero full-pulse response
     under supplied `σ (f_part + f_rest) g = 0`, and strictly nonzero partial-pulse response under
     supplied `∀ k : ℤ, σ f_part g ≠ 2π k` and `ω (W g) ≠ 0`;
   - Concrete `2×2` Pauli conjugation control (`pauliX2`, `pauliZ2`, `ket0Proj2`): proves explicit
     unitarity (`Xᴴ X = 1`, `Zᴴ Z = 1`), density validity (`ket0Proj2.PosSemidef ∧ Tr = 1`),
     `X * Z * X = -Z ≠ Z`, and `Tr(ket0Proj2 * (X * Z * X - Z)) = -2`.
5. **Coupled master return (`retimed_regulated_history_master_return`):** joins all four returns,
   feeding the abstract CQ output blocks `applyCQWord w_cq [ρ_init]` from Theorem 2 directly into
   Theorem 3's isometric image transport `I_{Ref × Sys} ⊗ V_out`.

**Remaining written-analysis inputs (external to this Lean module, matching `app_o.tex:1247-1263`,
`app_j.tex:122-149`):** constructing the wide cofinal 4D spacetime metric with radial shield,
regulated finite form factor, loaded Planck-scalar event, positive coframe weak-Euler match across
replay fronts, future causal geodesic completeness of the late sourced region, identifying the
scheduled physical reverse switch, narrowed-mask capture, original legal-word catalogue and actual
cuts, slotwise active/idle source matching, the complete normal onto outgoing map from the last
free cut, strong Weyl continuity through bounded dilations, physical spacelike support / pairing /
operator-law identification of the installed pulse, and the open time-resolved causal
implementation of the literal localized controller (`app_o.tex:1262-1263`) remain in the written
analysis.
-/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling

namespace SixBirdsBH.Closure.Smoothness.Retimed

attribute [local instance] Classical.propDecidable

/-! ### Local norm and Kronecker helpers -/

private theorem kron_conj {I J K L : Type*} (A : Matrix I J ℂ) (B : Matrix K L ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.conjTranspose_apply]

private theorem one_kron_conj {R A B : Type*} [DecidableEq R] (M : Matrix A B ℂ) :
    ((1 : Matrix R R ℂ) ⊗ₖ M)ᴴ = (1 : Matrix R R ℂ) ⊗ₖ Mᴴ := by
  ext ⟨r1, b⟩ ⟨r2, a⟩
  by_cases h : r1 = r2
  · subst h; simp [Matrix.conjTranspose_apply]
  · simp [h, Ne.symm h, Matrix.conjTranspose_apply]

private theorem euclid_sq_dot {A : Type*} [Fintype A] (u : A → ℂ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = (dotProduct (star u) u).re := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private theorem dotProduct_star_mulVec_left {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (u : J → ℂ) (w : I → ℂ) :
    dotProduct (star (M *ᵥ u)) w = dotProduct (star u) (Mᴴ *ᵥ w) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Isometric matrix conjugation preserves `traceNorm` exactly (`Wᴴ * W = 1`). -/
private theorem isometry_traceNorm_eq
    {In Out : Type*} [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (W : Matrix Out In ℂ) (hW : Wᴴ * W = 1) (X : Matrix In In ℂ) :
    traceNorm (W * X * Wᴴ) = traceNorm X := by
  have hW_norm : ‖W‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    change ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ≤ ‖v‖
    have hsq : ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      have hdot : dotProduct (star (W *ᵥ v.ofLp)) (W *ᵥ v.ofLp) =
          dotProduct (star v.ofLp) v.ofLp := by
        rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
      rw [euclid_sq_dot, hdot, ← euclid_sq_dot v.ofLp]
    nlinarith [norm_nonneg (WithLp.toLp 2 (W *ᵥ v.ofLp)), norm_nonneg v]
  have hWh_norm : ‖Wᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hW_norm
  apply le_antisymm
  · obtain ⟨T, hT, hT_att⟩ := traceNorm_attained (W * X * Wᴴ)
    have htr : Matrix.trace (T * (W * X * Wᴴ)) = Matrix.trace ((Wᴴ * T * W) * X) := by
      calc Matrix.trace (T * (W * X * Wᴴ))
          = Matrix.trace ((T * W * X) * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Wᴴ * (T * W * X)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Wᴴ * T * W) * X) := by simp only [Matrix.mul_assoc]
    have hS_norm : ‖Wᴴ * T * W‖ ≤ 1 := by
      calc ‖Wᴴ * T * W‖
          ≤ ‖Wᴴ * T‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Wᴴ‖ * ‖T‖) * ‖W‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
            have h1 := mul_le_mul hWh_norm hT (norm_nonneg T) zero_le_one
            exact mul_le_mul h1 hW_norm (norm_nonneg W) (by norm_num)
        _ = 1 := by ring
    calc traceNorm (W * X * Wᴴ)
        = (Matrix.trace (T * (W * X * Wᴴ))).re := hT_att.symm
      _ = (Matrix.trace ((Wᴴ * T * W) * X)).re := by rw [htr]
      _ ≤ ‖Wᴴ * T * W‖ * traceNorm X := trace_pair_le_traceNorm _ _
      _ ≤ 1 * traceNorm X := mul_le_mul_of_nonneg_right hS_norm (traceNorm_nonneg_all X)
      _ = traceNorm X := one_mul _
  · obtain ⟨T, hT, hT_att⟩ := traceNorm_attained X
    have htr : Matrix.trace ((W * T * Wᴴ) * (W * X * Wᴴ)) = Matrix.trace (T * X) := by
      calc Matrix.trace ((W * T * Wᴴ) * (W * X * Wᴴ))
          = Matrix.trace (W * T * (Wᴴ * W) * X * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (W * (T * X) * Wᴴ) := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Wᴴ * (W * (T * X))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Wᴴ * W) * (T * X)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (T * X) := by rw [hW, Matrix.one_mul]
    have hS_norm : ‖W * T * Wᴴ‖ ≤ 1 := by
      calc ‖W * T * Wᴴ‖
          ≤ ‖W * T‖ * ‖Wᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖W‖ * ‖T‖) * ‖Wᴴ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
            have h1 := mul_le_mul hW_norm hT (norm_nonneg T) zero_le_one
            exact mul_le_mul h1 hWh_norm (norm_nonneg Wᴴ) (by norm_num)
        _ = 1 := by ring
    calc traceNorm X
        = (Matrix.trace (T * X)).re := hT_att.symm
      _ = (Matrix.trace ((W * T * Wᴴ) * (W * X * Wᴴ))).re := by rw [htr]
      _ ≤ ‖W * T * Wᴴ‖ * traceNorm (W * X * Wᴴ) := trace_pair_le_traceNorm _ _
      _ ≤ 1 * traceNorm (W * X * Wᴴ) :=
          mul_le_mul_of_nonneg_right hS_norm (traceNorm_nonneg_all _)
      _ = traceNorm (W * X * Wᴴ) := one_mul _

/-! ### Section 1: Late Bondi Mass Asymptotics & Positive-Remnant Negative Control -/

/-- Theorem 1 (`prop:retimed`, `app_j.tex:127-131` — Far-radius Bondi limit, zero limiting Bondi
mass, exact Bondi balance, and positive-remnant negative control):
Let `u_0 > 0`, `σ > 0`, `C : ℝ`, `p : ℝ → ℝ` integrable on `Set.Ioi r_sat`, `lam : ℝ → ℝ`, and
`M_B, L : ℝ → ℝ` satisfying on `Set.Ici u_0`: `HasDerivAt M_B (-L u) u`, `0 < L u`, and
`0 ≤ M_B u ≤ C * u ^ (-σ)`. Then:
1. **Far-radius Bondi limit (`app_j.tex:128`):** for EVERY `u ∈ Set.Ici u_0`,
   `m(u, r) = M_B u - lam u * ∫ t in Set.Ioi r, p t` converges to `M_B u` as `r → +∞`;
2. **Zero limiting Bondi mass & exact Bondi balance:**
   `M_B u → 0` as `u → +∞`, `L` is globally integrable on `Set.Ioi u_0`, and
   `∫ u in Set.Ioi u_0, L u = M_B u_0`;
3. **Positive-remnant negative control (`app_j.tex:130-131`):** for EVERY `M_rem > 0`, the shifted
   mass `M_rem_fn u = M_rem + M_B u` has the EXACT SAME positive globally integrable loss `L`
   (`HasDerivAt M_rem_fn (-L u) u` with `∫ u in Set.Ioi u_0, L u = M_B u_0`), yet
   `M_rem_fn u → M_rem > 0` as `u → +∞`. -/
theorem retimed_bondi_mass_zero_and_remnant_control
    (r_sat : ℝ) (p : ℝ → ℝ)
    (hp_int : MeasureTheory.IntegrableOn p (Set.Ioi r_sat) MeasureTheory.volume)
    (u_0 σ C : ℝ) (hu_0 : 0 < u_0) (hσ : 0 < σ)
    (lam M_B L : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ici u_0, HasDerivAt M_B (-L u) u)
    (hL_pos : ∀ u ∈ Set.Ici u_0, 0 < L u)
    (hMB_nn : ∀ u ∈ Set.Ici u_0, 0 ≤ M_B u)
    (hMB_le : ∀ u ∈ Set.Ici u_0, M_B u ≤ C * u ^ (-σ)) :
    (∀ u ∈ Set.Ici u_0,
      Filter.Tendsto (fun r : ℝ => M_B u - lam u * ∫ t in Set.Ioi r, p t)
        Filter.atTop (nhds (M_B u))) ∧
    Filter.Tendsto M_B Filter.atTop (nhds 0) ∧
    MeasureTheory.IntegrableOn L (Set.Ioi u_0) MeasureTheory.volume ∧
    (∫ u in Set.Ioi u_0, L u) = M_B u_0 ∧
    (0 < u_0 ∧ ∀ M_rem : ℝ, 0 < M_rem →
      let M_rem_fn := fun u => M_rem + M_B u
      (∀ u ∈ Set.Ici u_0, HasDerivAt M_rem_fn (-L u) u) ∧
      Filter.Tendsto M_rem_fn Filter.atTop (nhds M_rem) ∧
      0 < M_rem) := by
  -- 1. Tail of integrable p tends to 0 as r → +∞
  have htail_p : Filter.Tendsto (fun r : ℝ => ∫ t in Set.Ioi r, p t) Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto
        (fun r : ℝ => ∫ t in Set.Ioi r_sat, Set.indicator (Set.Ioi r) p t)
        Filter.atTop (nhds (∫ t in Set.Ioi r_sat, (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t => ‖p t‖) ?_ ?_ hp_int.norm ?_
      · exact Filter.Eventually.of_forall fun r =>
          (hp_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      · exact Filter.Eventually.of_forall fun r =>
          Filter.Eventually.of_forall fun t => by
            by_cases ht : t ∈ Set.Ioi r
            · simp [Set.indicator_of_mem ht]
            · simp [Set.indicator_of_notMem ht]
      · refine Filter.Eventually.of_forall fun t => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop t] with r hr
        exact (Set.indicator_of_notMem (not_lt.mpr hr) p).symm
    rw [MeasureTheory.integral_zero] at hdom
    refine hdom.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r_sat] with r hr
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hr)]
  have hfar : ∀ u ∈ Set.Ici u_0,
      Filter.Tendsto (fun r : ℝ => M_B u - lam u * ∫ t in Set.Ioi r, p t)
        Filter.atTop (nhds (M_B u)) := fun u _ => by
    simpa [mul_zero, sub_zero] using (htail_p.const_mul (lam u)).const_sub (M_B u)
  -- 2. M_B(u) → 0 by squeeze against C * u^(-σ)
  have hpow0 : Filter.Tendsto (fun u : ℝ => C * u ^ (-σ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => u ^ (-σ)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hσ
    simpa [mul_zero] using h1.const_mul C
  have hMB0 : Filter.Tendsto M_B Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop u_0] with u hu using hMB_nn u hu
    · filter_upwards [Filter.eventually_ge_atTop u_0] with u hu using hMB_le u hu
  -- 3. Global integrability and improper integral of L = -M_B'
  have hderiv_neg : ∀ u ∈ Set.Ici u_0, HasDerivAt (fun x => -M_B x) (L u) u := fun u hu => by
    simpa [neg_neg] using (hderiv u hu).neg
  have hnegMB0 : Filter.Tendsto (fun x => -M_B x) Filter.atTop (nhds 0) := by
    simpa [neg_zero] using hMB0.neg
  have hL_int : MeasureTheory.IntegrableOn L (Set.Ioi u_0) MeasureTheory.volume := by
    refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (g := fun x => -M_B x) (g' := L) (a := u_0) (l := 0)
      (hderiv_neg u_0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx => hderiv_neg x (le_of_lt (Set.mem_Ioi.mp hx)))
      (fun x hx => le_of_lt (hL_pos x (le_of_lt (Set.mem_Ioi.mp hx))))
      hnegMB0
  have hL_eq : (∫ u in Set.Ioi u_0, L u) = M_B u_0 := by
    have hint2 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun x => -M_B x) (f' := L) (a := u_0) (m := 0)
      (hderiv_neg u_0 Set.self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx => hderiv_neg x (le_of_lt (Set.mem_Ioi.mp hx)))
      hL_int hnegMB0
    linarith [hint2]
  -- 4. Positive-remnant negative control
  have hRem : ∀ M_rem : ℝ, 0 < M_rem →
      let M_rem_fn := fun u => M_rem + M_B u
      (∀ u ∈ Set.Ici u_0, HasDerivAt M_rem_fn (-L u) u) ∧
      Filter.Tendsto M_rem_fn Filter.atTop (nhds M_rem) ∧
      0 < M_rem := by
    intro M_rem hMrem
    refine ⟨fun u hu => (hderiv u hu).const_add M_rem, ?_, hMrem⟩
    · simpa [add_zero] using hMB0.const_add M_rem
  exact ⟨hfar, hMB0, hL_int, hL_eq, ⟨hu_0, hRem⟩⟩

/-! ### Section 2: Chronological CQ Induction, Multi-Step Inverse Replay & Matched Stress -/

/-- A unitary factorized chronological step acting as identity on untouched references `Ref`
and separately as `uSys ⊗ uComp` on `(Sys × Comp)`. -/
structure FactorizedStep (Sys Comp : Type*) [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] where
  uSys : Matrix Sys Sys ℂ
  uComp : Matrix Comp Comp ℂ
  uSys_unitary : uSysᴴ * uSys = 1
  uSys_unitary_right : uSys * uSysᴴ = 1
  uComp_unitary : uCompᴴ * uComp = 1
  uComp_unitary_right : uComp * uCompᴴ = 1

/-- Scheduled inverse replay of a multi-step unitary capture word (reverse chronological order,
adjoint at each stage). -/
def reverseReplay {Sys Comp : Type*} [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] (w : List (FactorizedStep Sys Comp)) :
    List (FactorizedStep Sys Comp) :=
  (w.map fun s =>
    { uSys := s.uSysᴴ
      uComp := s.uCompᴴ
      uSys_unitary := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uSys_unitary_right
      uSys_unitary_right := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uSys_unitary
      uComp_unitary := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uComp_unitary_right
      uComp_unitary_right := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uComp_unitary }).reverse

/-- Compose a chronological list of unitary factorized steps on `Sys`, `Comp`, and `Ref × (Sys × Comp)`. -/
def foldSys {Sys Comp : Type*} [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] : List (FactorizedStep Sys Comp) → Matrix Sys Sys ℂ
  | [] => 1
  | s :: rest => foldSys rest * s.uSys

def foldComp {Sys Comp : Type*} [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] : List (FactorizedStep Sys Comp) → Matrix Comp Comp ℂ
  | [] => 1
  | s :: rest => foldComp rest * s.uComp

def foldFull {Ref Sys Comp : Type*} [Fintype Ref] [DecidableEq Ref]
    [Fintype Sys] [DecidableEq Sys] [Fintype Comp] [DecidableEq Comp] :
    List (FactorizedStep Sys Comp) → Matrix (Ref × (Sys × Comp)) (Ref × (Sys × Comp)) ℂ
  | [] => 1
  | s :: rest => foldFull rest * ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSys ⊗ₖ s.uComp))

/-- A general chronological CQ step covering BOTH unitary gates (`m = 1`) AND finite-outcome
Kraus measurements (`m ≥ 2`) on `Sys`, unitary evolution on `Comp`, and identity on untouched
references `Ref`. -/
structure FactorizedCQStep (Sys Comp : Type*) [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] where
  m : ℕ
  K : Fin m → Matrix Sys Sys ℂ
  hK : ∑ k : Fin m, (K k)ᴴ * K k = 1
  uComp : Matrix Comp Comp ℂ
  uComp_unitary : uCompᴴ * uComp = 1

/-- Apply one CQ step to a list of subnormalized outcome blocks on `((Ref × Sys) × Comp)`. -/
def applyCQStep {Ref Sys Comp : Type*} [Fintype Ref] [DecidableEq Ref]
    [Fintype Sys] [DecidableEq Sys] [Fintype Comp] [DecidableEq Comp]
    (s : FactorizedCQStep Sys Comp)
    (blocks : List (Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)) :
    List (Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ) :=
  blocks.flatMap fun ρ =>
    (List.finRange s.m).map fun k =>
      let op := ((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp
      op * ρ * opᴴ

/-- Chronological fold of a finite CQ word (gates and measurements) over subnormalized blocks. -/
def applyCQWord {Ref Sys Comp : Type*} [Fintype Ref] [DecidableEq Ref]
    [Fintype Sys] [DecidableEq Sys] [Fintype Comp] [DecidableEq Comp] :
    List (FactorizedCQStep Sys Comp) →
    List (Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ) →
    List (Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)
  | [], blocks => blocks
  | s :: rest, blocks => applyCQWord rest (applyCQStep s blocks)

/-- Matched active/idle stress slot on `Sys` (two-rail active CPTP channel with matched scalar
stress sum `c • I_Sys = O_idle`). -/
structure MatchedStressSlot (Sys : Type*) [Fintype Sys] [DecidableEq Sys] where
  m : ℕ
  K : Fin m → Matrix Sys Sys ℂ
  hK : ∑ k : Fin m, (K k)ᴴ * K k = 1
  stressVal : ℝ

/-- Unconditioned expectation of a slot's matched stress operator `stressVal • I` on a joint
`(Ref × Sys)` matrix `ρ`, whether the slot is active (propagated through the slot's CPTP
Kraus channel) or idle (evaluated directly on `ρ`). -/
def slotUnconditionedStress {Ref Sys : Type*} [Fintype Ref] [DecidableEq Ref]
    [Fintype Sys] [DecidableEq Sys]
    (slot : MatchedStressSlot Sys) (isActive : Bool) (ρ : Matrix (Ref × Sys) (Ref × Sys) ℂ) : ℂ :=
  let O_slot : Matrix (Ref × Sys) (Ref × Sys) ℂ :=
    (1 : Matrix Ref Ref ℂ) ⊗ₖ ((slot.stressVal : ℂ) • (1 : Matrix Sys Sys ℂ))
  if isActive then
    ∑ k : Fin slot.m,
      let Wk := (1 : Matrix Ref Ref ℂ) ⊗ₖ slot.K k
      Matrix.trace (O_slot * (Wk * ρ * Wkᴴ))
  else
    Matrix.trace (O_slot * ρ)

private theorem foldFull_append {Ref Sys Comp : Type*} [Fintype Ref] [DecidableEq Ref]
    [Fintype Sys] [DecidableEq Sys] [Fintype Comp] [DecidableEq Comp]
    (w1 w2 : List (FactorizedStep Sys Comp)) :
    foldFull (Ref := Ref) (w1 ++ w2) = foldFull (Ref := Ref) w2 * foldFull (Ref := Ref) w1 := by
  induction w1 with
  | nil => simp [foldFull]
  | cons s rest ih =>
    simp only [List.cons_append, foldFull, ih, Matrix.mul_assoc]

private theorem foldFull_reverseReplay_mul {Ref Sys Comp : Type*} [Fintype Ref] [DecidableEq Ref]
    [Fintype Sys] [DecidableEq Sys] [Fintype Comp] [DecidableEq Comp]
    (w : List (FactorizedStep Sys Comp)) :
    foldFull (Ref := Ref) (reverseReplay w) * foldFull (Ref := Ref) w = 1 := by
  induction w with
  | nil => simp [reverseReplay, foldFull]
  | cons s rest ih =>
    have hrev : reverseReplay (s :: rest) = reverseReplay rest ++
        [{ uSys := s.uSysᴴ
           uComp := s.uCompᴴ
           uSys_unitary := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uSys_unitary_right
           uSys_unitary_right := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uSys_unitary
           uComp_unitary := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uComp_unitary_right
           uComp_unitary_right := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uComp_unitary }] := by
      simp [reverseReplay]
    rw [hrev, foldFull_append]
    simp only [foldFull, Matrix.one_mul]
    have hstep :
        ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSysᴴ ⊗ₖ s.uCompᴴ)) *
          ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSys ⊗ₖ s.uComp)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
        s.uSys_unitary, s.uComp_unitary, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    calc ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSysᴴ ⊗ₖ s.uCompᴴ)) * foldFull (Ref := Ref) (reverseReplay rest) *
          (foldFull (Ref := Ref) rest * ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSys ⊗ₖ s.uComp)))
        = ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSysᴴ ⊗ₖ s.uCompᴴ)) *
            (foldFull (Ref := Ref) (reverseReplay rest) * foldFull (Ref := Ref) rest) *
            ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSys ⊗ₖ s.uComp)) := by simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSysᴴ ⊗ₖ s.uCompᴴ)) *
            ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.uSys ⊗ₖ s.uComp)) := by rw [ih, Matrix.mul_one]
      _ = 1 := hstep

private theorem foldFull_conjTranspose_eq_reverseReplay {Ref Sys Comp : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp]
    (w : List (FactorizedStep Sys Comp)) :
    (foldFull (Ref := Ref) w)ᴴ = foldFull (Ref := Ref) (reverseReplay w) := by
  induction w with
  | nil => simp [foldFull, reverseReplay]
  | cons s rest ih =>
    have hrev : reverseReplay (s :: rest) = reverseReplay rest ++
        [{ uSys := s.uSysᴴ
           uComp := s.uCompᴴ
           uSys_unitary := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uSys_unitary_right
           uSys_unitary_right := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uSys_unitary
           uComp_unitary := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uComp_unitary_right
           uComp_unitary_right := by rw [Matrix.conjTranspose_conjTranspose]; exact s.uComp_unitary }] := by
      simp [reverseReplay]
    rw [hrev, foldFull_append]
    simp only [foldFull, Matrix.one_mul, Matrix.conjTranspose_mul, ih]
    congr 1
    rw [one_kron_conj, kron_conj]

private theorem applyCQStep_ref_expectation {Ref Sys Comp : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp]
    (s : FactorizedCQStep Sys Comp)
    (A_Ref : Matrix Ref Ref ℂ)
    (blocks : List (Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)) :
    ((applyCQStep s blocks).map fun σ =>
        Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * σ)).sum =
      (blocks.map fun ρ =>
        Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * ρ)).sum := by
  let O_ref : Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ :=
    (A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)
  induction blocks with
  | nil => simp [applyCQStep]
  | cons ρ rest ih =>
    simp only [applyCQStep, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_map]
    have hhead :
        ((List.finRange s.m).map fun k =>
            Matrix.trace (O_ref * ((((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp) * ρ *
              (((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp)ᴴ))).sum =
          Matrix.trace (O_ref * ρ) := by
      rw [← Fin.sum_univ_def]
      have hterm : ∀ k : Fin s.m,
          Matrix.trace (O_ref * ((((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp) * ρ *
            (((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp)ᴴ)) =
          Matrix.trace (((A_Ref ⊗ₖ ((s.K k)ᴴ * s.K k)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * ρ) := by
        intro k
        let op := ((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp
        have hop_h : opᴴ = ((1 : Matrix Ref Ref ℂ) ⊗ₖ (s.K k)ᴴ) ⊗ₖ s.uCompᴴ := by
          dsimp [op]
          rw [kron_conj, one_kron_conj]
        have hcyc : Matrix.trace (O_ref * (op * ρ * opᴴ)) = Matrix.trace ((opᴴ * O_ref * op) * ρ) := by
          calc Matrix.trace (O_ref * (op * ρ * opᴴ))
              = Matrix.trace ((O_ref * op * ρ) * opᴴ) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (opᴴ * (O_ref * op * ρ)) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((opᴴ * O_ref * op) * ρ) := by simp only [Matrix.mul_assoc]
        rw [hcyc]
        have hconj : opᴴ * O_ref * op = (A_Ref ⊗ₖ ((s.K k)ᴴ * s.K k)) ⊗ₖ (1 : Matrix Comp Comp ℂ) := by
          dsimp [O_ref, op]
          rw [hop_h, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, s.uComp_unitary]
        rw [hconj]
      simp_rw [hterm]
      rw [← Matrix.trace_sum, ← Finset.sum_mul]
      have hsum_op : ∑ k : Fin s.m, (A_Ref ⊗ₖ ((s.K k)ᴴ * s.K k)) ⊗ₖ (1 : Matrix Comp Comp ℂ) =
          O_ref := by
        ext ⟨⟨r1, s1⟩, c1⟩ ⟨⟨r2, s2⟩, c2⟩
        simp only [O_ref, Matrix.sum_apply, Matrix.kroneckerMap_apply]
        have hsum_K : (∑ k : Fin s.m, ((s.K k)ᴴ * s.K k) s1 s2) =
            (1 : Matrix Sys Sys ℂ) s1 s2 := by
          have := congrFun (congrFun s.hK s1) s2
          simpa [Matrix.sum_apply] using this
        calc ∑ k : Fin s.m, A_Ref r1 r2 * ((s.K k)ᴴ * s.K k) s1 s2 * (1 : Matrix Comp Comp ℂ) c1 c2
            = A_Ref r1 r2 * (∑ k : Fin s.m, ((s.K k)ᴴ * s.K k) s1 s2) *
                (1 : Matrix Comp Comp ℂ) c1 c2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = A_Ref r1 r2 * (1 : Matrix Sys Sys ℂ) s1 s2 * (1 : Matrix Comp Comp ℂ) c1 c2 := by
              rw [hsum_K]
      rw [hsum_op]
    change ((List.finRange s.m).map fun k =>
        Matrix.trace (O_ref * ((((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp) * ρ *
          (((1 : Matrix Ref Ref ℂ) ⊗ₖ s.K k) ⊗ₖ s.uComp)ᴴ))).sum +
      ((applyCQStep s rest).map fun σ => Matrix.trace (O_ref * σ)).sum =
      Matrix.trace (O_ref * ρ) + (rest.map fun ρ' => Matrix.trace (O_ref * ρ')).sum
    rw [hhead]
    exact congrArg (Matrix.trace (O_ref * ρ) + ·) ih

private theorem applyCQWord_ref_expectation {Ref Sys Comp : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp]
    (w : List (FactorizedCQStep Sys Comp))
    (A_Ref : Matrix Ref Ref ℂ)
    (blocks : List (Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)) :
    ((applyCQWord w blocks).map fun σ =>
        Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * σ)).sum =
      (blocks.map fun ρ =>
        Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * ρ)).sum := by
  induction w generalizing blocks with
  | nil => rfl
  | cons s rest ih =>
    simp only [applyCQWord]
    rw [ih (applyCQStep s blocks), applyCQStep_ref_expectation]

/-- Theorem 2 (`prop:retimed`, `app_o.tex:1250-1254`, `app_j.tex:137-143`):
1. **Formal multi-step adjoint replay (`reverseReplay`):** For ANY list `w_u` of unitary
   factorized steps `I_Ref ⊗ (U_sys ⊗ U_comp)`:
   - `foldFull w_u = I_Ref ⊗ (foldSys w_u ⊗ foldComp w_u)` with unitary factors;
   - `foldFull (reverseReplay w_u) * foldFull w_u = 1` and exact round-trip state restoration
     `W_rep * (W_cap * ρ_u * W_capᴴ) * W_repᴴ = ρ_u` for EVERY joint matrix `ρ_u`.
   (Identifying `w_u` and `reverseReplay w_u` with the scheduled physical reverse switch and
   narrowed-mask capture is a separate open obligation.)
2. **Abstract chronological CQ fold (`applyCQWord`, left-to-right list order):** For ANY finite list
   `w_cq` of `FactorizedCQStep`s (`m = 1` unitary gates and `m ≥ 2` Kraus measurements) and ANY
   initial matrix `ρ_cq` on `((Ref × Sys) × Comp)`, the output CQ block list `applyCQWord w_cq [ρ_cq]`
   preserves total trace identically AND preserves the unconditioned expectation of EVERY
   untouched-reference observable `A_Ref ⊗ I_{Sys × Comp}`. (Encoding the original legal-word
   catalogue and actual cuts is a separate open obligation.)
3. **Conditional fixed-`N`-slot matched scalar stress identity + diagonal negative control:**
   On ANY fixed `N`-slot schedule `slots : Fin N → MatchedStressSlot Sys` (where active CPTP and
   idle branches share the same scalar operator `(slots i).stressVal • I_Sys` by definition), ANY
   normalized joint matrix `ρ_s` on `(Ref × Sys)` (`Matrix.trace ρ_s = 1`), and ANY two masks
   `active₁, active₂ : Fin N → Bool`, the summed unconditioned stress equals
   `∑ i : Fin N, (slots i).stressVal` identically (hence equal for `active₁` and `active₂`), paired
   with a `2×2` diagonal unequal-expectation negative control (`diag(c_0, c_1)` with `c_0 ≠ c_1`
   separates `|0⟩⟨0|` from `|1⟩⟨1|`). (Slotwise active/idle physical source matching is open.) -/
theorem retimed_chronological_capture_inverse_replay_and_stress
    {Ref Sys Comp : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp]
    (w_u : List (FactorizedStep Sys Comp))
    (ρ_u : Matrix (Ref × (Sys × Comp)) (Ref × (Sys × Comp)) ℂ)
    (w_cq : List (FactorizedCQStep Sys Comp))
    (ρ_cq : Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)
    {N : ℕ} (slots : Fin N → MatchedStressSlot Sys)
    (ρ_s : Matrix (Ref × Sys) (Ref × Sys) ℂ) (hρ_s_tr : Matrix.trace ρ_s = 1)
    (active₁ active₂ : Fin N → Bool) :
    -- 1. Multi-step chronological unitary factorization & scheduled inverse replay
    ((foldFull (Ref := Ref) w_u = (1 : Matrix Ref Ref ℂ) ⊗ₖ (foldSys w_u ⊗ₖ foldComp w_u) ∧
        (foldSys w_u)ᴴ * foldSys w_u = 1 ∧
        (foldComp w_u)ᴴ * foldComp w_u = 1) ∧
      (let W_cap := foldFull (Ref := Ref) w_u;
        let W_rep := foldFull (Ref := Ref) (reverseReplay w_u);
        W_rep * W_cap = 1 ∧
        W_rep * (W_cap * ρ_u * W_capᴴ) * W_repᴴ = ρ_u)) ∧
    -- 2. Chronological CQ induction (gates + measurements): total trace & untouched-Ref preservation
    (((applyCQWord w_cq [ρ_cq]).map Matrix.trace).sum = Matrix.trace ρ_cq ∧
      ∀ A_Ref : Matrix Ref Ref ℂ,
        ((applyCQWord w_cq [ρ_cq]).map fun σ =>
            Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * σ)).sum =
          Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * ρ_cq)) ∧
    -- 3. Unconditioned matched active/idle stress conservation across arbitrary words + control
    (((∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
        ∑ i : Fin N, ((slots i).stressVal : ℂ)) ∧
      ((∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
        ∑ i : Fin N, slotUnconditionedStress (slots i) (active₂ i) ρ_s) ∧
      (∀ c0 c1 : ℝ, c0 ≠ c1 →
        let O_unm : Matrix (Fin 2) (Fin 2) ℂ := !![(c0 : ℂ), 0; 0, (c1 : ℂ)];
        let ket0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0];
        let ket1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1];
        Matrix.trace (O_unm * ket0) ≠ Matrix.trace (O_unm * ket1))) := by
  have hInd : foldFull (Ref := Ref) w_u = (1 : Matrix Ref Ref ℂ) ⊗ₖ (foldSys w_u ⊗ₖ foldComp w_u) ∧
      (foldSys w_u)ᴴ * foldSys w_u = 1 ∧ (foldComp w_u)ᴴ * foldComp w_u = 1 := by
    induction w_u with
    | nil =>
      simp only [foldFull, foldSys, foldComp, Matrix.one_kronecker_one,
        Matrix.conjTranspose_one, Matrix.one_mul, and_self]
    | cons s rest ih =>
      rcases ih with ⟨hF, hS, hC⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [foldFull, foldSys, foldComp, hF]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul]
      · simp only [foldSys, Matrix.conjTranspose_mul]
        calc s.uSysᴴ * (foldSys rest)ᴴ * (foldSys rest * s.uSys)
            = s.uSysᴴ * ((foldSys rest)ᴴ * foldSys rest) * s.uSys := by simp only [Matrix.mul_assoc]
          _ = s.uSysᴴ * s.uSys := by rw [hS, Matrix.mul_one]
          _ = 1 := s.uSys_unitary
      · simp only [foldComp, Matrix.conjTranspose_mul]
        calc s.uCompᴴ * (foldComp rest)ᴴ * (foldComp rest * s.uComp)
            = s.uCompᴴ * ((foldComp rest)ᴴ * foldComp rest) * s.uComp := by simp only [Matrix.mul_assoc]
          _ = s.uCompᴴ * s.uComp := by rw [hC, Matrix.mul_one]
          _ = 1 := s.uComp_unitary
  have hRep :
      foldFull (Ref := Ref) (reverseReplay w_u) * foldFull (Ref := Ref) w_u = 1 ∧
      foldFull (Ref := Ref) (reverseReplay w_u) *
        (foldFull (Ref := Ref) w_u * ρ_u * (foldFull (Ref := Ref) w_u)ᴴ) *
        (foldFull (Ref := Ref) (reverseReplay w_u))ᴴ = ρ_u := by
    have hmul := foldFull_reverseReplay_mul (Ref := Ref) w_u
    have hmul_h : (foldFull (Ref := Ref) w_u)ᴴ * (foldFull (Ref := Ref) (reverseReplay w_u))ᴴ = 1 := by
      rw [foldFull_conjTranspose_eq_reverseReplay, ← foldFull_conjTranspose_eq_reverseReplay,
        Matrix.conjTranspose_conjTranspose, foldFull_conjTranspose_eq_reverseReplay]
      exact hmul
    refine ⟨hmul, ?_⟩
    calc foldFull (Ref := Ref) (reverseReplay w_u) *
          (foldFull (Ref := Ref) w_u * ρ_u * (foldFull (Ref := Ref) w_u)ᴴ) *
          (foldFull (Ref := Ref) (reverseReplay w_u))ᴴ
        = (foldFull (Ref := Ref) (reverseReplay w_u) * foldFull (Ref := Ref) w_u) * ρ_u *
          ((foldFull (Ref := Ref) w_u)ᴴ * (foldFull (Ref := Ref) (reverseReplay w_u))ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ρ_u := by rw [hmul, hmul_h, Matrix.one_mul, Matrix.mul_one]
  have hCQ_ref : ∀ A_Ref : Matrix Ref Ref ℂ,
      ((applyCQWord w_cq [ρ_cq]).map fun σ =>
          Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * σ)).sum =
        Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * ρ_cq) := by
    intro A_Ref
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
      applyCQWord_ref_expectation w_cq A_Ref [ρ_cq]
  have hCQ_tr : ((applyCQWord w_cq [ρ_cq]).map Matrix.trace).sum = Matrix.trace ρ_cq := by
    have h1 := hCQ_ref (1 : Matrix Ref Ref ℂ)
    simpa only [Matrix.one_kronecker_one, Matrix.one_mul] using h1
  have hSlot : ∀ (slot : MatchedStressSlot Sys) (b : Bool),
      slotUnconditionedStress slot b ρ_s = (slot.stressVal : ℂ) := by
    intro slot b
    have hO : (1 : Matrix Ref Ref ℂ) ⊗ₖ ((slot.stressVal : ℂ) • (1 : Matrix Sys Sys ℂ)) =
        (slot.stressVal : ℂ) • (1 : Matrix (Ref × Sys) (Ref × Sys) ℂ) := by
      ext ⟨r1, s1⟩ ⟨r2, s2⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply, Prod.mk.injEq]
      by_cases hr : r1 = r2 <;> by_cases hs : s1 = s2 <;> simp [hr, hs]
    unfold slotUnconditionedStress
    rw [hO]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul, hρ_s_tr, mul_one]
    | true =>
      simp only [↓reduceIte, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
      rw [← Finset.mul_sum]
      have hsum_tr : (∑ k : Fin slot.m,
          Matrix.trace (((1 : Matrix Ref Ref ℂ) ⊗ₖ slot.K k) * ρ_s *
            ((1 : Matrix Ref Ref ℂ) ⊗ₖ slot.K k)ᴴ)) = 1 := by
        have hstep : ∀ k : Fin slot.m,
            Matrix.trace (((1 : Matrix Ref Ref ℂ) ⊗ₖ slot.K k) * ρ_s *
              ((1 : Matrix Ref Ref ℂ) ⊗ₖ slot.K k)ᴴ) =
            Matrix.trace (((1 : Matrix Ref Ref ℂ) ⊗ₖ ((slot.K k)ᴴ * slot.K k)) * ρ_s) := fun k => by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, one_kron_conj,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul]
        simp_rw [hstep]
        rw [← Matrix.trace_sum, ← Finset.sum_mul]
        have hsumK : ∑ k : Fin slot.m, (1 : Matrix Ref Ref ℂ) ⊗ₖ ((slot.K k)ᴴ * slot.K k) = 1 := by
          ext ⟨r1, s1⟩ ⟨r2, s2⟩
          simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
          have hK_entry : ∑ k : Fin slot.m, ((slot.K k)ᴴ * slot.K k) s1 s2 =
              (1 : Matrix Sys Sys ℂ) s1 s2 := by
            have := congrFun (congrFun slot.hK s1) s2
            simpa [Matrix.sum_apply] using this
          rw [← Finset.mul_sum, hK_entry]
          by_cases hr : r1 = r2 <;> by_cases hs : s1 = s2 <;> simp [hr, hs, Matrix.one_apply]
        rw [hsumK, Matrix.one_mul, hρ_s_tr]
      rw [hsum_tr, mul_one]
  have hStress1 : (∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
      ∑ i : Fin N, ((slots i).stressVal : ℂ) :=
    Finset.sum_congr rfl fun i _ => hSlot (slots i) (active₁ i)
  have hStress2 : (∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
      ∑ i : Fin N, slotUnconditionedStress (slots i) (active₂ i) ρ_s := by
    rw [hStress1]
    exact (Finset.sum_congr rfl fun i _ => hSlot (slots i) (active₂ i)).symm
  have hCtrl : ∀ c0 c1 : ℝ, c0 ≠ c1 →
      let O_unm : Matrix (Fin 2) (Fin 2) ℂ := !![(c0 : ℂ), 0; 0, (c1 : ℂ)];
      let ket0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0];
      let ket1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1];
      Matrix.trace (O_unm * ket0) ≠ Matrix.trace (O_unm * ket1) := by
    intro c0 c1 hne
    dsimp only
    intro hEq
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] at hEq
    exact hne hEq
  exact ⟨⟨hInd, hRep⟩, ⟨hCQ_tr, hCQ_ref⟩, ⟨hStress1, hStress2, hCtrl⟩⟩

/-! ### Section 3: Symplectic-Dual Energy Transfer & Zero-Added-Error Terminal CQ Transport -/

/-- A bounded linear stage `T` together with its symplectic dual `T_dual` (`σ(T u, v) = σ(u, T_dual v)`)
and operator-norm constant `bound ≥ 0`. -/
structure SymplecticStage (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) where
  fwd : E →ₗ[ℝ] E
  dual : E →ₗ[ℝ] E
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  fwd_norm_le : ∀ u : E, ‖fwd u‖ ≤ bound * ‖u‖
  symp_adjoint : ∀ u v : E, σ (fwd u) v = σ u (dual v)

/-- Forward composition of symplectic stages (`T_1 ∘ ... ∘ T_n`, rightmost list element applied
first — opposite to `applyCQWord`'s left-to-right order, so any chronology adapter reverses the
stage list). -/
def foldStageFwd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} : List (SymplecticStage E σ) → E → E
  | [], u => u
  | s :: rest, u => s.fwd (foldStageFwd rest u)

/-- Reversed-order composition of symplectic dual stages (`T_n^* ∘ ... ∘ T_1^*`). -/
def foldStageDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} : List (SymplecticStage E σ) → E → E
  | [], v => v
  | s :: rest, v => foldStageDual rest (s.dual v)

/-- Theorem 3 (`prop:retimed`, `app_o.tex:1254-1256`, `app_j.tex:144-147`):
1. **Forward stage energy composition & symplectic-dual operator norm transfer:**
   Given a bilinear symplectic pairing `σ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` satisfying
   - boundedness `∀ u v, |σ u v| ≤ c_hi * ‖u‖ * ‖v‖` (`0 ≤ c_hi`), and
   - coercivity `∀ v, ∃ u, ‖u‖ ≤ 1 ∧ c_lo * ‖v‖ ≤ |σ u v|` (`0 < c_lo`),
   and any finite list `stages` of `SymplecticStage E σ`:
   - Forward energy bound: `‖foldStageFwd stages u‖ ≤ (stages.map SymplecticStage.bound).prod * ‖u‖`;
   - Exact reversed-order symplectic adjoint identity:
     `σ (foldStageFwd stages u) v = σ u (foldStageDual stages v)`;
   - **Symplectic-dual operator norm transfer:**
     `‖foldStageDual stages v‖ ≤ (c_hi / c_lo) * (stages.map SymplecticStage.bound).prod * ‖v‖`;
2. **Zero-added-error isometric image transport of CQ blocks:** Let `ρ_prep, ρ_ideal : C → Matrix (RC × In) (RC × In) ℂ`
   be subnormalized CQ output block families (with untouched references and complement `RC`) having
   common preparation half trace-distance error `(1/2) ∑_c ‖ρ_prep c - ρ_ideal c‖_1 ≤ ε_prep`, and
   let `V_out : Matrix Out In ℂ` (`V_outᴴ * V_out = 1`) be any isometric map (preserving blocks
   and distances on its image; note surjectivity / completeness onto the full outgoing algebra is a
   separate obligation), lifted as `W = I_RC ⊗ V_out`. Then:
   - Every subnormalized block trace is preserved identically: `Tr(W * ρ_prep c * Wᴴ) = Tr(ρ_prep c)`;
   - Every untouched-`RC` marginal observable `A_RC` is preserved identically:
     `Tr((A_RC ⊗ I_Out) * (W * ρ_prep c * Wᴴ)) = Tr((A_RC ⊗ I_In) * ρ_prep c)`;
   - Every transported complementary correlation observable `E_c` is preserved identically:
     `Tr((W * E_c * Wᴴ) * (W * ρ_prep c * Wᴴ)) = Tr(E_c * ρ_prep c)`;
   - **Zero added terminal transport error:**
     `(1/2) ∑_c traceNorm (W * ρ_prep c * Wᴴ - W * ρ_ideal c * Wᴴ) = (1/2) ∑_c traceNorm (ρ_prep c - ρ_ideal c) ≤ ε_prep`. -/
theorem retimed_symplectic_energy_and_zero_error_terminal_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi)
    (hσ_le : ∀ u v : E, |σ u v| ≤ c_hi * ‖u‖ * ‖v‖)
    (hσ_coerc : ∀ v : E, ∃ u : E, ‖u‖ ≤ 1 ∧ c_lo * ‖v‖ ≤ |σ u v|)
    (stages : List (SymplecticStage E σ))
    {C RC In Out : Type*} [Fintype C] [Fintype RC] [DecidableEq RC]
    [Fintype In] [DecidableEq In] [Fintype Out] [DecidableEq Out]
    (V_out : Matrix Out In ℂ) (hV_out : V_outᴴ * V_out = 1)
    (ρ_prep ρ_ideal E_obs : C → Matrix (RC × In) (RC × In) ℂ)
    (ε_prep : ℝ)
    (hprep : (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ_prep c - ρ_ideal c) ≤ ε_prep) :
    ((∀ u : E, ‖foldStageFwd stages u‖ ≤ (stages.map SymplecticStage.bound).prod * ‖u‖) ∧
      (∀ u v : E, σ (foldStageFwd stages u) v = σ u (foldStageDual stages v)) ∧
      (∀ v : E, ‖foldStageDual stages v‖ ≤
        (c_hi / c_lo) * (stages.map SymplecticStage.bound).prod * ‖v‖)) ∧
    (let W := (1 : Matrix RC RC ℂ) ⊗ₖ V_out;
      (∀ c : C, Matrix.trace (W * ρ_prep c * Wᴴ) = Matrix.trace (ρ_prep c)) ∧
      (∀ (c : C) (A_RC : Matrix RC RC ℂ),
        Matrix.trace ((A_RC ⊗ₖ (1 : Matrix Out Out ℂ)) * (W * ρ_prep c * Wᴴ)) =
          Matrix.trace ((A_RC ⊗ₖ (1 : Matrix In In ℂ)) * ρ_prep c)) ∧
      (∀ c : C, Matrix.trace ((W * E_obs c * Wᴴ) * (W * ρ_prep c * Wᴴ)) =
        Matrix.trace (E_obs c * ρ_prep c)) ∧
      ((1 / 2 : ℝ) * ∑ c : C, traceNorm (W * ρ_prep c * Wᴴ - W * ρ_ideal c * Wᴴ) =
        (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ_prep c - ρ_ideal c)) ∧
      ((1 / 2 : ℝ) * ∑ c : C, traceNorm (W * ρ_prep c * Wᴴ - W * ρ_ideal c * Wᴴ) ≤ ε_prep)) := by
  have hProd_nn : 0 ≤ (stages.map SymplecticStage.bound).prod := by
    induction stages with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg s.bound_nonneg ih
  have hAdj : ∀ u v : E, σ (foldStageFwd stages u) v = σ u (foldStageDual stages v) := by
    clear hProd_nn
    induction stages with
    | nil => intro u v; rfl
    | cons s rest ih =>
      intro u v
      simp only [foldStageFwd, foldStageDual]
      rw [s.symp_adjoint, ih u (s.dual v)]
  have hFwd : ∀ u : E, ‖foldStageFwd stages u‖ ≤ (stages.map SymplecticStage.bound).prod * ‖u‖ := by
    clear hProd_nn hAdj
    induction stages with
    | nil => intro u; simp [foldStageFwd]
    | cons s rest ih =>
      intro u
      simp only [foldStageFwd, List.map_cons, List.prod_cons]
      calc ‖s.fwd (foldStageFwd rest u)‖
          ≤ s.bound * ‖foldStageFwd rest u‖ := s.fwd_norm_le _
        _ ≤ s.bound * ((rest.map SymplecticStage.bound).prod * ‖u‖) :=
            mul_le_mul_of_nonneg_left (ih u) s.bound_nonneg
        _ = s.bound * (rest.map SymplecticStage.bound).prod * ‖u‖ := by ring
  have hDual : ∀ v : E, ‖foldStageDual stages v‖ ≤
      (c_hi / c_lo) * (stages.map SymplecticStage.bound).prod * ‖v‖ := by
    intro v
    obtain ⟨u, hu_norm, hu_coerc⟩ := hσ_coerc (foldStageDual stages v)
    have h1 : c_lo * ‖foldStageDual stages v‖ ≤
        c_hi * (stages.map SymplecticStage.bound).prod * ‖v‖ := by
      calc c_lo * ‖foldStageDual stages v‖
          ≤ |σ u (foldStageDual stages v)| := hu_coerc
        _ = |σ (foldStageFwd stages u) v| := by rw [← hAdj u v]
        _ ≤ c_hi * ‖foldStageFwd stages u‖ * ‖v‖ := hσ_le _ _
        _ ≤ c_hi * ((stages.map SymplecticStage.bound).prod * ‖u‖) * ‖v‖ := by
            have hstep := mul_le_mul_of_nonneg_left (hFwd u) hc_hi
            exact mul_le_mul_of_nonneg_right hstep (norm_nonneg v)
        _ ≤ c_hi * ((stages.map SymplecticStage.bound).prod * 1) * ‖v‖ := by
            have hstep1 := mul_le_mul_of_nonneg_left hu_norm hProd_nn
            have hstep2 := mul_le_mul_of_nonneg_left hstep1 hc_hi
            exact mul_le_mul_of_nonneg_right hstep2 (norm_nonneg v)
        _ = c_hi * (stages.map SymplecticStage.bound).prod * ‖v‖ := by ring
    have hdiv := (le_div_iff₀' hc_lo).mpr h1
    calc ‖foldStageDual stages v‖
        ≤ (c_hi * (stages.map SymplecticStage.bound).prod * ‖v‖) / c_lo := hdiv
      _ = (c_hi / c_lo) * (stages.map SymplecticStage.bound).prod * ‖v‖ := by ring
  let W : Matrix (RC × Out) (RC × In) ℂ := (1 : Matrix RC RC ℂ) ⊗ₖ V_out
  have hWhW : Wᴴ * W = 1 := by
    dsimp [W]
    rw [one_kron_conj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hV_out, Matrix.one_kronecker_one]
  have hTr : ∀ c : C, Matrix.trace (W * ρ_prep c * Wᴴ) = Matrix.trace (ρ_prep c) := fun c => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWhW, Matrix.one_mul]
  have hMarg : ∀ (c : C) (A_RC : Matrix RC RC ℂ),
      Matrix.trace ((A_RC ⊗ₖ (1 : Matrix Out Out ℂ)) * (W * ρ_prep c * Wᴴ)) =
        Matrix.trace ((A_RC ⊗ₖ (1 : Matrix In In ℂ)) * ρ_prep c) := fun c A_RC => by
    calc Matrix.trace ((A_RC ⊗ₖ (1 : Matrix Out Out ℂ)) * (W * ρ_prep c * Wᴴ))
        = Matrix.trace (((A_RC ⊗ₖ (1 : Matrix Out Out ℂ)) * W * ρ_prep c) * Wᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Wᴴ * ((A_RC ⊗ₖ (1 : Matrix Out Out ℂ)) * W * ρ_prep c)) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Wᴴ * (A_RC ⊗ₖ (1 : Matrix Out Out ℂ)) * W) * ρ_prep c) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((A_RC ⊗ₖ (1 : Matrix In In ℂ)) * ρ_prep c) := by
          dsimp [W]
          rw [one_kron_conj, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV_out]
  have hObs : ∀ c : C, Matrix.trace ((W * E_obs c * Wᴴ) * (W * ρ_prep c * Wᴴ)) =
      Matrix.trace (E_obs c * ρ_prep c) := fun c => by
    calc Matrix.trace ((W * E_obs c * Wᴴ) * (W * ρ_prep c * Wᴴ))
        = Matrix.trace (W * E_obs c * (Wᴴ * W) * ρ_prep c * Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (W * (E_obs c * ρ_prep c) * Wᴴ) := by
          rw [hWhW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Wᴴ * (W * (E_obs c * ρ_prep c))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Wᴴ * W) * (E_obs c * ρ_prep c)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (E_obs c * ρ_prep c) := by rw [hWhW, Matrix.one_mul]
  have hErrEq : (1 / 2 : ℝ) * ∑ c : C, traceNorm (W * ρ_prep c * Wᴴ - W * ρ_ideal c * Wᴴ) =
      (1 / 2 : ℝ) * ∑ c : C, traceNorm (ρ_prep c - ρ_ideal c) := by
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsub : W * ρ_prep c * Wᴴ - W * ρ_ideal c * Wᴴ = W * (ρ_prep c - ρ_ideal c) * Wᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact isometry_traceNorm_eq W hWhW (ρ_prep c - ρ_ideal c)
  exact ⟨⟨hFwd, hAdj, hDual⟩, ⟨hTr, hMarg, hObs, hErrEq, by linarith⟩⟩

/-! ### Section 4: Partial-vs-Full-Pulse Spacelike Weyl Response & Concrete Pauli Witness -/

/-- Concrete `2×2` Pauli `X` matrix. -/
def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Concrete `2×2` Pauli `Z` matrix. -/
def pauliZ2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Concrete `2×2` pure density matrix `|0⟩⟨0|`. -/
def ket0Proj2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Theorem 4 (`prop:retimed`, `app_o.tex:1256-1257`, `app_j.tex:148` — Abstract Weyl CCR
partial-vs-full-pulse response, commutator-phase modulus `2|sin(σ/2)|`, and `2×2` Pauli
conjugation control):
1. In ANY Weyl CCR algebra `(𝒜, W, σ)` (`σ` skew-symmetric with `∀ f, σ f (-f) = 0`,
   `W f * W g = exp(-i σ(f, g)/2) • W (f + g)`, `W 0 = 1`):
   - Exact braiding: `W f * W g = exp(-i σ(f, g)) • (W g * W f)`;
   - Exact conjugation response: `W f * W g * W (-f) = exp(-i σ(f, g)) • W g`;
   - Exact commutator-phase modulus: `‖exp(-i σ(f_part, g)) - 1‖ = 2 * |Real.sin (σ f_part g / 2)| > 0`;
   - **Full-pulse cancellation vs partial-pulse nonzero response:** for a full pulse
     `f_full = f_part + f_rest` obeying supplied `σ f_full g = 0`, while the partial pulse `f_part`
     obeys supplied `∀ k : ℤ, σ f_part g ≠ 2π k`, and any complex-linear state functional
     `ω : 𝒜 →ₗ[ℂ] ℂ` with supplied `ω (W g) ≠ 0`:
     - Full pulse produces ZERO response: `W f_full * W g * W (-f_full) = W g` and
       `ω (W f_full * W g * W (-f_full)) = ω (W g)`;
     - Partial pulse produces STRICTLY NONZERO response:
       `ω (W f_part * W g * W (-f_part)) ≠ ω (W g)`;
2. Finite `2×2` Pauli conjugation control (`pauliX2`, `pauliZ2`, `ket0Proj2`):
   - Explicit unitarity: `pauliX2ᴴ * pauliX2 = 1`, `pauliZ2ᴴ * pauliZ2 = 1`;
   - Explicit density-matrix validity: `ket0Proj2.PosSemidef ∧ Matrix.trace ket0Proj2 = 1`;
   - Nonzero conjugation response: `pauliX2 * pauliZ2 * pauliX2 = -pauliZ2`,
     `pauliX2 * pauliZ2 * pauliX2 ≠ pauliZ2`, and
     `Matrix.trace (ket0Proj2 * (pauliX2 * pauliZ2 * pauliX2 - pauliZ2)) = -2`.
   (Physical spacelike support separation, pairing computation, and operator-law identification on
   the installed pulse remain open outside this algebraic theorem.) -/
theorem retimed_partial_pulse_spacelike_weyl_response
    {H 𝒜 : Type*} [AddCommGroup H] [Ring 𝒜] [Algebra ℂ 𝒜]
    (σ : H → H → ℝ) (hσ_skew : ∀ f g, σ g f = -σ f g) (hσ_neg : ∀ f, σ f (-f) = 0)
    (W : H → 𝒜)
    (hCCR : ∀ f g, W f * W g = Complex.exp (-Complex.I * ((σ f g / 2 : ℝ) : ℂ)) • W (f + g))
    (h0 : W 0 = 1)
    (ω : 𝒜 →ₗ[ℂ] ℂ)
    (f_part f_rest g : H)
    (hfull_zero : σ (f_part + f_rest) g = 0)
    (hωg : ω (W g) ≠ 0) (hnonint : ∀ k : ℤ, σ f_part g ≠ 2 * Real.pi * k) :
    (∀ f : H, W f * W g = Complex.exp (-Complex.I * (σ f g : ℂ)) • (W g * W f)) ∧
    (∀ f : H, W f * W g * W (-f) = Complex.exp (-Complex.I * (σ f g : ℂ)) • W g) ∧
    (W (f_part + f_rest) * W g * W (-(f_part + f_rest)) = W g ∧
      ω (W (f_part + f_rest) * W g * W (-(f_part + f_rest))) = ω (W g)) ∧
    (ω (W f_part * W g * W (-f_part)) ≠ ω (W g) ∧
      ‖Complex.exp (-Complex.I * (σ f_part g : ℂ)) - 1‖ = 2 * |Real.sin (σ f_part g / 2)| ∧
      0 < 2 * |Real.sin (σ f_part g / 2)|) ∧
    (pauliX2ᴴ * pauliX2 = 1 ∧ pauliZ2ᴴ * pauliZ2 = 1 ∧
      ket0Proj2.PosSemidef ∧ Matrix.trace ket0Proj2 = 1 ∧
      pauliX2 * pauliZ2 * pauliX2 = -pauliZ2 ∧
      pauliX2 * pauliZ2 * pauliX2 ≠ pauliZ2 ∧
      Matrix.trace (ket0Proj2 * (pauliX2 * pauliZ2 * pauliX2 - pauliZ2)) = -2) := by
  have hBraid : ∀ f : H, W f * W g = Complex.exp (-Complex.I * (σ f g : ℂ)) • (W g * W f) := by
    intro f
    rw [hCCR f g, hCCR g f, add_comm g f, hσ_skew f g, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hff : ∀ f : H, W f * W (-f) = 1 := fun f => by
    rw [hCCR f (-f), hσ_neg f, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul, add_neg_cancel, h0]
  have hConj : ∀ f : H, W f * W g * W (-f) = Complex.exp (-Complex.I * (σ f g : ℂ)) • W g :=
    fun f => by rw [hBraid f, smul_mul_assoc, mul_assoc, hff f, mul_one]
  have hFull : W (f_part + f_rest) * W g * W (-(f_part + f_rest)) = W g ∧
      ω (W (f_part + f_rest) * W g * W (-(f_part + f_rest))) = ω (W g) := by
    have h1 : W (f_part + f_rest) * W g * W (-(f_part + f_rest)) = W g := by
      rw [hConj (f_part + f_rest), hfull_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        one_smul]
    exact ⟨h1, congrArg ω h1⟩
  have hexp_ne : Complex.exp (-Complex.I * (σ f_part g : ℂ)) ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, neg_zero, mul_zero,
      add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat] at him
    have hcontra : σ f_part g = 2 * Real.pi * ((-n : ℤ) : ℝ) := by
      push_cast; linarith
    exact hnonint (-n) hcontra
  have hResp : ω (W f_part * W g * W (-f_part)) ≠ ω (W g) := by
    rw [hConj f_part, map_smul, smul_eq_mul]
    intro heq
    have hsub : (Complex.exp (-Complex.I * (σ f_part g : ℂ)) - 1) * ω (W g) = 0 := by
      linear_combination heq
    rcases mul_eq_zero.mp hsub with hzero | hzero
    · exact hexp_ne (sub_eq_zero.mp hzero)
    · exact hωg hzero
  have hMod : ‖Complex.exp (-Complex.I * (σ f_part g : ℂ)) - 1‖ =
      2 * |Real.sin (σ f_part g / 2)| := by
    set θ : ℝ := σ f_part g
    have hexp_eq : Complex.exp (-Complex.I * (θ : ℂ)) =
        ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      have harg : -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hre : (Complex.exp (-Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
      rw [hexp_eq]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    have him : (Complex.exp (-Complex.I * (θ : ℂ)) - 1).im = -Real.sin θ := by
      rw [hexp_eq]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im]
      ring
    have hsq : ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, mul_pow, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h1 : θ = 2 * (θ / 2) := by ring
        conv_lhs => rw [h1, Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
      nlinarith
    have hnn1 : 0 ≤ ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
    nlinarith
  have hMod_pos : 0 < 2 * |Real.sin (σ f_part g / 2)| := by
    rw [← hMod]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hexp_ne)
  have hX_u : pauliX2ᴴ * pauliX2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hZ_u : pauliZ2ᴴ * pauliZ2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliZ2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hρ0_psd : ket0Proj2.PosSemidef := by
    have hsq : ket0Proj2ᴴ * ket0Proj2 = ket0Proj2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ket0Proj2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hρ0_tr : Matrix.trace ket0Proj2 = 1 := by
    simp [ket0Proj2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have h1 : pauliX2 * pauliZ2 * pauliX2 = -pauliZ2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, pauliZ2, Matrix.mul_apply]
  have h2 : pauliX2 * pauliZ2 * pauliX2 ≠ pauliZ2 := by
    rw [h1]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [pauliZ2] at h00
    norm_num at h00
  have h3 : Matrix.trace (ket0Proj2 * (pauliX2 * pauliZ2 * pauliX2 - pauliZ2)) = -2 := by
    rw [h1]
    simp [ket0Proj2, pauliZ2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hBraid, hConj, hFull, ⟨hResp, hMod, hMod_pos⟩, ⟨hX_u, hZ_u, hρ0_psd, hρ0_tr, h1, h2, h3⟩⟩

/-! ### Section 5: Coupled Master Return Theorem -/

/-- Theorem 5 (Coupled master return for `prop:retimed`, `app_o.tex:1247-1263`, `app_j.tex:122-149`):
Bundles all four returns on a coupled carrier where the abstract CQ output blocks
`outBlocks := applyCQWord w_cq [ρ_cq]` from Theorem 2 are fed DIRECTLY as the prepared CQ block
family (`c : Fin outBlocks.length ↦ outBlocks.get c`) into Theorem 3's isometric image transport
`W = I_{Ref × Sys} ⊗ V_out` (with `RC = Ref × Sys` and `In = Comp`):
1. Far-radius Bondi limit on `[u_0, ∞)` (`u_0 > 0`), zero limiting Bondi mass, global integrability
   & exact Bondi balance, and the positive-remnant negative control;
2. Formal adjoint multi-step replay (`reverseReplay`), abstract chronological CQ (gate +
   measurement) fold preserving total trace and untouched-`Ref` marginals, and conditional
   word-independent matched-slot scalar stress identity + diagonal unequal-expectation control;
3. Forward linear stage energy bound (`foldStageFwd`, rightmost-first convention), reversed-order
   symplectic adjoint identity, symplectic-dual operator norm transfer, AND zero-added-error
   isometric image transport applied directly to `outBlocks := applyCQWord w_cq [ρ_cq]` (preserving
   block traces, untouched-`(Ref × Sys)` marginals, complementary correlations on the image, and
   exact preparation half trace-distance `≤ ε_prep`; surjectivity onto the full outgoing algebra is
   a separate open obligation);
4. Exact Weyl CCR braiding/conjugation, commutator-phase modulus `2|sin(σ/2)| > 0`, full-pulse
   zero-response cancellation vs strictly nonzero partial-pulse response, and the finite `2×2`
   Pauli conjugation control. -/
theorem retimed_regulated_history_master_return
    (r_sat : ℝ) (p : ℝ → ℝ)
    (hp_int : MeasureTheory.IntegrableOn p (Set.Ioi r_sat) MeasureTheory.volume)
    (u_0 σ C : ℝ) (hu_0 : 0 < u_0) (hσ : 0 < σ)
    (lam M_B L : ℝ → ℝ)
    (hderiv : ∀ u ∈ Set.Ici u_0, HasDerivAt M_B (-L u) u)
    (hL_pos : ∀ u ∈ Set.Ici u_0, 0 < L u)
    (hMB_nn : ∀ u ∈ Set.Ici u_0, 0 ≤ M_B u)
    (hMB_le : ∀ u ∈ Set.Ici u_0, M_B u ≤ C * u ^ (-σ))
    {Ref Sys Comp Out : Type*}
    [Fintype Ref] [DecidableEq Ref] [Fintype Sys] [DecidableEq Sys]
    [Fintype Comp] [DecidableEq Comp] [Fintype Out] [DecidableEq Out]
    (w_u : List (FactorizedStep Sys Comp))
    (ρ_u : Matrix (Ref × (Sys × Comp)) (Ref × (Sys × Comp)) ℂ)
    (w_cq : List (FactorizedCQStep Sys Comp))
    (ρ_cq : Matrix ((Ref × Sys) × Comp) ((Ref × Sys) × Comp) ℂ)
    {N : ℕ} (slots : Fin N → MatchedStressSlot Sys)
    (ρ_s : Matrix (Ref × Sys) (Ref × Sys) ℂ) (hρ_s_tr : Matrix.trace ρ_s = 1)
    (active₁ active₂ : Fin N → Bool)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ_e : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi)
    (hσ_le : ∀ u v : E, |σ_e u v| ≤ c_hi * ‖u‖ * ‖v‖)
    (hσ_coerc : ∀ v : E, ∃ u : E, ‖u‖ ≤ 1 ∧ c_lo * ‖v‖ ≤ |σ_e u v|)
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
    -- 1. Far-radius Bondi limit, zero limiting Bondi mass, exact balance & remnant control
    ((∀ u ∈ Set.Ici u_0,
        Filter.Tendsto (fun r : ℝ => M_B u - lam u * ∫ t in Set.Ioi r, p t)
          Filter.atTop (nhds (M_B u))) ∧
      Filter.Tendsto M_B Filter.atTop (nhds 0) ∧
      MeasureTheory.IntegrableOn L (Set.Ioi u_0) MeasureTheory.volume ∧
      (∫ u in Set.Ioi u_0, L u) = M_B u_0 ∧
      (0 < u_0 ∧ ∀ M_rem : ℝ, 0 < M_rem →
        let M_rem_fn := fun u => M_rem + M_B u
        (∀ u ∈ Set.Ici u_0, HasDerivAt M_rem_fn (-L u) u) ∧
        Filter.Tendsto M_rem_fn Filter.atTop (nhds M_rem) ∧
        0 < M_rem)) ∧
    -- 2. Multi-step capture/inverse-replay, chronological CQ induction & matched stress
    (((foldFull (Ref := Ref) w_u = (1 : Matrix Ref Ref ℂ) ⊗ₖ (foldSys w_u ⊗ₖ foldComp w_u) ∧
          (foldSys w_u)ᴴ * foldSys w_u = 1 ∧
          (foldComp w_u)ᴴ * foldComp w_u = 1) ∧
        (let W_cap := foldFull (Ref := Ref) w_u;
          let W_rep := foldFull (Ref := Ref) (reverseReplay w_u);
          W_rep * W_cap = 1 ∧
          W_rep * (W_cap * ρ_u * W_capᴴ) * W_repᴴ = ρ_u)) ∧
      (((applyCQWord w_cq [ρ_cq]).map Matrix.trace).sum = Matrix.trace ρ_cq ∧
        ∀ A_Ref : Matrix Ref Ref ℂ,
          ((applyCQWord w_cq [ρ_cq]).map fun σ =>
              Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * σ)).sum =
            Matrix.trace (((A_Ref ⊗ₖ (1 : Matrix Sys Sys ℂ)) ⊗ₖ (1 : Matrix Comp Comp ℂ)) * ρ_cq)) ∧
      (((∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
          ∑ i : Fin N, ((slots i).stressVal : ℂ)) ∧
        ((∑ i : Fin N, slotUnconditionedStress (slots i) (active₁ i) ρ_s) =
          ∑ i : Fin N, slotUnconditionedStress (slots i) (active₂ i) ρ_s) ∧
        (∀ c0 c1 : ℝ, c0 ≠ c1 →
          let O_unm : Matrix (Fin 2) (Fin 2) ℂ := !![(c0 : ℂ), 0; 0, (c1 : ℂ)];
          let ket0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0];
          let ket1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1];
          Matrix.trace (O_unm * ket0) ≠ Matrix.trace (O_unm * ket1)))) ∧
    -- 3. Symplectic-dual energy transfer & zero-added-error terminal transport on `applyCQWord w_cq [ρ_cq]`
    (((∀ u : E, ‖foldStageFwd stages u‖ ≤ (stages.map SymplecticStage.bound).prod * ‖u‖) ∧
        (∀ u v : E, σ_e (foldStageFwd stages u) v = σ_e u (foldStageDual stages v)) ∧
        (∀ v : E, ‖foldStageDual stages v‖ ≤
          (c_hi / c_lo) * (stages.map SymplecticStage.bound).prod * ‖v‖)) ∧
      (let W := (1 : Matrix (Ref × Sys) (Ref × Sys) ℂ) ⊗ₖ V_out;
        let outBlocks := fun c : Fin (applyCQWord w_cq [ρ_cq]).length => (applyCQWord w_cq [ρ_cq]).get c;
        (∀ c, Matrix.trace (W * outBlocks c * Wᴴ) = Matrix.trace (outBlocks c)) ∧
        (∀ c (A_RS : Matrix (Ref × Sys) (Ref × Sys) ℂ),
          Matrix.trace ((A_RS ⊗ₖ (1 : Matrix Out Out ℂ)) * (W * outBlocks c * Wᴴ)) =
            Matrix.trace ((A_RS ⊗ₖ (1 : Matrix Comp Comp ℂ)) * outBlocks c)) ∧
        (∀ c, Matrix.trace ((W * E_obs c * Wᴴ) * (W * outBlocks c * Wᴴ)) =
          Matrix.trace (E_obs c * outBlocks c)) ∧
        ((1 / 2 : ℝ) * ∑ c, traceNorm (W * outBlocks c * Wᴴ - W * ρ_ideal c * Wᴴ) =
          (1 / 2 : ℝ) * ∑ c, traceNorm (outBlocks c - ρ_ideal c)) ∧
        ((1 / 2 : ℝ) * ∑ c, traceNorm (W * outBlocks c * Wᴴ - W * ρ_ideal c * Wᴴ) ≤ ε_prep))) ∧
    -- 4. Full-pulse cancellation vs nonzero partial-pulse response & finite Pauli conjugation control
    ((∀ f : H, W_weyl f * W_weyl g =
        Complex.exp (-Complex.I * (σ_w f g : ℂ)) • (W_weyl g * W_weyl f)) ∧
      (∀ f : H, W_weyl f * W_weyl g * W_weyl (-f) =
        Complex.exp (-Complex.I * (σ_w f g : ℂ)) • W_weyl g) ∧
      (W_weyl (f_part + f_rest) * W_weyl g * W_weyl (-(f_part + f_rest)) = W_weyl g ∧
        ω (W_weyl (f_part + f_rest) * W_weyl g * W_weyl (-(f_part + f_rest))) = ω (W_weyl g)) ∧
      (ω (W_weyl f_part * W_weyl g * W_weyl (-f_part)) ≠ ω (W_weyl g) ∧
        ‖Complex.exp (-Complex.I * (σ_w f_part g : ℂ)) - 1‖ = 2 * |Real.sin (σ_w f_part g / 2)| ∧
        0 < 2 * |Real.sin (σ_w f_part g / 2)|) ∧
      (pauliX2ᴴ * pauliX2 = 1 ∧ pauliZ2ᴴ * pauliZ2 = 1 ∧
        ket0Proj2.PosSemidef ∧ Matrix.trace ket0Proj2 = 1 ∧
        pauliX2 * pauliZ2 * pauliX2 = -pauliZ2 ∧
        pauliX2 * pauliZ2 * pauliX2 ≠ pauliZ2 ∧
        Matrix.trace (ket0Proj2 * (pauliX2 * pauliZ2 * pauliX2 - pauliZ2)) = -2)) := by
  exact ⟨retimed_bondi_mass_zero_and_remnant_control
      r_sat p hp_int u_0 σ C hu_0 hσ lam M_B L hderiv hL_pos hMB_nn hMB_le,
    retimed_chronological_capture_inverse_replay_and_stress
      w_u ρ_u w_cq ρ_cq slots ρ_s hρ_s_tr active₁ active₂,
    retimed_symplectic_energy_and_zero_error_terminal_transport
      σ_e c_lo c_hi hc_lo hc_hi hσ_le hσ_coerc stages V_out hV_out
      (fun c => (applyCQWord w_cq [ρ_cq]).get c) ρ_ideal E_obs ε_prep hprep,
    retimed_partial_pulse_spacelike_weyl_response
      σ_w hσ_skew hσ_neg W_weyl hCCR hW0 ω f_part f_rest g hfull_zero hωg hnonint⟩

#print axioms retimed_bondi_mass_zero_and_remnant_control
#print axioms retimed_chronological_capture_inverse_replay_and_stress
#print axioms retimed_symplectic_energy_and_zero_error_terminal_transport
#print axioms retimed_partial_pulse_spacelike_weyl_response
#print axioms retimed_regulated_history_master_return

end SixBirdsBH.Closure.Smoothness.Retimed
