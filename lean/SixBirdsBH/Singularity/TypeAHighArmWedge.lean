import SixBirdsBH.Singularity.TypeAEndpoint

/-!
# Type-A Anomaly Obstruction: High-Arm Cap & Entering-Wedge Return (`prop:typea`, `K53`)

This module extends `SixBirdsBH.Singularity.TypeAEndpoint` to mechanize the remaining analytic
return steps of `prop:typea` (`paper/manuscript/appendices/app_o.tex:1981-2009`,
`paper/manuscript/appendices/app_i.tex:177-251`) and constant `K53` (`app_k_table.tex:116`):

1. **Weighted variable-length past null-segment slope decay** (`typeA_weighted_null_segment_slope`):
   on any legal past null segment `[x - L_seg, x]` (`L_seg > 0`) with bounded mean `|f| ≤ B`,
   continuous positive antitone lapse `h`, and weighted second-derivative upper bound
   `h (v / h)' ≤ A`, proves:
   - exact lapse-weighted integral bound `v(x) ≤ 2 B h(x) / (∫_{x - L_seg}^x h) + A L_seg`;
   - uniform `1 / L_seg` corollary `v(x) ≤ 2 B / L_seg + A L_seg`;
   - exponential-lapse specialization (`h(t) = h_0 e^{-2(t - x_0)}`), yielding exponential decay
     `v(x) ≤ 4 B e^{-2 L_seg} / (1 - e^{-2 L_seg}) + A L_seg` toward the endpoint.
2. **Entering-wedge ODE integration with retained transverse drift `𝒟 = (ε_x - ε_y)/2` and
   inverse integrating factor `I_μ`** (`typeA_entering_wedge_drift_ode`):
   retaining the decaying transverse-drift contribution `D_inf * K_0 * e^{-γ t}` (`γ > a_1`)
   instead of dropping it, proves via the Lyapunov combination `μ(t) (H(t) + W(t))` that:
   - `I_μ = ∫_0^T μ(t)⁻¹ dt ≥ (e^{a_0 T} - 1) / a_0 > 0`;
   - `v(T) ≤ -c/(2 + a_1) + R/a_0 + (B + c/(2(2 + a_1)) + D_inf K_0 / (γ(γ - a_1))) / I_μ`,
     absorbing the transverse drift at order `‖𝒟‖_∞ / I_μ`.
3. **Weyl response subtraction, trace-switch uniform bounds, & coframe-to-ODE bridge**
   (`typeA_weyl_subtraction_and_trace_independence`):
   composes Weyl subtraction (`f̃ = F_tot - G`, `|f̃| ≤ B̃ := B_F + C_G L ℓ_A^{3/2}`), exponential-lapse
   past null-segment decay (`typeA_weighted_null_segment_slope` with `L_seg(t) ≥ L_0 + (γ/2) t`),
   and pointwise coframe positivity (`TypeAEndpoint.typeA_coframe_forcing`) to derive the exact
   entering-wedge ODE inequality with decaying transverse drift `D_inf K_0 e^{-γ t}` (`K_0 =
   4 B̃ e^{-2 L_0} / (1 - e^{-2 L_0})`) for the supplied `(v, dv)` pair (identified in the master
   with derivatives of `F_tot - G`), while separately establishing the uniform value and span bounds
   for any trace-switched `F_tot + Δχ` obeying `|F_tot + Δχ| ≤ B_F` (applying the ODE to a
   trace-switched solution requires its own derivative, coframe, and past-segment data).
4. **Entering-wedge forcing dominance (`hdomM` and `hdomI`) & general-`k_*` same-ray exponents
   `-11/2` and `-17/2` specializing to `-15/2` and `-21/2` at `k_* ≍ ℓ_A^{-1}`**
   (`typeA_entering_wedge_forcing_dominance`, `typeA_entering_wedge_same_ray_slope_and_current`,
   `typeA_high_arm_cap_specialization`):
   under both explicit dominance conditions (`hdomM` against the `M`-scale remainder and `hdomI`
   against the inverse-integrating-factor term `I_μ⁻¹`), proves the
   `-(1/3) c_1(e_*) (1 - O(δ_a)) + O(ℓ_A / √k_* + M ℓ_A)` bound (`app_i.tex:245`), derives
   `D_i F_tot ≤ -c k_*^2 ℓ_A^{-11/2}` and `r^{-4} D_i(r^2 F_tot) ≤ -c' k_*^2 ℓ_A^{-17/2}` on the
   same null ray with constants independent of `ℓ_A`, `k_*`, and `F_tot`, and specializes at
   `k_* = c_cap ℓ_A^{-1}` to the exact `K53` high-arm cap powers `ℓ_A^{-15/2}` and `ℓ_A^{-21/2}`.
5. **Sharp negative control (`app_i.tex:248`)** (`typeA_wedge_alone_no_sign_control`):
   proves on every `T > 0` under `c_1 + 2 c_0 ≤ Λ` (without a `k_* ≤ M` parameter comparison in the
   Lean theorem) that certification of the wedge ODE alone does NOT fix the sign of `f̃_τ(e_*)`,
   exhibiting an explicit smooth bounded solution with `g'(T) = c_0 > 0`.
6. **Master composed return** (`typeA_high_arm_and_wedge_master_return`).

Explicit scope boundary: constructing the specific 4D curved-spacetime PDE metric/coframe solution
`(h, r, k)` on the certified high-arm/entering-wedge geometric domain and verifying its geometric
applicability, pointwise PDE remainder bounds (`S_rem ≤ C M S`, `|G| ≤ C L ℓ_A^{3/2}`),
trace-switched derivative/segment hypotheses, and `hdomM`/`hdomI` dominance conditions remain
external written-analysis inputs (`app_i.tex:183-194, 231-236`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators

namespace SixBirdsBH.Singularity

/-! ### 1. Weighted Variable-Length Past Null-Segment Slope Decay -/

/-- Theorem 1 (`prop:typea`, weighted variable-length past null-segment slope bound):
on ANY legal past null segment `[x - L_seg, x]` (`0 < L_seg`), bounded mean `|f| ≤ B`,
continuous positive antitone lapse `h`, and weighted second-derivative upper bound
`h(t) * (v/h)'(t) ≤ A` (`0 ≤ A`) imply:
1. Exact lapse-weighted integral bound:
   `v x ≤ 2 * B * (h x / ∫ t in (x - L_seg)..x, h t) + A * L_seg`;
2. General antitone corollary: `v x ≤ 2 * B / L_seg + A * L_seg`;
3. Exponential-lapse decay specialization: if `h t = h_0 * exp(-2 * (t - x_0))` (`0 < h_0`),
   then `v x ≤ 4 * B * exp(-2 * L_seg) / (1 - exp(-2 * L_seg)) + A * L_seg`. -/
theorem typeA_weighted_null_segment_slope
    (f v h dv : ℝ → ℝ) (x L_seg B A : ℝ)
    (hL : 0 < L_seg) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hh_cont : ContinuousOn h (Icc (x - L_seg) x))
    (hv_cont : ContinuousOn v (Icc (x - L_seg) x))
    (hlapse : AntitoneOn h (Icc (x - L_seg) x))
    (hpos : ∀ t ∈ Icc (x - L_seg) x, 0 < h t)
    (hbounded : ∀ t ∈ Icc (x - L_seg) x, |f t| ≤ B)
    (hf : ∀ t ∈ Icc (x - L_seg) x, HasDerivAt f (v t) t)
    (hweighted : ∀ t ∈ Icc (x - L_seg) x, HasDerivAt (fun y => v y / h y) (dv t) t)
    (hupper : ∀ t ∈ Icc (x - L_seg) x, h t * dv t ≤ A) :
    let I_h := ∫ t in (x - L_seg)..x, h t
    0 < I_h ∧
    v x ≤ 2 * B * (h x / I_h) + A * L_seg ∧
    v x ≤ 2 * B / L_seg + A * L_seg ∧
    (∀ h0 x0 : ℝ, 0 < h0 → (∀ t ∈ Icc (x - L_seg) x, h t = h0 * Real.exp (-2 * (t - x0))) →
      v x ≤ 4 * B * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L_seg)) + A * L_seg) := by
  intro I_h
  have hle : x - L_seg ≤ x := by linarith
  have hx : x ∈ Icc (x - L_seg) x := ⟨hle, le_rfl⟩
  have hleft : x - L_seg ∈ Icc (x - L_seg) x := ⟨le_rfl, hle⟩
  have hh_int : IntervalIntegrable h volume (x - L_seg) x :=
    hh_cont.intervalIntegrable_of_Icc hle
  have hv_int : IntervalIntegrable v volume (x - L_seg) x :=
    hv_cont.intervalIntegrable_of_Icc hle
  -- Lower bound I_h ≥ h x * L_seg > 0 since h is antitone and positive
  have hIh_ge : h x * L_seg ≤ I_h := by
    have hconst : (∫ _ in (x - L_seg)..x, h x) = h x * L_seg := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _) hh_int
      fun t ht => hlapse ht hx ht.2
  have hIh_pos : 0 < I_h := lt_of_lt_of_le (mul_pos (hpos x hx) hL) hIh_ge
  -- u(t) = v(t)/h(t) - (A / h x) * t is antitone on [x - L_seg, x]
  let u (t : ℝ) := v t / h t - (A / h x) * t
  have hdu (t : ℝ) (ht : t ∈ Icc (x - L_seg) x) : HasDerivAt u (dv t - A / h x) t := by
    simpa [u] using (hweighted t ht).sub ((hasDerivAt_id t).const_mul (A / h x))
  have hu : AntitoneOn u (Icc (x - L_seg) x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hdu t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdu t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have hv' : dv t ≤ A / h t :=
      (le_div_iff₀ (hpos t ht')).mpr (by simpa [mul_comm] using hupper t ht')
    exact sub_nonpos.mpr (hv'.trans (div_le_div_of_nonneg_left hA (hpos x hx)
      (hlapse ht' hx ht'.2)))
  -- Pointwise: (v x / h x) * h t ≤ v t + (A * L_seg / h x) * h t
  have hpt : ∀ t ∈ Icc (x - L_seg) x,
      (v x / h x) * h t ≤ v t + (A * L_seg / h x) * h t := by
    intro t ht
    have hcmp := hu ht hx ht.2
    change v x / h x - (A / h x) * x ≤ v t / h t - (A / h x) * t at hcmp
    have hmul := mul_le_mul_of_nonneg_right hcmp (hpos t ht).le
    have hv_cancel : (v t / h t) * h t = v t := div_mul_cancel₀ _ (hpos t ht).ne'
    have hxt : x - t ≤ L_seg := by linarith [ht.1]
    have hAt : (A / h x) * (x - t) ≤ A * L_seg / h x := by
      have h1 : (A / h x) * (x - t) = A * (x - t) / h x := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxt hA) (hpos x hx).le
    have hAt_h := mul_le_mul_of_nonneg_right hAt (hpos t ht).le
    rw [sub_mul, sub_mul, hv_cancel] at hmul
    nlinarith [mul_sub (A / h x) x t, mul_assoc (A / h x) (x - t) (h t)]
  -- Integrate over [x - L_seg, x]
  have hint_lhs : IntervalIntegrable (fun t => (v x / h x) * h t) volume (x - L_seg) x :=
    hh_int.const_mul _
  have hint_rhs : IntervalIntegrable (fun t => v t + (A * L_seg / h x) * h t) volume (x - L_seg) x :=
    hv_int.add (hh_int.const_mul _)
  have hint_ineq := intervalIntegral.integral_mono_on hle hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hv_int (hh_int.const_mul _),
    intervalIntegral.integral_const_mul] at hint_ineq
  have hf_int : (∫ t in (x - L_seg)..x, v t) = f x - f (x - L_seg) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hle]) hv_int
  rw [hf_int] at hint_ineq
  have hf_span : f x - f (x - L_seg) ≤ 2 * B := by
    linarith [(abs_le.mp (hbounded x hx)).2, (abs_le.mp (hbounded (x - L_seg) hleft)).1]
  -- Multiply by h x / I_h > 0
  have hvx_weighted : v x ≤ 2 * B * (h x / I_h) + A * L_seg := by
    have hstep1 : (v x / h x) * I_h ≤ 2 * B + (A * L_seg / h x) * I_h := by
      dsimp [I_h]; linarith
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 (div_nonneg (hpos x hx).le hIh_pos.le)
    have hlhs_simp : (v x / h x) * I_h * (h x / I_h) = v x := by
      field_simp [(hpos x hx).ne', hIh_pos.ne']
    have hrhs_simp : (2 * B + (A * L_seg / h x) * I_h) * (h x / I_h) =
        2 * B * (h x / I_h) + A * L_seg := by
      field_simp [(hpos x hx).ne', hIh_pos.ne']
    linarith
  -- General antitone corollary: h x / I_h ≤ 1 / L_seg
  have hvx_gen : v x ≤ 2 * B / L_seg + A * L_seg := by
    have hratio : h x / I_h ≤ 1 / L_seg := by
      rw [div_le_div_iff₀ hIh_pos hL, one_mul]
      exact hIh_ge
    have hmul := mul_le_mul_of_nonneg_left hratio (by linarith : (0 : ℝ) ≤ 2 * B)
    linarith [show 2 * B * (1 / L_seg) = 2 * B / L_seg by ring]
  refine ⟨hIh_pos, hvx_weighted, hvx_gen, ?_⟩
  -- Exponential-lapse specialization
  intro h0 x0 hh0 hexp
  have hIh_exp : I_h = h0 * Real.exp (-2 * (x - x0)) * (Real.exp (2 * L_seg) - 1) / 2 := by
    have hcongr : I_h = ∫ t in (x - L_seg)..x, h0 * Real.exp (-2 * (t - x0)) := by
      dsimp [I_h]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      exact hexp t ht
    rw [hcongr]
    have hprim : ∀ t ∈ uIcc (x - L_seg) x,
        HasDerivAt (fun y => -(h0 / 2) * Real.exp (-2 * (y - x0)))
          (h0 * Real.exp (-2 * (t - x0))) t := by
      intro t _
      have hd1 := (((hasDerivAt_id t).sub_const x0).const_mul (-2 : ℝ)).exp
      convert hd1.const_mul (-(h0 / 2)) using 1
      dsimp only [id]; ring
    have hcont : Continuous (fun y => h0 * Real.exp (-2 * (y - x0))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable _ _)]
    have hexp_split : Real.exp (-2 * (x - L_seg - x0)) =
        Real.exp (-2 * (x - x0)) * Real.exp (2 * L_seg) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]; ring
  have hden_pos : 0 < 1 - Real.exp (-2 * L_seg) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden2_pos : 0 < Real.exp (2 * L_seg) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hratio_exp : h x / I_h = 2 * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L_seg)) := by
    rw [hexp x hx, hIh_exp]
    have hepos : 0 < Real.exp (-2 * (x - x0)) := Real.exp_pos _
    have hprod_exp : Real.exp (-2 * L_seg) * Real.exp (2 * L_seg) = 1 := by
      rw [← Real.exp_add]; simp
    have hstep : 1 - Real.exp (-2 * L_seg) = Real.exp (-2 * L_seg) * (Real.exp (2 * L_seg) - 1) := by
      rw [mul_sub, hprod_exp, mul_one]
    rw [hstep]
    have he2 : 0 < Real.exp (-2 * L_seg) := Real.exp_pos _
    field_simp [hh0.ne', hepos.ne', hden2_pos.ne', he2.ne']
  rw [hratio_exp] at hvx_weighted
  linarith [show 2 * B * (2 * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L_seg))) =
    4 * B * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L_seg)) by ring]

/-! ### 2. Entering-Wedge ODE Integration with Retained Transverse Drift `𝒟` and `I_μ` -/

/-- Theorem 2 (`prop:typea`, entering-wedge ODE integration retaining the transverse drift `𝒟`):
on `[0, T]` (`0 < T`), with continuous drift `a t ∈ [a_0, a_1]` (`0 < a_0 ≤ a_1 < γ`),
`g(T) - g(0) ≤ B`, and the entering-wedge forcing inequality with retained decaying transverse-drift
term `D_inf * K_0 * exp(-γ * t)`:
`dv t + a t * v t ≤ -c * exp(2 * (t - T)) + R + D_inf * K_0 * exp(-γ * t)`:
with integrating factor `μ t = exp(∫_0^t a - ∫_0^T a)` (`μ T = 1`) and inverse integrating factor
integral `I_μ = ∫_0^T (μ t)⁻¹ dt`, we have:
1. `(exp(a_0 * T) - 1) / a_0 ≤ I_μ` (and `0 < I_μ`);
2. `v T ≤ -c / (2 + a_1) + R / a_0 + (B + c / (2 * (2 + a_1)) + D_inf * K_0 / (γ * (γ - a_1))) / I_μ`,
showing explicitly how the transverse drift is absorbed at order `D_inf / I_μ`. -/
theorem typeA_entering_wedge_drift_ode
    (g v dv a : ℝ → ℝ) (T a₀ a₁ γ c R B D_inf K₀ : ℝ)
    (hT : 0 < T) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hγ : a₁ < γ)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D_inf) (hK₀ : 0 ≤ K₀)
    (ha : Continuous a) (hv : ContinuousOn v (Icc 0 T))
    (hdrift : ∀ t ∈ Icc 0 T, a₀ ≤ a t ∧ a t ≤ a₁)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (v t) t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    (hforcing : ∀ t ∈ Icc 0 T,
      dv t + a t * v t ≤ -c * Real.exp (2 * (t - T)) + R + D_inf * K₀ * Real.exp (-γ * t))
    (hspan : g T - g 0 ≤ B) :
    let F (t : ℝ) := ∫ x in (0 : ℝ)..t, a x
    let μ (t : ℝ) := Real.exp (F t - F T)
    let I_μ := ∫ t in (0 : ℝ)..T, (μ t)⁻¹
    let C := c / (2 + a₁)
    (Real.exp (a₀ * T) - 1) / a₀ ≤ I_μ ∧
    0 < I_μ ∧
    v T ≤ -C + R / a₀ + (B + C / 2 + D_inf * K₀ / (γ * (γ - a₁))) / I_μ := by
  intro F μ I_μ C
  let Q := R / a₀
  let J := (Real.exp (a₀ * T) - 1) / a₀
  have hγ_pos : 0 < γ := by linarith
  have hγa₁ : 0 < γ - a₁ := sub_pos.mpr hγ
  have hC : 0 ≤ C := div_nonneg hc (by linarith)
  have hQ : 0 ≤ Q := div_nonneg hR ha₀.le
  have hJ : 0 < J := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha₀ hT))) ha₀
  have hμ (t : ℝ) : HasDerivAt μ (μ t * a t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (a := 0)
      (ha.intervalIntegrable 0 t) ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
    exact (h.sub_const (F T)).exp
  have hμT : μ T = 1 := by simp [μ]
  have hμ_pos (t : ℝ) : 0 < μ t := Real.exp_pos _
  have hμ_cont : Continuous μ :=
    continuous_iff_continuousAt.mpr fun t => (hμ t).continuousAt
  have hμ_inv_cont : Continuous (fun t => (μ t)⁻¹) := hμ_cont.inv₀ fun t => (hμ_pos t).ne'
  -- Lower bound (μ t)⁻¹ ≥ exp(a₀ * (T - t)) on [0, T], hence J ≤ I_μ
  have hweight : ∀ t ∈ Icc 0 T, Real.exp (a₀ * (T - t)) ≤ (μ t)⁻¹ := by
    intro t ht
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht.2
      (continuous_const.intervalIntegrable t T) (ha.intervalIntegrable t T)
      fun x hx => (hdrift x ⟨ht.1.trans hx.1, hx.2⟩).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    have hF_diff : F T - F t = ∫ x in t..T, a x := by
      have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (ha.intervalIntegrable 0 t) (ha.intervalIntegrable t T)
      dsimp only [F]; linarith
    change _ ≤ (Real.exp (F t - F T))⁻¹
    rw [← Real.exp_neg, neg_sub]
    exact Real.exp_le_exp.mpr (by rw [hF_diff]; linarith)
  have hJ_le_Iμ : J ≤ I_μ := by
    have hJ_int : (∫ t in (0 : ℝ)..T, Real.exp (a₀ * (T - t))) = J := by
      have hprim (t : ℝ) : HasDerivAt (fun x => -Real.exp (a₀ * (T - x)) / a₀)
          (Real.exp (a₀ * (T - t))) t := by
        have he := (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul a₀).exp
        convert (he.neg).div_const a₀ using 1
        simp only [Pi.sub_apply, id_eq]; field_simp [ha₀.ne']; ring
      have hc_e : Continuous (fun x => Real.exp (a₀ * (T - x))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t)
        (hc_e.intervalIntegrable 0 T)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, J]; ring
    rw [← hJ_int]
    exact intervalIntegral.integral_mono_on hT.le
      ((by fun_prop : Continuous fun x => Real.exp (a₀ * (T - x))).intervalIntegrable 0 T)
      (hμ_inv_cont.intervalIntegrable 0 T) hweight
  have hIμ_pos : 0 < I_μ := lt_of_lt_of_le hJ hJ_le_Iμ
  refine ⟨hJ_le_Iμ, hIμ_pos, ?_⟩
  -- Lyapunov helper: H(t) = v t + C exp(2(t-T)) - Q, W(t) = (D_inf K₀ / (γ - a₁)) exp(-γ t)
  let H (t : ℝ) := v t + C * Real.exp (2 * (t - T)) - Q
  let W (t : ℝ) := (D_inf * K₀ / (γ - a₁)) * Real.exp (-γ * t)
  have hW_nn (t : ℝ) : 0 ≤ W t := mul_nonneg (div_nonneg (mul_nonneg hD hK₀) hγa₁.le) (Real.exp_pos _).le
  have hE2 (t : ℝ) : HasDerivAt (fun x => Real.exp (2 * (x - T))) (Real.exp (2 * (t - T)) * 2) t := by
    simpa using (((hasDerivAt_id t).sub_const T).const_mul (2 : ℝ)).exp
  have hEγ (t : ℝ) : HasDerivAt (fun x => Real.exp (-γ * x)) (Real.exp (-γ * t) * (-γ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-γ)).exp
  have hHW (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun x => H x + W x)
        (dv t + C * (Real.exp (2 * (t - T)) * 2) + (D_inf * K₀ / (γ - a₁)) * (Real.exp (-γ * t) * (-γ))) t :=
    (((hderiv t ht).add ((hE2 t).const_mul C)).sub_const Q).add ((hEγ t).const_mul _)
  have hdecrease : AntitoneOn (fun t => μ t * (H t + W t)) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (ContinuousOn.mul (fun t _ => (hμ t).continuousAt.continuousWithinAt)
        (fun t ht => (hHW t ht).continuousAt.continuousWithinAt))
      (fun t ht => ((hμ t).mul (hHW t (interior_subset ht))).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    have ha_bd := hdrift t ht'
    have hCeq : C * (2 + a₁) = c := div_mul_cancel₀ _ (by linarith)
    have hQeq : Q * a₀ = R := div_mul_cancel₀ _ ha₀.ne'
    have hWeq : (D_inf * K₀ / (γ - a₁)) * (γ - a₁) = D_inf * K₀ := div_mul_cancel₀ _ hγa₁.ne'
    have h1 : 0 ≤ C * (a₁ - a t) * Real.exp (2 * (t - T)) :=
      mul_nonneg (mul_nonneg hC (sub_nonneg.mpr ha_bd.2)) (Real.exp_pos _).le
    have h2 : 0 ≤ Q * (a t - a₀) := mul_nonneg hQ (sub_nonneg.mpr ha_bd.1)
    have h3 : 0 ≤ (D_inf * K₀ / (γ - a₁)) * (a₁ - a t) * Real.exp (-γ * t) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hD hK₀) hγa₁.le) (sub_nonneg.mpr ha_bd.2))
        (Real.exp_pos _).le
    have h4 := hforcing t ht'
    have hrew : μ t * a t * (H t + W t) +
        μ t * (dv t + C * (Real.exp (2 * (t - T)) * 2) +
          (D_inf * K₀ / (γ - a₁)) * (Real.exp (-γ * t) * (-γ))) =
        μ t * (dv t + a t * v t + C * (2 + a t) * Real.exp (2 * (t - T)) - Q * a t -
          (D_inf * K₀ / (γ - a₁)) * (γ - a t) * Real.exp (-γ * t)) := by
      dsimp only [H, W]; ring
    rw [hrew]
    apply mul_nonpos_of_nonneg_of_nonpos (hμ_pos t).le
    have hCexp : C * (2 + a₁) * Real.exp (2 * (t - T)) = c * Real.exp (2 * (t - T)) := by
      rw [hCeq]
    have hWexp : (D_inf * K₀ / (γ - a₁)) * (γ - a₁) * Real.exp (-γ * t) =
        D_inf * K₀ * Real.exp (-γ * t) := by
      rw [hWeq]
    nlinarith only [h1, h2, h3, h4, hCexp, hQeq, hWexp]
  by_cases hHT : H T ≤ 0
  · have hpos_rhs : 0 ≤ (B + C / 2 + D_inf * K₀ / (γ * (γ - a₁))) / I_μ :=
      div_nonneg (by positivity) hIμ_pos.le
    simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one] at hHT
    linarith
  · have hHT_pos : 0 < H T := lt_of_not_ge hHT
    have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) :
        H T * (μ t)⁻¹ - C * Real.exp (2 * (t - T)) - W t ≤ v t := by
      have hmono := hdecrease ht ⟨hT.le, le_rfl⟩ ht.2
      change μ T * (H T + W T) ≤ μ t * (H t + W t) at hmono
      rw [hμT, one_mul] at hmono
      have h1 : H T ≤ μ t * (H t + W t) := by linarith [hW_nn T]
      have h2 : H T * (μ t)⁻¹ ≤ H t + W t := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ (hμ_pos t)).mpr (by linarith)
      dsimp only [H] at h2
      linarith
    have hc1 : Continuous (fun t => H T * (μ t)⁻¹) := continuous_const.mul hμ_inv_cont
    have hc2 : Continuous (fun t => C * Real.exp (2 * (t - T))) := by fun_prop
    have hc3 : Continuous W := by fun_prop
    have hint_mid := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (((hc1.sub hc2).sub hc3).intervalIntegrable 0 T) (hv.intervalIntegrable_of_Icc hT.le) hpoint
    rw [intervalIntegral.integral_sub ((hc1.sub hc2).intervalIntegrable 0 T) (hc3.intervalIntegrable 0 T),
      intervalIntegral.integral_sub (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul] at hint_mid
    have hg_int : (∫ t in (0 : ℝ)..T, v t) = g T - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hT.le])
        (hv.intervalIntegrable_of_Icc hT.le)
    rw [hg_int] at hint_mid
    have hint_C : (∫ t in (0 : ℝ)..T, C * Real.exp (2 * (t - T))) ≤ C / 2 := by
      have hprim (t : ℝ) : HasDerivAt (fun x => C * Real.exp (2 * (x - T)) / 2)
          (C * Real.exp (2 * (t - T))) t := by
        convert ((hE2 t).const_mul C).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t) (hc2.intervalIntegrable 0 T)]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      exact sub_le_self _ (by positivity)
    have hint_W : (∫ t in (0 : ℝ)..T, W t) ≤ D_inf * K₀ / (γ * (γ - a₁)) := by
      have hprim (t : ℝ) : HasDerivAt (fun x => -(D_inf * K₀ / (γ * (γ - a₁))) * Real.exp (-γ * x))
          (W t) t := by
        convert (hEγ t).const_mul (-(D_inf * K₀ / (γ * (γ - a₁)))) using 1
        dsimp [W]; field_simp [hγ_pos.ne', hγa₁.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprim t) (hc3.intervalIntegrable 0 T)]
      simp only [mul_zero, Real.exp_zero, mul_one, neg_mul, sub_neg_eq_add]
      have hnn : 0 ≤ D_inf * K₀ / (γ * (γ - a₁)) * Real.exp (-(γ * T)) := by positivity
      linarith
    have hHT_le : H T ≤ (B + C / 2 + D_inf * K₀ / (γ * (γ - a₁))) / I_μ :=
      (le_div_iff₀ hIμ_pos).mpr (by dsimp [I_μ]; linarith)
    simp only [H, sub_self, mul_zero, Real.exp_zero, mul_one] at hHT_le
    linarith

/-! ### 3. Weyl Subtraction, Trace-Switch Independence, & Entering-Wedge Dominance -/

/-- Theorem 3 (`prop:typea`, Weyl response subtraction, trace-switch independence, and coframe-to-ODE
bridge):
composes three genuine steps on `[0, T]`:
1. Weyl response subtraction (`f̃ = F_tot - G` and trace-switched `f̃_sw = (F_tot + Δχ) - G`) yields
   the identical uniform bound `B̃ = B_F + C_G L ell^{3/2}` and span `2 B̃`, whether an optional
   smooth trace switch `Δχ` is kept, changed, or set to zero (provided `|F_tot + Δχ| ≤ B_F`).
2. Exponential-lapse past null-segment slope decay (`typeA_weighted_null_segment_slope`) along both
   past null rays of length `L_seg(t) ∈ [L_0 + (γ/2) t, L_max]` (`L_0 > 0`) bounds both null
   derivatives `f̃_τ ± f̃_σ` at `t` by `K_0 e^{-γ t} + A_null L_max` with
   `K_0 = 4 B̃ e^{-2 L_0} / (1 - e^{-2 L_0})`.
3. Pointwise coframe positivity (`TypeAEndpoint.typeA_coframe_forcing`) converts `0 ≤ P + √(L N)`
   and the coframe Hessian balance for the supplied `(v, dv)` pair into the exact entering-wedge ODE
   inequality
   `dv t + (driftτ t + |driftσ t|) * v t ≤ -(c₀ ell k_star) e^{2(t - T)} + (R_coframe + D_inf A_null L_max) + D_inf K_0 e^{-γ t}`
   (applying the ODE to a trace-switched solution requires supplying its own coframe, derivative,
   and past-segment data obeying the same hypotheses). -/
theorem typeA_weyl_subtraction_and_trace_independence
    (T ell k_star c₀ B_F C_G L_weyl L₀ L_max γ A_null R_coframe D_inf : ℝ)
    (hBF : 0 ≤ B_F) (hCG : 0 ≤ C_G) (hLw : 0 ≤ L_weyl) (hell : 0 < ell)
    (hL₀ : 0 < L₀) (hγ : 0 ≤ γ) (hA : 0 ≤ A_null)
    -- Pointwise boundedness of original, Weyl response, and trace-switched mean on `[0, T]`
    (F_tot G Δχ : ℝ → ℝ)
    (hF : ∀ t ∈ Icc 0 T, |F_tot t| ≤ B_F)
    (hG : ∀ t ∈ Icc 0 T, |G t| ≤ C_G * L_weyl * ell ^ (3 / 2 : ℝ))
    (hF_switch : ∀ t ∈ Icc 0 T, |F_tot t + Δχ t| ≤ B_F)
    -- Coframe positivity & Hessian balance data along `[0, T]` for the supplied `(v, dv)` pair
    -- (a trace-switched application requires its own coframe, derivative, and segment data)
    (L_cf N_cf P_cf w_cf K_cf A_cf E_cf v fσ dv driftτ driftσ : ℝ → ℝ)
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
        (if sgn then v t + fσ t else v t - fσ t) ≤ vn x) :
    let B_tilde := B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)
    let K₀ := 4 * B_tilde * Real.exp (-2 * L₀) / (1 - Real.exp (-2 * L₀))
    0 ≤ B_tilde ∧
    0 ≤ K₀ ∧
    (∀ t ∈ Icc 0 T, |F_tot t - G t| ≤ B_tilde ∧ |(F_tot t + Δχ t) - G t| ≤ B_tilde) ∧
    (∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      (F_tot t₁ - G t₁) - (F_tot t₂ - G t₂) ≤ 2 * B_tilde ∧
      ((F_tot t₁ + Δχ t₁) - G t₁) - ((F_tot t₂ + Δχ t₂) - G t₂) ≤ 2 * B_tilde) ∧
    (∀ t ∈ Icc 0 T,
      dv t + (driftτ t + |driftσ t|) * v t ≤
        -(c₀ * ell * k_star) * Real.exp (2 * (t - T)) +
          (R_coframe + D_inf * A_null * L_max) + D_inf * K₀ * Real.exp (-γ * t)) := by
  intro B_tilde K₀
  have hBt : 0 ≤ B_tilde := by dsimp [B_tilde]; positivity
  have hexp_lt1 : Real.exp (-2 * L₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hdenom0_pos : 0 < 1 - Real.exp (-2 * L₀) := sub_pos.mpr hexp_lt1
  have hK₀_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hbound : ∀ t ∈ Icc 0 T, |F_tot t - G t| ≤ B_tilde ∧ |(F_tot t + Δχ t) - G t| ≤ B_tilde :=
    fun t ht =>
      ⟨(abs_sub _ _).trans (add_le_add (hF t ht) (hG t ht)),
       (abs_sub _ _).trans (add_le_add (hF_switch t ht) (hG t ht))⟩
  have hspan : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      (F_tot t₁ - G t₁) - (F_tot t₂ - G t₂) ≤ 2 * B_tilde ∧
      ((F_tot t₁ + Δχ t₁) - G t₁) - ((F_tot t₂ + Δχ t₂) - G t₂) ≤ 2 * B_tilde := by
    intro t₁ ht₁ t₂ ht₂
    exact ⟨by linarith [(abs_le.mp (hbound t₁ ht₁).1).2, (abs_le.mp (hbound t₂ ht₂).1).1],
           by linarith [(abs_le.mp (hbound t₁ ht₁).2).2, (abs_le.mp (hbound t₂ ht₂).2).1]⟩
  refine ⟨hBt, hK₀_nn, hbound, hspan, ?_⟩
  intro t ht
  have hray : ∀ sgn : Bool,
      (if sgn then v t + fσ t else v t - fσ t) ≤ K₀ * Real.exp (-γ * t) + A_null * L_max := by
    intro sgn
    obtain ⟨fn, vn, dvn, x, x₀, L_seg, h₀, hh₀, hL_lb, hL_ub, hfn_b, hfn_d, hvn_d, hvn_u, hmatch⟩ :=
      hseg t ht sgn
    have hL_pos : 0 < L_seg := by nlinarith [ht.1]
    let hfun : ℝ → ℝ := fun s => h₀ * Real.exp (-2 * (s - x₀))
    have hh_cont : ContinuousOn hfun (Icc (x - L_seg) x) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
    have hh_anti : AntitoneOn hfun (Icc (x - L_seg) x) := by
      intro a _ b _ hab
      dsimp [hfun]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hh₀.le
    have hh_pos : ∀ s ∈ Icc (x - L_seg) x, 0 < hfun s := fun s _ =>
      mul_pos hh₀ (Real.exp_pos _)
    have hvn_cont : ContinuousOn vn (Icc (x - L_seg) x) := by
      have hdiv_cont : ContinuousOn (fun y => vn y / hfun y) (Icc (x - L_seg) x) :=
        fun s hs => (hvn_d s hs).continuousAt.continuousWithinAt
      have hmul_cont := hdiv_cont.mul hh_cont
      refine hmul_cont.congr fun s hs => ?_
      exact (div_mul_cancel₀ (vn s) (hh_pos s hs).ne').symm
    have hslope := (typeA_weighted_null_segment_slope fn vn hfun dvn x L_seg B_tilde A_null
      hL_pos hBt hA hh_cont hvn_cont hh_anti hh_pos hfn_b hfn_d hvn_d hvn_u).2.2.2 h₀ x₀ hh₀ (fun _ _ => rfl)
    have hexp_le : Real.exp (-2 * L_seg) ≤ Real.exp (-2 * L₀) * Real.exp (-γ * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hdenom_ge : 1 - Real.exp (-2 * L₀) ≤ 1 - Real.exp (-2 * L_seg) := by
      have : Real.exp (-2 * L_seg) ≤ Real.exp (-2 * L₀) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1])
      linarith
    have hnum_le : 4 * B_tilde * Real.exp (-2 * L_seg) ≤
        4 * B_tilde * Real.exp (-2 * L₀) * Real.exp (-γ * t) := by
      have := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 4 * B_tilde)
      linarith
    have hfrac_le : 4 * B_tilde * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L_seg)) ≤
        K₀ * Real.exp (-γ * t) := by
      calc 4 * B_tilde * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L_seg))
          ≤ 4 * B_tilde * Real.exp (-2 * L_seg) / (1 - Real.exp (-2 * L₀)) :=
            div_le_div_of_nonneg_left (by positivity) hdenom0_pos hdenom_ge
        _ ≤ (4 * B_tilde * Real.exp (-2 * L₀) * Real.exp (-γ * t)) / (1 - Real.exp (-2 * L₀)) :=
            div_le_div_of_nonneg_right hnum_le hdenom0_pos.le
        _ = K₀ * Real.exp (-γ * t) := by dsimp [K₀]; ring
    have hA_le : A_null * L_seg ≤ A_null * L_max := mul_le_mul_of_nonneg_left hL_ub hA
    linarith
  have hu1 : v t + fσ t ≤ K₀ * Real.exp (-γ * t) + A_null * L_max := by simpa using hray true
  have hu2 : v t - fσ t ≤ K₀ * Real.exp (-γ * t) + A_null * L_max := by simpa using hray false
  have hcf := typeA_coframe_forcing (L_cf t) (N_cf t) (P_cf t) (w_cf t) (K_cf t) (A_cf t) (E_cf t)
    (v t) (fσ t) (dv t) (driftτ t) (driftσ t) (K₀ * Real.exp (-γ * t) + A_null * L_max)
    (hL_cf t ht) (hN_cf t ht) (hw_cf t ht) (hK_cf t ht) (hcoframe t ht) (hbalance t ht) hu1 hu2
  have hC_nn : 0 ≤ K₀ * Real.exp (-γ * t) + A_null * L_max := by
    have hLmax_nn : 0 ≤ L_max := by
      obtain ⟨_, _, _, _, _, L_seg, _, _, hL_lb, hL_ub, _⟩ := hseg t ht true
      nlinarith [ht.1]
    positivity
  have hD_step : |driftσ t| * (K₀ * Real.exp (-γ * t) + A_null * L_max) ≤
      D_inf * (K₀ * Real.exp (-γ * t) + A_null * L_max) :=
    mul_le_mul_of_nonneg_right (hdriftσ t ht) hC_nn
  linarith [hforcing_cf t ht]

/-- Theorem 4 (`prop:typea`, entering-wedge forcing dominance when `k_* ≫ M`):
given the entering-wedge ODE estimate at `e_*` (`app_i.tex:245-249`) with
`c_1 = c_0 * ell * k_*`, `1/2 ≤ a_0`, `a_1 = 1 + δ_a` (`0 ≤ δ_a ≤ 1/2`),
`R ≤ C_R * M * ell`, `I_μ ≥ c_I * ell⁻¹ * √k_*`, and `B_num ≥ 0`:
1. `v_end ≤ -(1 / 3) * c_1 * (1 - δ_a / 3) + (C_R / a_0) * M * ell + (B_num / c_I) * (ell / √k_*)`;
2. Whenever `k_*` dominates both the remainder scale `M` (`(C_R / a_0) * M ≤ (c_0 / 12) * k_*`) and
   the inverse-integrating-factor term (`B_num / c_I ≤ (c_0 / 12) * k_* * √k_*`), the forcing
   dominates the error and forces `v_end ≤ -(c_0 / 12) * ell * k_*` (with constant `c_0 / 12`
   independent of `ell`, `k_*`, `M`, and `F_tot`). -/
theorem typeA_entering_wedge_forcing_dominance
    (v_end ell k_star M c₀ a₀ δ_a R C_R I_μ c_I B_num : ℝ)
    (hell : 0 < ell) (hk : 0 < k_star) (hc₀ : 0 < c₀)
    (ha₀ : 1 / 2 ≤ a₀) (hδ0 : 0 ≤ δ_a) (hδ1 : δ_a ≤ 1 / 2)
    (hR : R ≤ C_R * M * ell) (hcI : 0 < c_I) (hBnum : 0 ≤ B_num)
    (hIμ : c_I * ell⁻¹ * Real.sqrt k_star ≤ I_μ)
    (hode : v_end ≤ -(c₀ * ell * k_star) / (2 + (1 + δ_a)) + R / a₀ + B_num / I_μ) :
    v_end ≤ -(1 / 3 : ℝ) * (c₀ * ell * k_star) * (1 - δ_a / 3) +
      (C_R / a₀) * M * ell + (B_num / c_I) * (ell / Real.sqrt k_star) ∧
    ((C_R / a₀) * M ≤ (c₀ / 12) * k_star →
      B_num / c_I ≤ (c₀ / 12) * k_star * Real.sqrt k_star →
      v_end ≤ -(c₀ / 12) * ell * k_star) := by
  have ha₀_pos : 0 < a₀ := by linarith
  have hsqrt_pos : 0 < Real.sqrt k_star := Real.sqrt_pos.mpr hk
  have hI_lb_pos : 0 < c_I * ell⁻¹ * Real.sqrt k_star := by positivity
  have hIμ_pos : 0 < I_μ := lt_of_lt_of_le hI_lb_pos hIμ
  -- (1/3)*(1 - δ_a / 3) ≤ 1 / (3 + δ_a) since (3 - δ_a)(3 + δ_a) = 9 - δ_a^2 ≤ 9
  have hfrac : (1 / 3 : ℝ) * (1 - δ_a / 3) ≤ 1 / (2 + (1 + δ_a)) := by
    rw [show 2 + (1 + δ_a) = 3 + δ_a by ring]
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 + δ_a)]
    nlinarith [sq_nonneg δ_a]
  have hterm1 : -(c₀ * ell * k_star) / (2 + (1 + δ_a)) ≤
      -(1 / 3 : ℝ) * (c₀ * ell * k_star) * (1 - δ_a / 3) := by
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ c₀ * ell * k_star)
    have hr1 : -(c₀ * ell * k_star) / (2 + (1 + δ_a)) =
        -(c₀ * ell * k_star * (1 / (2 + (1 + δ_a)))) := by ring
    have hr2 : -(1 / 3 : ℝ) * (c₀ * ell * k_star) * (1 - δ_a / 3) =
        -(c₀ * ell * k_star * (1 / 3 * (1 - δ_a / 3))) := by ring
    linarith
  have hterm2 : R / a₀ ≤ (C_R / a₀) * M * ell := by
    have h1 := div_le_div_of_nonneg_right hR ha₀_pos.le
    linarith [show C_R * M * ell / a₀ = (C_R / a₀) * M * ell by ring]
  have hterm3 : B_num / I_μ ≤ (B_num / c_I) * (ell / Real.sqrt k_star) := by
    have h1 := div_le_div_of_nonneg_left hBnum hI_lb_pos hIμ
    have h2 : B_num / (c_I * ell⁻¹ * Real.sqrt k_star) =
        (B_num / c_I) * (ell / Real.sqrt k_star) := by
      field_simp [hcI.ne', hell.ne', hsqrt_pos.ne']
    linarith
  have hmain : v_end ≤ -(1 / 3 : ℝ) * (c₀ * ell * k_star) * (1 - δ_a / 3) +
      (C_R / a₀) * M * ell + (B_num / c_I) * (ell / Real.sqrt k_star) := by
    linarith
  refine ⟨hmain, fun hdomM hdomI => ?_⟩
  have hlead : -(1 / 3 : ℝ) * (c₀ * ell * k_star) * (1 - δ_a / 3) ≤ -(c₀ / 4) * ell * k_star := by
    have h1 : (3 / 4 : ℝ) ≤ 1 - δ_a / 3 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 / 3 : ℝ) * (c₀ * ell * k_star))
    linarith
  have hM_bound : (C_R / a₀) * M * ell ≤ (c₀ / 12) * ell * k_star := by
    have h1 := mul_le_mul_of_nonneg_right hdomM hell.le
    linarith
  have hI_bound : (B_num / c_I) * (ell / Real.sqrt k_star) ≤ (c₀ / 12) * ell * k_star := by
    have h1 := mul_le_mul_of_nonneg_right hdomI (div_nonneg hell.le hsqrt_pos.le)
    have h2 : (c₀ / 12) * k_star * Real.sqrt k_star * (ell / Real.sqrt k_star) =
        (c₀ / 12) * ell * k_star := by
      field_simp [hsqrt_pos.ne']
    linarith
  linarith

/-! ### 4. General-`k_*` Entering-Wedge Exponents (`-11/2`, `-17/2`) & Cap Specialization (`-15/2`, `-21/2`) -/

/-- Theorem 5 (`prop:typea`, entering-wedge same-ray slope `-11/2` and weighted current `-17/2`):
at any certified entering-wedge endpoint `e_*` with mass `k_* > 0`, scale `ell > 0`,
centre-line decrease `∑ i, w i * u i ≤ -c * ell * k_*`, affine scale
`affine i ≥ K * k_* * ell ^ (-(13/2))`, Weyl derivative response `response i ≤ (c/2) * ell * k_*`,
areal radius `r ≤ R * ell ^ (3/2)`, and radius-derivative error
`2 * dr i * f ≤ (c * K / 4) * k_*^2 * ell ^ (-(11/2)) * r`,
there exists a SAME null ray `i : Fin 2` on which:
- `slope = affine i * (u i + response i) ≤ -(c * K / 2) * k_*^2 * ell ^ (-(11/2))`;
- `current = (r^2 * slope + 2 * r * dr i * f) / r^4 ≤ -(c * K / (4 * R^2)) * k_*^2 * ell ^ (-(17/2))`. -/
theorem typeA_entering_wedge_same_ray_slope_and_current
    (ell k_star r R c K f : ℝ)
    (hell : 0 < ell) (hk : 0 < k_star) (hr : 0 < r) (hR : 0 < R) (hc : 0 < c) (hK : 0 < K)
    (hradius : r ≤ R * ell ^ (3 / 2 : ℝ))
    (w u response affine dr : Fin 2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hline : ∑ i, w i * u i ≤ -(c * ell * k_star))
    (haffine : ∀ i, K * k_star * ell ^ (-(13 / 2) : ℝ) ≤ affine i)
    (hresponse : ∀ i, response i ≤ (c * ell * k_star) / 2)
    (hradiusTerm : ∀ i, 2 * dr i * f ≤ (c * K / 4) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) * r) :
    ∃ i : Fin 2,
      let slope := affine i * (u i + response i)
      let current := (r ^ 2 * slope + 2 * r * dr i * f) / r ^ 4
      slope ≤ -(c * K / 2) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) ∧
      current ≤ -(c * K / (4 * R ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) := by
  have hidx : ∃ i, 0 < w i := by
    by_contra! h
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [hwsum] at hs; norm_num at hs
  have hi : ∃ i, u i ≤ -(c * ell * k_star) := by
    by_contra! h
    obtain ⟨i, hi⟩ := hidx
    have hlt : (∑ j, w j * (-(c * ell * k_star))) < ∑ j, w j * u j := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
      ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩
    rw [← Finset.sum_mul, hwsum, one_mul] at hlt
    linarith
  obtain ⟨i, hi⟩ := hi
  let g13 := ell ^ (-(13 / 2) : ℝ)
  let g11 := ell ^ (-(11 / 2) : ℝ)
  let p := ell ^ (3 / 2 : ℝ)
  have hg13 : 0 < g13 := Real.rpow_pos_of_pos hell _
  have hg11 : 0 < g11 := Real.rpow_pos_of_pos hell _
  have hp : 0 < p := Real.rpow_pos_of_pos hell _
  have hpow11 : g13 * ell = g11 := by
    dsimp [g13, g11]
    rw [← Real.rpow_add_one hell.ne']
    norm_num
  have hA : 0 < affine i := (mul_pos (mul_pos hK hk) hg13).trans_le (haffine i)
  have hjet : affine i * (u i + response i) ≤ -(c * K / 2) * k_star ^ 2 * g11 := by
    have hneg_half : -(c * ell * k_star / 2) ≤ 0 := by
      have : 0 ≤ c * ell * k_star / 2 := by positivity
      linarith
    calc affine i * (u i + response i)
        ≤ affine i * (-(c * ell * k_star / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [hi, hresponse i]) hA.le
      _ ≤ (K * k_star * g13) * (-(c * ell * k_star / 2)) :=
            mul_le_mul_of_nonpos_right (haffine i) hneg_half
      _ = -(c * K / 2) * k_star ^ 2 * (g13 * ell) := by ring
      _ = -(c * K / 2) * k_star ^ 2 * g11 := by rw [hpow11]
  refine ⟨i, hjet, ?_⟩
  dsimp only
  have hscaled : (r ^ 2 * (affine i * (u i + response i)) + 2 * r * dr i * f) / r ^ 4 ≤
      -(c * K / 4) * k_star ^ 2 * g11 / r ^ 2 := by
    apply (div_le_iff₀ (pow_pos hr 4)).mpr
    have hleft := mul_le_mul_of_nonneg_left hjet (sq_nonneg r)
    have hright := mul_le_mul_of_nonneg_left (hradiusTerm i) hr.le
    rw [show -(c * K / 4) * k_star ^ 2 * g11 / r ^ 2 * r ^ 4 =
      -(c * K / 4) * k_star ^ 2 * g11 * r ^ 2 by field_simp [hr.ne']]
    nlinarith only [hleft, hright]
  refine hscaled.trans ?_
  have hsq : r ^ 2 ≤ (R * p) ^ 2 := pow_le_pow_left₀ hr.le hradius 2
  have hone : ((R * p) ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
    (inv_le_inv₀ (sq_pos_of_pos (mul_pos hR hp)) (sq_pos_of_pos hr)).mpr hsq
  have hnegative : -(c * K / 4) * k_star ^ 2 * g11 ≤ 0 := by
    have hcp : 0 ≤ (c * K / 4) * k_star ^ 2 * g11 := by positivity
    linarith
  have hmono := mul_le_mul_of_nonpos_left hone hnegative
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hmono
  refine hmono.trans_eq ?_
  have hpower : g11 / p ^ 2 = ell ^ (-(17 / 2) : ℝ) := by
    dsimp [g11, p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell.le, ← Real.rpow_sub hell]
    norm_num
  rw [← hpower, mul_pow]
  field_simp [hR.ne', hp.ne']

/-- Theorem 6 (`prop:typea`, `K53`, high-arm cap specialization `k_* = c_cap * ell⁻¹`):
specializing `typeA_entering_wedge_same_ray_slope_and_current` at the attained high-arm cap
`k_* = c_cap * ell⁻¹` (`0 < c_cap`) recovers the exact `K53` exponents `ell ^ (-(15/2))` (slope)
and `ell ^ (-(21/2))` (weighted current) on the same ray. -/
theorem typeA_high_arm_cap_specialization
    (ell c_cap r R c K f : ℝ)
    (hell : 0 < ell) (hcap : 0 < c_cap) (hr : 0 < r) (hR : 0 < R) (hc : 0 < c) (hK : 0 < K)
    (hradius : r ≤ R * ell ^ (3 / 2 : ℝ))
    (w u response affine dr : Fin 2 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hline : ∑ i, w i * u i ≤ -(c * c_cap))
    (haffine : ∀ i, K * c_cap * ell ^ (-(15 / 2) : ℝ) ≤ affine i)
    (hresponse : ∀ i, response i ≤ (c * c_cap) / 2)
    (hradiusTerm : ∀ i, 2 * dr i * f ≤ (c * K * c_cap ^ 2 / 4) * ell ^ (-(15 / 2) : ℝ) * r) :
    ∃ i : Fin 2,
      let slope := affine i * (u i + response i)
      let current := (r ^ 2 * slope + 2 * r * dr i * f) / r ^ 4
      slope ≤ -(c * K * c_cap ^ 2 / 2) * ell ^ (-(15 / 2) : ℝ) ∧
      current ≤ -(c * K * c_cap ^ 2 / (4 * R ^ 2)) * ell ^ (-(21 / 2) : ℝ) := by
  set k_star : ℝ := c_cap * ell⁻¹
  have hk : 0 < k_star := mul_pos hcap (inv_pos.mpr hell)
  have hck : c * ell * k_star = c * c_cap := by
    dsimp [k_star]; field_simp [hell.ne']
  have hk_aff : K * k_star * ell ^ (-(13 / 2) : ℝ) = K * c_cap * ell ^ (-(15 / 2) : ℝ) := by
    dsimp [k_star]
    have hpow : ell⁻¹ * ell ^ (-(13 / 2) : ℝ) = ell ^ (-(15 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hell]; norm_num
    calc K * (c_cap * ell⁻¹) * ell ^ (-(13 / 2) : ℝ)
        = K * c_cap * (ell⁻¹ * ell ^ (-(13 / 2) : ℝ)) := by ring
      _ = K * c_cap * ell ^ (-(15 / 2) : ℝ) := by rw [hpow]
  have hk_sq11 : k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) = c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ) := by
    dsimp [k_star]
    have hpow : (ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ) = ell ^ (-(15 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hell.le, ← Real.rpow_add hell]
      norm_num
    calc (c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ)
        = c_cap ^ 2 * ((ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ)) := by ring
      _ = c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ) := by rw [hpow]
  have hk_sq17 : k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) = c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ) := by
    dsimp [k_star]
    have hpow : (ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ) = ell ^ (-(21 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hell.le, ← Real.rpow_add hell]
      norm_num
    calc (c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ)
        = c_cap ^ 2 * ((ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ)) := by ring
      _ = c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ) := by rw [hpow]
  have hmain := typeA_entering_wedge_same_ray_slope_and_current ell k_star r R c K f
    hell hk hr hR hc hK hradius w u response affine dr hw hwsum
    (by rwa [hck])
    (fun i => by rw [hk_aff]; exact haffine i)
    (fun i => by rw [hck]; exact hresponse i)
    (fun i => by
      have hrew : (c * K / 4) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) * r =
          (c * K * c_cap ^ 2 / 4) * ell ^ (-(15 / 2) : ℝ) * r := by
        calc (c * K / 4) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) * r
            = (c * K / 4) * (k_star ^ 2 * ell ^ (-(11 / 2) : ℝ)) * r := by ring
          _ = (c * K / 4) * (c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ)) * r := by rw [hk_sq11]
          _ = (c * K * c_cap ^ 2 / 4) * ell ^ (-(15 / 2) : ℝ) * r := by ring
      rw [hrew]; exact hradiusTerm i)
  obtain ⟨i, hslope, hcurr⟩ := hmain
  refine ⟨i, ?_, ?_⟩
  · calc affine i * (u i + response i)
        ≤ -(c * K / 2) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) := hslope
      _ = -(c * K / 2) * (k_star ^ 2 * ell ^ (-(11 / 2) : ℝ)) := by ring
      _ = -(c * K / 2) * (c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ)) := by rw [hk_sq11]
      _ = -(c * K * c_cap ^ 2 / 2) * ell ^ (-(15 / 2) : ℝ) := by ring
  · calc (r ^ 2 * (affine i * (u i + response i)) + 2 * r * dr i * f) / r ^ 4
        ≤ -(c * K / (4 * R ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) := hcurr
      _ = -(c * K / (4 * R ^ 2)) * (k_star ^ 2 * ell ^ (-(17 / 2) : ℝ)) := by ring
      _ = -(c * K / (4 * R ^ 2)) * (c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ)) := by rw [hk_sq17]
      _ = -(c * K * c_cap ^ 2 / (4 * R ^ 2)) * ell ^ (-(21 / 2) : ℝ) := by ring

/-! ### 5. Sharp Negative Control: Wedge Certification Alone Does Not Fix Sign -/

/-- Theorem 7 (`prop:typea`, sharp negative control `app_i.tex:248`):
for any `T > 0`, when the forcing `c_1` does NOT dominate the remainder `Λ` (specifically
`c_1 + 2 * c_0 ≤ Λ` with `c_0 > 0`), there exist explicit smooth functions `g, v, dv`
(`g(t) = v(t) = dv(t) = c_0 * exp(t - T)`) satisfying `|g(t)| ≤ c_0`, `g(T) - g(0) ≤ c_0`,
`HasDerivAt g (v t) t`, `HasDerivAt v (dv t) t`, and the exact centre-line ODE inequality
`dv(t) + v(t) ≤ -c_1 * exp(2 * (t - T)) + Λ` for ALL `t ∈ [0, T]`, yet with STRICTLY POSITIVE
endpoint derivative `v(T) = c_0 > 0`. Thus certifying the wedge without `k_* ≫ M` cannot fix
the sign of `f̃_τ(e_*)`. -/
theorem typeA_wedge_alone_no_sign_control
    (T c₁ c₀ Λ : ℝ) (hT : 0 < T) (hc₁ : 0 ≤ c₁) (hc₀ : 0 < c₀) (hΛ : c₁ + 2 * c₀ ≤ Λ) :
    ∃ g v dv : ℝ → ℝ,
      (∀ t ∈ Icc 0 T, |g t| ≤ c₀) ∧
      g T - g 0 ≤ c₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt g (v t) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t) ∧
      (∀ t ∈ Icc 0 T, dv t + v t ≤ -c₁ * Real.exp (2 * (t - T)) + Λ) ∧
      0 < v T := by
  let f : ℝ → ℝ := fun t => c₀ * Real.exp (t - T)
  have hf_deriv : ∀ t ∈ Icc 0 T, HasDerivAt f (f t) t := fun t _ => by
    have h1 := ((hasDerivAt_id t).sub_const T).exp
    simpa [f, mul_one] using h1.const_mul c₀
  refine ⟨f, f, f, ?_, ?_, hf_deriv, hf_deriv, ?_, ?_⟩
  · intro t ht
    have hexp_le : Real.exp (t - T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
    have hnn : 0 ≤ c₀ * Real.exp (t - T) := mul_nonneg hc₀.le (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    nlinarith
  · simp only [f, sub_self, Real.exp_zero, mul_one, zero_sub]
    have hpos : 0 < c₀ * Real.exp (-T) := mul_pos hc₀ (Real.exp_pos _)
    have hlt1 : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    nlinarith
  · intro t ht
    have he1 : Real.exp (t - T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
    have he2 : Real.exp (2 * (t - T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.2])
    dsimp [f]
    nlinarith
  · simp [f, hc₀]

/-! ### 6. Master Composed High-Arm & Entering-Wedge Return -/

/-- Theorem 8 (`prop:typea` end-to-end master composed return):
wires ALL components of `TypeAHighArmWedge` and `TypeAEndpoint` end to end in one declaration:
from Weyl subtraction & trace-switch bounds (`|F_tot| ≤ B_F`, `|G| ≤ C_G L ell^{3/2}`), exponential-lapse
past null-segment decay (`typeA_weighted_null_segment_slope`), and pointwise coframe positivity
(`TypeAEndpoint.typeA_coframe_forcing` via `typeA_weyl_subtraction_and_trace_independence`), through
entering-wedge retained-drift ODE integration (`typeA_entering_wedge_drift_ode`) and forcing dominance
(`typeA_entering_wedge_forcing_dominance`), directly to:
1. `v T ≤ -(c₀ / 12) * ell * k_star`;
2. same-ray negative slope `≤ -(c₀ K_aff / 24) k_*^2 ℓ_A^{-11/2}` and weighted current
   `≤ -(c₀ K_aff / (48 R_rad^2)) k_*^2 ℓ_A^{-17/2}` (`typeA_entering_wedge_same_ray_slope_and_current`);
3. on that exact same ray, high-arm cap specialization (`k_* = c_cap ℓ_A^{-1}`) yielding the exact
   `K53` powers `-(c₀ K_aff c_cap^2 / 24) ℓ_A^{-15/2}` and
   `-(c₀ K_aff c_cap^2 / (48 R_rad^2)) ℓ_A^{-21/2}` (`typeA_high_arm_cap_specialization`). -/
theorem typeA_high_arm_and_wedge_master_return
    (F_tot G Δχ v fσ dv L_cf N_cf P_cf w_cf K_cf A_cf E_cf driftτ driftσ : ℝ → ℝ)
    (T ell k_star M r R_rad c₀ a₀ δ_a γ B_F C_G L_weyl L₀ L_max A_null R_coframe C_R D_inf c_I K_aff f_end : ℝ)
    (hT : 0 < T) (hell : 0 < ell) (hk : 0 < k_star) (hr : 0 < r) (hR_rad : 0 < R_rad)
    (hc₀ : 0 < c₀) (hK_aff : 0 < K_aff) (hcI : 0 < c_I)
    (hBF : 0 ≤ B_F) (hCG : 0 ≤ C_G) (hLw : 0 ≤ L_weyl) (hL₀ : 0 < L₀)
    (hA_null : 0 ≤ A_null) (hR_cf_nn : 0 ≤ R_coframe) (hD : 0 ≤ D_inf)
    (ha₀ : 1 / 2 ≤ a₀) (ha₀_le : a₀ ≤ 1 + δ_a) (hδ0 : 0 ≤ δ_a) (hδ1 : δ_a ≤ 1 / 2)
    (hγ : 1 + δ_a < γ)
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
    -- Centre-line regularity & effective drift `a(t) = driftτ(t) + |driftσ(t)|`
    (ha_cont : Continuous (fun t => driftτ t + |driftσ t|))
    (hv_cont : ContinuousOn v (Icc 0 T))
    (hdrift : ∀ t ∈ Icc 0 T, a₀ ≤ driftτ t + |driftσ t| ∧ driftτ t + |driftσ t| ≤ 1 + δ_a)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => F_tot s - G s) (v t) t)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t)
    -- Remainder scaling, integrating-factor scaling, and dominance
    (hR_le : R_coframe + D_inf * A_null * L_max ≤ C_R * M * ell)
    (hIμ_scale : c_I * ell⁻¹ * Real.sqrt k_star ≤ (Real.exp (a₀ * T) - 1) / a₀)
    (hdomM : (C_R / a₀) * M ≤ (c₀ / 12) * k_star)
    (hdomI :
      (2 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) +
        (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) +
        D_inf * (4 * (B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)) * Real.exp (-2 * L₀) /
          (1 - Real.exp (-2 * L₀))) / (γ * (γ - (1 + δ_a)))) / c_I ≤
      (c₀ / 12) * k_star * Real.sqrt k_star)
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
  have ha₀_pos : 0 < a₀ := by linarith
  have hγ_nn : 0 ≤ γ := by linarith
  have hbridge := typeA_weyl_subtraction_and_trace_independence
    T ell k_star c₀ B_F C_G L_weyl L₀ L_max γ A_null R_coframe D_inf
    hBF hCG hLw hell hL₀ hγ_nn hA_null F_tot G Δχ hF hG hF_switch
    L_cf N_cf P_cf w_cf K_cf A_cf E_cf v fσ dv driftτ driftσ
    hL_cf hN_cf hw_cf hK_cf hcoframe hbalance hforcing_cf hdriftσ hseg
  rcases hbridge with ⟨hBt, hK₀_nn, _, hspan_all, hforcing⟩
  let B_tilde := B_F + C_G * L_weyl * ell ^ (3 / 2 : ℝ)
  let K₀ := 4 * B_tilde * Real.exp (-2 * L₀) / (1 - Real.exp (-2 * L₀))
  let R_tot := R_coframe + D_inf * A_null * L_max
  have hLmax_nn : 0 ≤ L_max := by
    obtain ⟨_, _, _, _, _, L_seg, _, _, hL_lb, hL_ub, _⟩ := hseg 0 ⟨le_rfl, hT.le⟩ true
    nlinarith
  have hR_tot_nn : 0 ≤ R_tot := by dsimp [R_tot]; positivity
  have hspan : (F_tot T - G T) - (F_tot 0 - G 0) ≤ 2 * B_tilde :=
    (hspan_all T ⟨hT.le, le_rfl⟩ 0 ⟨le_rfl, hT.le⟩).1
  have hode := typeA_entering_wedge_drift_ode (fun s => F_tot s - G s) v dv
    (fun t => driftτ t + |driftσ t|) T a₀ (1 + δ_a) γ
    (c₀ * ell * k_star) R_tot (2 * B_tilde) D_inf K₀
    hT ha₀_pos ha₀_le hγ (by positivity) hR_tot_nn (by positivity) hD hK₀_nn
    ha_cont hv_cont hdrift hg hderiv hforcing hspan
  let F (t : ℝ) := ∫ x in (0 : ℝ)..t, (driftτ x + |driftσ x|)
  let μ (t : ℝ) := Real.exp (F t - F T)
  let I_μ := ∫ t in (0 : ℝ)..T, (μ t)⁻¹
  let B_num := 2 * B_tilde + (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) +
    D_inf * K₀ / (γ * (γ - (1 + δ_a)))
  have hBnum_nn : 0 ≤ B_num := by
    have hγ' : 0 < γ - (1 + δ_a) := sub_pos.mpr hγ
    have hγ_pos : 0 < γ := by linarith
    dsimp [B_num]; positivity
  have hIμ_lb : c_I * ell⁻¹ * Real.sqrt k_star ≤ I_μ := hIμ_scale.trans hode.1
  have hode_rew : v T ≤ -(c₀ * ell * k_star) / (2 + (1 + δ_a)) + R_tot / a₀ + B_num / I_μ := by
    have h1 := hode.2.2
    have heq : (c₀ * ell * k_star / (2 + (1 + δ_a))) / 2 =
        (c₀ * ell * k_star) / (2 * (2 + (1 + δ_a))) := by
      rw [div_div, mul_comm (2 + (1 + δ_a)) 2]
    have heq2 : -(c₀ * ell * k_star / (2 + (1 + δ_a))) =
        -(c₀ * ell * k_star) / (2 + (1 + δ_a)) := by ring
    dsimp only [B_num, I_μ, μ, F] at h1 ⊢
    rw [heq, heq2] at h1
    exact h1
  have hvT : v T ≤ -(c₀ / 12) * ell * k_star :=
    (typeA_entering_wedge_forcing_dominance (v T) ell k_star M c₀ a₀ δ_a R_tot C_R I_μ c_I B_num
      hell hk hc₀ ha₀ hδ0 hδ1 hR_le hcI hBnum_nn hIμ_lb hode_rew).2 hdomM hdomI
  have hline : ∑ i, w i * u i ≤ -((c₀ / 12) * ell * k_star) := by linarith
  obtain ⟨i, hslope, hcurr⟩ := typeA_entering_wedge_same_ray_slope_and_current ell k_star r R_rad
    (c₀ / 12) K_aff f_end hell hk hr hR_rad (by positivity) hK_aff hradius
    w u response affine dr hw hwsum hline haffine hresponse hradiusTerm
  refine ⟨hvT, i, ?_, ?_, ?_⟩
  · linarith [show -((c₀ / 12) * K_aff / 2) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) =
      -(c₀ * K_aff / 24) * k_star ^ 2 * ell ^ (-(11 / 2) : ℝ) by ring]
  · linarith [show -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) =
      -(c₀ * K_aff / (48 * R_rad ^ 2)) * k_star ^ 2 * ell ^ (-(17 / 2) : ℝ) by ring]
  · intro c_cap hcap hk_eq
    subst hk_eq
    have hpow15 : (c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ) =
        c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ) := by
      rw [mul_pow, mul_assoc, inv_pow, ← Real.rpow_natCast ell 2, ← Real.rpow_neg hell.le,
        ← Real.rpow_add hell]
      norm_num
    have hpow21 : (c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ) =
        c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ) := by
      rw [mul_pow, mul_assoc, inv_pow, ← Real.rpow_natCast ell 2, ← Real.rpow_neg hell.le,
        ← Real.rpow_add hell]
      norm_num
    constructor
    · calc affine i * (u i + response i)
          ≤ -((c₀ / 12) * K_aff / 2) * (c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ) := hslope
        _ = -((c₀ / 12) * K_aff / 2) * ((c_cap * ell⁻¹) ^ 2 * ell ^ (-(11 / 2) : ℝ)) := by ring
        _ = -((c₀ / 12) * K_aff / 2) * (c_cap ^ 2 * ell ^ (-(15 / 2) : ℝ)) := by rw [hpow15]
        _ = -(c₀ * K_aff * c_cap ^ 2 / 24) * ell ^ (-(15 / 2) : ℝ) := by ring
    · calc (r ^ 2 * (affine i * (u i + response i)) + 2 * r * dr i * f_end) / r ^ 4
          ≤ -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * (c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ) := hcurr
        _ = -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * ((c_cap * ell⁻¹) ^ 2 * ell ^ (-(17 / 2) : ℝ)) := by ring
        _ = -((c₀ / 12) * K_aff / (4 * R_rad ^ 2)) * (c_cap ^ 2 * ell ^ (-(21 / 2) : ℝ)) := by rw [hpow21]
        _ = -(c₀ * K_aff * c_cap ^ 2 / (48 * R_rad ^ 2)) * ell ^ (-(21 / 2) : ℝ) := by ring

#print axioms typeA_weighted_null_segment_slope
#print axioms typeA_entering_wedge_drift_ode
#print axioms typeA_weyl_subtraction_and_trace_independence
#print axioms typeA_entering_wedge_forcing_dominance
#print axioms typeA_entering_wedge_same_ray_slope_and_current
#print axioms typeA_high_arm_cap_specialization
#print axioms typeA_wedge_alone_no_sign_control
#print axioms typeA_high_arm_and_wedge_master_return

end SixBirdsBH.Singularity
