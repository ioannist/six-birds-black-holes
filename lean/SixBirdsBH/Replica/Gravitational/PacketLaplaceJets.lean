import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# One-Sided Laplace Moment Extraction, Scalar Cauchy Estimates, and Mixed Polarization

Closes the one-sided Laplace moment gap for nonnegative random variables `X ≥ 0`
without assuming any unpaid positive exponential moment:
1. On the negative real segment `(-r, 0)`, `X ≥ 0` implies `Iio 0 ⊆ interior (integrableExpSet X μ)`,
   so Mathlib's `ProbabilityTheory.iteratedDeriv_mgf` identifies `∫ X^n exp(t X) ∂μ` with the `n`-th
   real derivative of `t ↦ (exp (F t)).re`.
2. Letting `t ↑ 0` via monotone convergence (`lintegral_iSup`) proves BOTH `Integrable (X ^ n) μ`
   and `∫ X^n ∂μ = (iteratedDeriv n (Complex.exp ∘ F) 0).re` for EVERY `n : ℕ` (in particular
   orders `1..3` for the Euler return and order `8` for the separate operational family).
3. Derives exact centered moment identities (`∫ (X - c)^n ∂μ = (iteratedDeriv n (fun z => exp(F z - c z)) 0).re`),
   exact cumulant formulas (`mean = (deriv F 0).re`, `Var = (iteratedDeriv 2 F 0).re`,
   `cum_3 = (iteratedDeriv 3 F 0).re`), scalar Cauchy derivative bounds on a fixed smaller circle,
   and exact mixed polarization identities for `Cov(X, Y)` and signed `cum_3(X, Y, Z)` (including
   repeated indices).
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.PacketEuler

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxHeartbeats 1200000

/-! ### Section 1: Real/Complex Iterated Derivative Compatibility -/

private theorem ofReal_mem_ball {r t : ℝ} (ht : |t| < r) :
    (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact ht

private theorem contDiffOn_iteratedDeriv_ball {G : ℂ → ℂ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r)) (n : ℕ) :
    ContDiffOn ℂ ⊤ (iteratedDeriv n G) (Metric.ball 0 r) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hG.contDiffOn Metric.isOpen_ball
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hdiff : DifferentiableOn ℂ (iteratedDeriv n G) (Metric.ball 0 r) := ih.differentiableOn (by simp)
    exact (hdiff.deriv Metric.isOpen_ball).contDiffOn Metric.isOpen_ball

private theorem iteratedDeriv_comp_ofReal_eq {G : ℂ → ℂ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r)) :
    ∀ n : ℕ, ∀ t : ℝ, |t| < r →
      iteratedDeriv n (fun s : ℝ => G (s : ℂ)) t = iteratedDeriv n G (t : ℂ) := by
  intro n
  induction n with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : (fun s : ℝ => iteratedDeriv n (fun u : ℝ => G (u : ℂ)) s) =ᶠ[𝓝 t]
        fun s : ℝ => iteratedDeriv n G (s : ℂ) := by
      filter_upwards [Ioo_mem_nhds (show -r < t by linarith [(abs_lt.mp ht).1])
        (show t < r by linarith [(abs_lt.mp ht).2])] with s hs
      exact ih s (abs_lt.mpr hs)
    rw [heq.deriv_eq]
    have hdiff_n : DifferentiableAt ℂ (iteratedDeriv n G) (t : ℂ) :=
      ((contDiffOn_iteratedDeriv_ball hG n).differentiableOn (by simp) _ (ofReal_mem_ball ht)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (ofReal_mem_ball ht))
    exact (hdiff_n.hasDerivAt.comp_ofReal).deriv

private theorem iteratedDeriv_re_comp_ofReal_eq {G : ℂ → ℂ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r)) :
    ∀ n : ℕ, ∀ t : ℝ, |t| < r →
      iteratedDeriv n (fun s : ℝ => (G (s : ℂ)).re) t = (iteratedDeriv n G (t : ℂ)).re := by
  intro n t ht
  have hcd : ContDiffOn ℂ ⊤ G (Metric.ball 0 r) := hG.contDiffOn Metric.isOpen_ball
  have hcd_R : ContDiffOn ℝ ⊤ (fun s : ℝ => G (s : ℂ)) (Ioo (-r) r) := by
    have h1 : ContDiffOn ℝ ⊤ G (Metric.ball 0 r) := hcd.restrict_scalars ℝ
    have h2 : ContDiffOn ℝ ⊤ (fun s : ℝ => (s : ℂ)) (Ioo (-r) r) :=
      Complex.ofRealCLM.contDiff.contDiffOn
    exact h1.comp h2 fun s hs => ofReal_mem_ball (abs_lt.mpr hs)
  have hcd_at : ContDiffAt ℝ n (fun s : ℝ => G (s : ℂ)) t :=
    (hcd_R.contDiffAt (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)).of_le (by simp)
  have hre : iteratedDeriv n (Complex.reCLM ∘ fun s : ℝ => G (s : ℂ)) t =
      Complex.reCLM (iteratedDeriv n (fun s : ℝ => G (s : ℂ)) t) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
    rw [Complex.reCLM.iteratedFDeriv_comp_left hcd_at (i := n) le_rfl]
    rfl
  simpa [Complex.reCLM_apply, Function.comp_def, iteratedDeriv_comp_ofReal_eq hG n t ht] using hre

private theorem continuousAt_iteratedDeriv_re {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r)) (n : ℕ) :
    ContinuousAt (fun s : ℝ => iteratedDeriv n (fun u : ℝ => (G (u : ℂ)).re) s) 0 := by
  have hcd_n := contDiffOn_iteratedDeriv_ball hG n
  have hcont_c : ContinuousAt (fun s : ℝ => (iteratedDeriv n G (s : ℂ)).re) 0 := by
    have h1 : ContinuousAt (iteratedDeriv n G) ((0 : ℝ) : ℂ) := by
      simpa using (hcd_n.continuousOn _ (Metric.mem_ball_self hr)).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    exact Complex.continuous_re.continuousAt.comp (h1.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
  refine hcont_c.congr ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with s hs
  exact (iteratedDeriv_re_comp_ofReal_eq hG n s (abs_lt.mpr hs)).symm

private theorem deriv_im_zero_of_real_on_neg {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hF_im : ∀ t : ℝ, t ∈ Ioo (-r) 0 → (F (t : ℂ)).im = 0) :
    ∀ n : ℕ, (iteratedDeriv n F 0).im = 0 := by
  intro n
  have hcd : ContDiffOn ℂ ⊤ F (Metric.ball 0 r) := hF.contDiffOn Metric.isOpen_ball
  have hcd_n := contDiffOn_iteratedDeriv_ball hF n
  have hcont_im : ContinuousAt (fun s : ℝ => (iteratedDeriv n F (s : ℂ)).im) 0 := by
    have h1 : ContinuousAt (iteratedDeriv n F) ((0 : ℝ) : ℂ) := by
      simpa using (hcd_n.continuousOn _ (Metric.mem_ball_self hr)).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    exact Complex.continuous_im.continuousAt.comp (h1.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
  have hzero_neg : ∀ t : ℝ, t ∈ Ioo (-r) 0 → (iteratedDeriv n F (t : ℂ)).im = 0 := fun t ht => by
    have hcd_R : ContDiffOn ℝ ⊤ (fun s : ℝ => F (s : ℂ)) (Ioo (-r) r) :=
      (hcd.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
        fun s hs => ofReal_mem_ball (abs_lt.mpr hs)
    have ht_abs : |t| < r := abs_lt.mpr ⟨ht.1, ht.2.trans hr⟩
    have hcd_at : ContDiffAt ℝ n (fun s : ℝ => F (s : ℂ)) t :=
      (hcd_R.contDiffAt (Ioo_mem_nhds (abs_lt.mp ht_abs).1 (abs_lt.mp ht_abs).2)).of_le (by simp)
    have him : iteratedDeriv n (Complex.imCLM ∘ fun s : ℝ => F (s : ℂ)) t =
        Complex.imCLM (iteratedDeriv n (fun s : ℝ => F (s : ℂ)) t) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      rw [Complex.imCLM.iteratedFDeriv_comp_left hcd_at (i := n) le_rfl]
      rfl
    have hcongr : (fun s : ℝ => (F (s : ℂ)).im) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hF_im s hs
    have h0 : iteratedDeriv n (fun s : ℝ => (F (s : ℂ)).im) t = 0 := by
      rw [hcongr.iteratedDeriv_eq]; simp
    have h2 : (iteratedDeriv n (fun s : ℝ => F (s : ℂ)) t).im = 0 := by
      simpa [Complex.imCLM_apply, Function.comp_def] using him.symm.trans h0
    rwa [iteratedDeriv_comp_ofReal_eq hF n t ht_abs] at h2
  have hseq : Tendsto (fun m : ℕ => -(r / ((m : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => r / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul r
    simpa using h2.neg
  have hlim : Tendsto (fun m : ℕ => (iteratedDeriv n F ((-(r / ((m : ℝ) + 2)) : ℝ) : ℂ)).im) atTop
      (𝓝 ((iteratedDeriv n F 0).im)) := by
    simpa only [Function.comp_apply] using hcont_im.tendsto.comp hseq
  have hconst : ∀ m : ℕ, (iteratedDeriv n F ((-(r / ((m : ℝ) + 2)) : ℝ) : ℂ)).im = 0 := fun m => by
    apply hzero_neg
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    constructor
    · have : r / ((m : ℝ) + 2) < r := div_lt_self hr hm
      linarith
    · exact neg_lt_zero.mpr (div_pos hr (by positivity))
  simp_rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Section 2: One-Sided Laplace Moment Extraction Through All Orders -/

/-- **One-Sided Laplace Moment Extraction (All Orders `n : ℕ`, Including `n = 1..8`).**
For any nonnegative measurable random variable `X ≥ 0` on a probability space `(Ω, μ)` whose
negative-real Laplace transform `t ↦ ∫ exp(t X) ∂μ` agrees on `(-r, 0)` with `exp(F t)` for a
function `F` holomorphic on `Metric.ball 0 r` with `F 0 = 0`, EVERY polynomial moment `X ^ n` is
integrable and equals `(iteratedDeriv n (Complex.exp ∘ F) 0).re`. No positive exponential moment
is assumed. -/
theorem one_sided_laplace_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hF_laplace : ∀ t : ℝ, t ∈ Ioo (-r) 0 →
      (Complex.exp (F (t : ℂ))).re = ∫ ω, Real.exp (t * X ω) ∂μ) (n : ℕ) :
    Integrable (fun ω => X ω ^ n) μ ∧
      (∫ ω, X ω ^ n ∂μ) = (iteratedDeriv n (Complex.exp ∘ F) 0).re := by
  have hG : DifferentiableOn ℂ (Complex.exp ∘ F) (Metric.ball 0 r) :=
    Complex.differentiable_exp.differentiableOn.comp hF (mapsTo_univ _ _)
  -- Step 1: `Iio 0 ⊆ interior (integrableExpSet X μ)` because `X ≥ 0` implies `0 ≤ exp(t X) ≤ 1` for `t < 0`
  have hIio_sub : Iio (0 : ℝ) ⊆ ProbabilityTheory.integrableExpSet X μ := fun t ht => by
    change Integrable (fun ω => Real.exp (t * X ω)) μ
    refine Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas)).aestronglyMeasurable
      1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) (hX_nn ω))
  have hIio_int : Iio (0 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet X μ) :=
    isOpen_Iio.subset_interior_iff.mpr hIio_sub
  -- Step 2: For every `t ∈ Ioo (-r) 0`, `∫ X^n exp(t X) = iteratedDeriv n (fun s => (exp (F s)).re) t`
  have hmgf_eq : ∀ t : ℝ, t ∈ Ioo (-r) 0 →
      (∫ ω, X ω ^ n * Real.exp (t * X ω) ∂μ) =
        iteratedDeriv n (fun s : ℝ => (Complex.exp (F (s : ℂ))).re) t := fun t ht => by
    have h1 := (ProbabilityTheory.iteratedDeriv_mgf (hIio_int ht.2) n).symm
    have hev : ProbabilityTheory.mgf X μ =ᶠ[𝓝 t] fun s : ℝ => (Complex.exp (F (s : ℂ))).re := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (hF_laplace s hs).symm
    rw [hev.iteratedDeriv_eq] at h1
    exact h1
  -- Step 3: Take `t_m = -(r / (m + 2)) ↑ 0` and apply monotone convergence (`lintegral_iSup`)
  let tSeq : ℕ → ℝ := fun m => -(r / ((m : ℝ) + 2))
  have htSeq_mem : ∀ m : ℕ, tSeq m ∈ Ioo (-r) 0 := fun m => by
    dsimp only [tSeq]
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by linarith [div_lt_self hr hm], neg_lt_zero.mpr (div_pos hr (by positivity))⟩
  have htSeq_mono : Monotone tSeq := fun a b hab => by
    dsimp only [tSeq]
    have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by gcongr
    have hdiv : r / ((b : ℝ) + 2) ≤ r / ((a : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr.le (by positivity) hle
    linarith
  have htSeq_lim : Tendsto tSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => r / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul r
    simpa [tSeq] using h2.neg
  -- Integrability of `X^n * exp(t_m X)` for each `m`
  have hint_m : ∀ m : ℕ, Integrable (fun ω => X ω ^ n * Real.exp (tSeq m * X ω)) μ := fun m => by
    set c : ℝ := -tSeq m
    have hc : 0 < c := neg_pos.mpr (htSeq_mem m).2
    -- `x^n exp(-c x) ≤ (n / c)^n` (actually `x^n ≤ n! / c^n * exp(c x)` via `Real.pow_div_factorial_le_exp`)
    have hbd : ∀ ω, ‖X ω ^ n * Real.exp (tSeq m * X ω)‖ ≤ (n.factorial : ℝ) / c ^ n := fun ω => by
      have hnn : 0 ≤ X ω ^ n * Real.exp (tSeq m * X ω) :=
        mul_nonneg (pow_nonneg (hX_nn ω) n) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hcx_nn : 0 ≤ c * X ω := mul_nonneg hc.le (hX_nn ω)
      have hexp := Real.pow_div_factorial_le_exp (c * X ω) hcx_nn n
      have hmul : c ^ n * X ω ^ n ≤ (n.factorial : ℝ) * Real.exp (c * X ω) := by
        rw [← mul_pow]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp hexp
        linarith
      have hcancel : Real.exp (c * X ω) * Real.exp (tSeq m * X ω) = 1 := by
        rw [← Real.exp_add]
        have : c * X ω + tSeq m * X ω = 0 := by dsimp only [c]; ring
        rw [this, Real.exp_zero]
      rw [le_div_iff₀ (pow_pos hc n)]
      calc X ω ^ n * Real.exp (tSeq m * X ω) * c ^ n
          = (c ^ n * X ω ^ n) * Real.exp (tSeq m * X ω) := by ring
        _ ≤ ((n.factorial : ℝ) * Real.exp (c * X ω)) * Real.exp (tSeq m * X ω) :=
            mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (n.factorial : ℝ) * (Real.exp (c * X ω) * Real.exp (tSeq m * X ω)) := by ring
        _ = (n.factorial : ℝ) := by rw [hcancel, mul_one]
    exact Integrable.of_bound
      ((hX_meas.pow_const n).mul (Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas))).aestronglyMeasurable
      ((n.factorial : ℝ) / c ^ n) (ae_of_all _ hbd)
  -- Pointwise supremum `⨆ m, ofReal (X ω ^ n * exp(t_m X ω)) = ofReal (X ω ^ n)`
  have hsup_pt : ∀ ω, (⨆ m : ℕ, ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω))) =
      ENNReal.ofReal (X ω ^ n) := fun ω => by
    have hmono_ω : Monotone (fun m : ℕ => ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω))) :=
      fun a b hab => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (htSeq_mono hab) (hX_nn ω)))
        (pow_nonneg (hX_nn ω) n))
    have htend_ω : Tendsto (fun m : ℕ => ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω)))
        atTop (𝓝 (ENNReal.ofReal (X ω ^ n))) := by
      have h1 : Tendsto (fun m : ℕ => X ω ^ n * Real.exp (tSeq m * X ω)) atTop (𝓝 (X ω ^ n)) := by
        have htX : Tendsto (fun m : ℕ => tSeq m * X ω) atTop (𝓝 0) := by
          have := htSeq_lim.mul_const (X ω)
          rwa [zero_mul] at this
        simpa [Real.exp_zero, mul_one] using
          tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp htX)
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_ω) htend_ω
  -- Monotone convergence of `lintegral`
  have hlint : ∫⁻ ω, ENNReal.ofReal (X ω ^ n) ∂μ =
      ENNReal.ofReal ((iteratedDeriv n (Complex.exp ∘ F) 0).re) := by
    have hmono_fn : Monotone (fun m : ℕ => fun ω => ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω))) :=
      fun a b hab ω => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (htSeq_mono hab) (hX_nn ω)))
        (pow_nonneg (hX_nn ω) n))
    have hmeas_fn : ∀ m, Measurable (fun ω => ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω))) := fun m =>
      ENNReal.measurable_ofReal.comp ((hX_meas.pow_const n).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hX_meas)))
    have hstep1 : ∫⁻ ω, ENNReal.ofReal (X ω ^ n) ∂μ =
        ⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω)) ∂μ := by
      rw [← lintegral_iSup hmeas_fn hmono_fn]
      exact lintegral_congr fun ω => (hsup_pt ω).symm
    have hstep2 : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (X ω ^ n * Real.exp (tSeq m * X ω)) ∂μ =
        ENNReal.ofReal (iteratedDeriv n (fun s : ℝ => (Complex.exp (F (s : ℂ))).re) (tSeq m)) := fun m => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_m m)
        (ae_of_all _ fun ω => mul_nonneg (pow_nonneg (hX_nn ω) n) (Real.exp_pos _).le)]
      rw [hmgf_eq (tSeq m) (htSeq_mem m)]
    have hmono_int : Monotone (fun m : ℕ =>
        ENNReal.ofReal (iteratedDeriv n (fun s : ℝ => (Complex.exp (F (s : ℂ))).re) (tSeq m))) := by
      intro a b hab
      dsimp only
      rw [← hstep2 a, ← hstep2 b]
      exact lintegral_mono (hmono_fn hab)
    have htend_int : Tendsto (fun m : ℕ =>
        ENNReal.ofReal (iteratedDeriv n (fun s : ℝ => (Complex.exp (F (s : ℂ))).re) (tSeq m)))
        atTop (𝓝 (ENNReal.ofReal ((iteratedDeriv n (Complex.exp ∘ F) 0).re))) := by
      have hc := (continuousAt_iteratedDeriv_re hr hG n).tendsto.comp htSeq_lim
      rw [iteratedDeriv_re_comp_ofReal_eq hG n 0 (by simpa using hr)] at hc
      exact (ENNReal.continuous_ofReal.tendsto _).comp (by simpa using hc)
    rw [hstep1]
    simp_rw [hstep2]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) htend_int
  have hval_nn : 0 ≤ (iteratedDeriv n (Complex.exp ∘ F) 0).re := by
    have h1 : ∀ m : ℕ, 0 ≤ iteratedDeriv n (fun s : ℝ => (Complex.exp (F (s : ℂ))).re) (tSeq m) := fun m => by
      rw [← hmgf_eq (tSeq m) (htSeq_mem m)]
      exact integral_nonneg fun ω => mul_nonneg (pow_nonneg (hX_nn ω) n) (Real.exp_pos _).le
    have hc := (continuousAt_iteratedDeriv_re hr hG n).tendsto.comp htSeq_lim
    rw [iteratedDeriv_re_comp_ofReal_eq hG n 0 (by simpa using hr)] at hc
    exact ge_of_tendsto (by simpa using hc) (Eventually.of_forall h1)
  have hint_Xn : Integrable (fun ω => X ω ^ n) μ := by
    refine ⟨(hX_meas.pow_const n).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ω, ‖X ω ^ n‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (X ω ^ n) ∂μ :=
      lintegral_congr fun ω => by
        rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (pow_nonneg (hX_nn ω) n)]
    rw [heq, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_Xn, ?_⟩
  have hback := ofReal_integral_eq_lintegral_ofReal hint_Xn (ae_of_all _ fun ω => pow_nonneg (hX_nn ω) n)
  rw [hlint] at hback
  have hto := congrArg ENNReal.toReal hback
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun ω => pow_nonneg (hX_nn ω) n),
    ENNReal.toReal_ofReal hval_nn] at hto

/-! ### Section 3: Centered Moments and Cumulants at Zero -/

private theorem iteratedDeriv_exp_const_mul (c : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ => Complex.exp (c * w)) z = c ^ n * Complex.exp (c * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w : ℂ => Complex.exp (c * w)) =
        fun w => c ^ n * Complex.exp (c * w) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun w : ℂ => c ^ n * Complex.exp (c * w))
        (c ^ n * (Complex.exp (c * z) * c)) z :=
      ((Complex.hasDerivAt_exp (c * z)).comp z ((hasDerivAt_id z).const_mul c) |>.const_mul (c ^ n)).congr_deriv (by ring)
    rw [hd.deriv]; ring

/-- **Centered Moment Identity (All Orders `n : ℕ`, Including `n = 8` for Operational Budgets):**
For any `c : ℝ` and `n : ℕ`, `∫ (X - c)^n ∂μ = (iteratedDeriv n (fun z => exp(F z - c z)) 0).re`. -/
theorem one_sided_laplace_centered_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hF_laplace : ∀ t : ℝ, t ∈ Ioo (-r) 0 →
      (Complex.exp (F (t : ℂ))).re = ∫ ω, Real.exp (t * X ω) ∂μ) (c : ℝ) (n : ℕ) :
    Integrable (fun ω => (X ω - c) ^ n) μ ∧
      (∫ ω, (X ω - c) ^ n ∂μ) =
        (iteratedDeriv n (fun z : ℂ => Complex.exp (F z - (c : ℂ) * z)) 0).re := by
  have hmoms : ∀ k : ℕ, Integrable (fun ω => X ω ^ k) μ ∧
      (∫ ω, X ω ^ k ∂μ) = (iteratedDeriv k (Complex.exp ∘ F) 0).re :=
    fun k => one_sided_laplace_moments hX_meas hX_nn hr hF hF_laplace k
  have hbin : ∀ ω, (X ω - c) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (-c) ^ (n - k)) * X ω ^ k := fun ω => by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hint : Integrable (fun ω => (X ω - c) ^ n) μ := by
    simp_rw [hbin]
    exact integrable_finset_sum _ fun k _ => (hmoms k).1.const_mul _
  refine ⟨hint, ?_⟩
  simp_rw [hbin]
  rw [integral_finset_sum _ fun k _ => (hmoms k).1.const_mul _]
  have hG1 : ContDiffAt ℂ n (Complex.exp ∘ F) 0 :=
    ((Complex.differentiable_exp.differentiableOn.comp hF (mapsTo_univ _ _)).contDiffOn
      Metric.isOpen_ball |>.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).of_le le_top
  have hG2 : ContDiffAt ℂ n (fun z : ℂ => Complex.exp (-(c : ℂ) * z)) 0 :=
    ((Complex.differentiable_exp.comp (differentiable_id.const_mul (-(c : ℂ)))).contDiff.contDiffAt).of_le le_top
  have hmul_eq : (fun z : ℂ => Complex.exp (F z - (c : ℂ) * z)) =
      (Complex.exp ∘ F) * (fun z : ℂ => Complex.exp (-(c : ℂ) * z)) := by
    funext z; simp only [Pi.mul_apply, Function.comp_apply, ← Complex.exp_add]; congr 1; ring
  rw [hmul_eq, iteratedDeriv_mul hG1 hG2]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (hmoms k).2, iteratedDeriv_exp_const_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  have hcast : ((n.choose k : ℂ) * iteratedDeriv k (Complex.exp ∘ F) 0 * (-(c : ℂ)) ^ (n - k)).re =
      (n.choose k : ℝ) * (-c) ^ (n - k) * (iteratedDeriv k (Complex.exp ∘ F) 0).re := by
    rw [show (n.choose k : ℂ) * iteratedDeriv k (Complex.exp ∘ F) 0 * (-(c : ℂ)) ^ (n - k) =
        (((n.choose k : ℝ) * (-c) ^ (n - k) : ℝ) : ℂ) * iteratedDeriv k (Complex.exp ∘ F) 0 by
      push_cast; ring]
    exact Complex.re_ofReal_mul _ _
  exact hcast.symm

/-- Exact first, second, and third cumulant identities at zero for a one-sided Laplace CGF `F`. -/
theorem one_sided_laplace_cumulants {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hF0 : F 0 = 0)
    (hF_im : ∀ t : ℝ, t ∈ Ioo (-r) 0 → (F (t : ℂ)).im = 0)
    (hF_laplace : ∀ t : ℝ, t ∈ Ioo (-r) 0 →
      (Complex.exp (F (t : ℂ))).re = ∫ ω, Real.exp (t * X ω) ∂μ) :
    let m := ∫ ω, X ω ∂μ
    m = (deriv F 0).re ∧
      (∫ ω, (X ω - m) ^ 2 ∂μ) = (iteratedDeriv 2 F 0).re ∧
      (∫ ω, (X ω - m) ^ 3 ∂μ) = (iteratedDeriv 3 F 0).re := by
  intro m
  have h1 := one_sided_laplace_moments hX_meas hX_nn hr hF hF_laplace 1
  have hF_at : DifferentiableAt ℂ F 0 :=
    (hF 0 (Metric.mem_ball_self hr)).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hm_eq : m = (deriv F 0).re := by
    have hm1 : m = (iteratedDeriv 1 (Complex.exp ∘ F) 0).re := by
      simpa [m, pow_one] using h1.2
    rw [hm1, iteratedDeriv_one]
    have hd : HasDerivAt (Complex.exp ∘ F) (Complex.exp (F 0) * deriv F 0) 0 :=
      (Complex.hasDerivAt_exp (F 0)).comp 0 hF_at.hasDerivAt
    rw [hd.deriv, hF0, Complex.exp_zero, one_mul]
  -- Let `H(z) = F z - m * z`; since `F'(0)` is real, `H 0 = 0` and `deriv H 0 = 0`
  let H : ℂ → ℂ := fun z => F z - (m : ℂ) * z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 r) :=
    hF.sub (differentiableOn_id.const_mul (m : ℂ))
  have hH0 : H 0 = 0 := by simp [H, hF0]
  have hdF_im : (deriv F 0).im = 0 := by
    have := deriv_im_zero_of_real_on_neg hr hF hF_im 1
    rwa [iteratedDeriv_one] at this
  have hdF_eq : deriv F 0 = (m : ℂ) := by
    apply Complex.ext
    · simp [hm_eq]
    · simp [hdF_im]
  have hdH_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, deriv H z = deriv F z - (m : ℂ) := fun z hz => by
    have hFz := (hF z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have h := hFz.hasDerivAt.sub ((hasDerivAt_id z).const_mul (m : ℂ))
    simpa [H] using h.deriv
  have hdH0 : deriv H 0 = 0 := by
    rw [hdH_eq 0 (Metric.mem_ball_self hr), hdF_eq, sub_self]
  have hddH_eq : ∀ z ∈ Metric.ball (0 : ℂ) r, iteratedDeriv 2 H z = iteratedDeriv 2 F z := fun z hz => by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    have hev : deriv H =ᶠ[𝓝 z] fun w => deriv F w - (m : ℂ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hdH_eq w hw
    rw [hev.deriv_eq, deriv_sub_const]
  have hdddH_eq : iteratedDeriv 3 H 0 = iteratedDeriv 3 F 0 := by
    have h1 : iteratedDeriv 3 H 0 = deriv (iteratedDeriv 2 H) 0 := congrFun iteratedDeriv_succ 0
    have h2 : iteratedDeriv 3 F 0 = deriv (iteratedDeriv 2 F) 0 := congrFun iteratedDeriv_succ 0
    rw [h1, h2]
    have hev : iteratedDeriv 2 H =ᶠ[𝓝 (0 : ℂ)] iteratedDeriv 2 F := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
      exact hddH_eq w hw
    exact hev.deriv_eq
  -- Compute `iteratedDeriv 1, 2, 3 (exp ∘ H)` on `ball 0 r`
  have hd1_expH : ∀ z ∈ Metric.ball (0 : ℂ) r,
      deriv (Complex.exp ∘ H) z = Complex.exp (H z) * deriv H z := fun z hz => by
    have hHz := (hH_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    exact ((Complex.hasDerivAt_exp (H z)).comp z hHz.hasDerivAt).deriv
  have hd2_expH : ∀ z ∈ Metric.ball (0 : ℂ) r,
      iteratedDeriv 2 (Complex.exp ∘ H) z =
        Complex.exp (H z) * (iteratedDeriv 2 H z + (deriv H z) ^ 2) := fun z hz => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (Complex.exp ∘ H) =ᶠ[𝓝 z] fun w => Complex.exp (H w) * deriv H w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hd1_expH w hw
    rw [hev.deriv_eq]
    have hHz := (hH_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hdHz : DifferentiableAt ℂ (deriv H) z := by
      have hcd1 := contDiffOn_iteratedDeriv_ball hH_diff 1
      rw [iteratedDeriv_one] at hcd1
      exact (hcd1.differentiableOn (by simp) z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have h1 : HasDerivAt (fun w => Complex.exp (H w)) (Complex.exp (H z) * deriv H z) z :=
      (Complex.hasDerivAt_exp (H z)).comp z hHz.hasDerivAt
    have h2 : HasDerivAt (deriv H) (iteratedDeriv 2 H z) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdHz.hasDerivAt
    have hmul_d : HasDerivAt (fun w => Complex.exp (H w) * deriv H w)
        ((Complex.exp (H z) * deriv H z) * deriv H z + Complex.exp (H z) * iteratedDeriv 2 H z) z :=
      h1.mul h2
    rw [hmul_d.deriv]; ring
  have hd3_expH : iteratedDeriv 3 (Complex.exp ∘ H) 0 = iteratedDeriv 3 H 0 := by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 2 (Complex.exp ∘ H) =ᶠ[𝓝 (0 : ℂ)]
        fun w => Complex.exp (H w) * (iteratedDeriv 2 H w + (deriv H w) ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
      exact hd2_expH w hw
    rw [hev.deriv_eq]
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
    have hH0_d := (hH_diff 0 h0).differentiableAt (Metric.isOpen_ball.mem_nhds h0)
    have hdH0_d : DifferentiableAt ℂ (deriv H) 0 := by
      have hcd1 := contDiffOn_iteratedDeriv_ball hH_diff 1
      rw [iteratedDeriv_one] at hcd1
      exact (hcd1.differentiableOn (by simp) 0 h0).differentiableAt (Metric.isOpen_ball.mem_nhds h0)
    have hddH0_d : DifferentiableAt ℂ (iteratedDeriv 2 H) 0 :=
      ((contDiffOn_iteratedDeriv_ball hH_diff 2).differentiableOn (by simp) 0 h0).differentiableAt
        (Metric.isOpen_ball.mem_nhds h0)
    have ha : HasDerivAt (fun w => Complex.exp (H w)) (Complex.exp (H 0) * deriv H 0) 0 :=
      (Complex.hasDerivAt_exp (H 0)).comp 0 hH0_d.hasDerivAt
    have hb1 : HasDerivAt (iteratedDeriv 2 H) (iteratedDeriv 3 H 0) 0 := by
      rw [show iteratedDeriv 3 H 0 = deriv (iteratedDeriv 2 H) 0 from congrFun iteratedDeriv_succ 0]
      exact hddH0_d.hasDerivAt
    have hb2 : HasDerivAt (fun w => (deriv H w) ^ 2) (2 * deriv H 0 * iteratedDeriv 2 H 0) 0 := by
      have hsq := hdH0_d.hasDerivAt.pow 2
      have hd2 : deriv (deriv H) 0 = iteratedDeriv 2 H 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
      convert hsq using 1; rw [hd2]; ring
    have hmul_d : HasDerivAt (fun w => Complex.exp (H w) * (iteratedDeriv 2 H w + (deriv H w) ^ 2))
        ((Complex.exp (H 0) * deriv H 0) * (iteratedDeriv 2 H 0 + (deriv H 0) ^ 2) +
          Complex.exp (H 0) * (iteratedDeriv 3 H 0 + 2 * deriv H 0 * iteratedDeriv 2 H 0)) 0 :=
      ha.mul (hb1.add hb2)
    rw [hmul_d.deriv, hH0, Complex.exp_zero, hdH0]
    ring
  have hc2 := (one_sided_laplace_centered_moment hX_meas hX_nn hr hF hF_laplace m 2).2
  have hc3 := (one_sided_laplace_centered_moment hX_meas hX_nn hr hF hF_laplace m 3).2
  refine ⟨hm_eq, ?_, ?_⟩
  · change (∫ ω, (X ω - m) ^ 2 ∂μ) = (iteratedDeriv 2 F 0).re
    rw [hc2]
    change (iteratedDeriv 2 (Complex.exp ∘ H) 0).re = (iteratedDeriv 2 F 0).re
    rw [hd2_expH 0 (Metric.mem_ball_self hr), hH0, Complex.exp_zero, hdH0, hddH_eq 0 (Metric.mem_ball_self hr)]
    simp
  · change (∫ ω, (X ω - m) ^ 3 ∂μ) = (iteratedDeriv 3 F 0).re
    rw [hc3]
    change (iteratedDeriv 3 (Complex.exp ∘ H) 0).re = (iteratedDeriv 3 F 0).re
    rw [hd3_expH, hdddH_eq]

/-! ### Section 4: Scalar Cauchy Derivative Estimates -/

/-- Scalar Cauchy derivative estimate at `0`: if `H` is holomorphic on `Metric.ball 0 R`
with `0 < r < R` and `‖H z‖ ≤ B` on `Metric.sphere 0 r`, then
`‖iteratedDeriv n H 0‖ ≤ n! * B / r ^ n`. -/
theorem cauchy_iteratedDeriv_zero_le {H : ℂ → ℂ} {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hH : DifferentiableOn ℂ H (Metric.ball 0 R))
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖H z‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n H 0‖ ≤ (n.factorial : ℝ) * B / r ^ n := by
  have hDiff : DiffContOnCl ℂ H (Metric.ball 0 r) :=
    (hH.mono (Metric.closedBall_subset_ball hrR)).diffContOnCl_ball Subset.rfl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDiff hB
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

/-! ### Section 5: Mixed Polarization for Covariance and Signed Third Cumulants -/

/-- Exact polarization identity for bivariate covariance:
`Cov(X, Y) = (Var(X + Y) - Var(X) - Var(Y)) / 2`. Covers both `X = Y` and `X ≠ Y`. -/
theorem cov_eq_polarize {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX1 : Integrable X μ) (hY1 : Integrable Y μ)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) (hY2 : Integrable (fun ω => Y ω ^ 2) μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    let mX := ∫ ω, X ω ∂μ
    let mY := ∫ ω, Y ω ∂μ
    (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ) =
      ((∫ ω, ((X ω + Y ω) - ∫ z, (X z + Y z) ∂μ) ^ 2 ∂μ) -
        (∫ ω, (X ω - mX) ^ 2 ∂μ) -
        (∫ ω, (Y ω - mY) ^ 2 ∂μ)) / 2 := by
  intro mX mY
  have hmXY : (∫ z, (X z + Y z) ∂μ) = mX + mY := integral_add hX1 hY1
  have h1 : Integrable (fun ω => (X ω - mX) ^ 2) μ := by
    have : (fun ω => (X ω - mX) ^ 2) = fun ω => X ω ^ 2 - 2 * mX * X ω + mX ^ 2 := by funext ω; ring
    rw [this]; exact (hX2.sub (hX1.const_mul _)).add (integrable_const _)
  have h2 : Integrable (fun ω => (Y ω - mY) ^ 2) μ := by
    have : (fun ω => (Y ω - mY) ^ 2) = fun ω => Y ω ^ 2 - 2 * mY * Y ω + mY ^ 2 := by funext ω; ring
    rw [this]; exact (hY2.sub (hY1.const_mul _)).add (integrable_const _)
  have h3 : Integrable (fun ω => (X ω - mX) * (Y ω - mY)) μ := by
    have : (fun ω => (X ω - mX) * (Y ω - mY)) = fun ω => X ω * Y ω - mY * X ω - mX * Y ω + mX * mY := by
      funext ω; ring
    rw [this]; exact ((hXY.sub (hX1.const_mul _)).sub (hY1.const_mul _)).add (integrable_const _)
  have hpt : ∀ ω, ((X ω + Y ω) - (mX + mY)) ^ 2 =
      (X ω - mX) ^ 2 + (Y ω - mY) ^ 2 + 2 * ((X ω - mX) * (Y ω - mY)) := fun ω => by ring
  have h12 : Integrable (fun ω => (X ω - mX) ^ 2 + (Y ω - mY) ^ 2) μ := h1.add h2
  have h3_2 : Integrable (fun ω => 2 * ((X ω - mX) * (Y ω - mY))) μ := h3.const_mul 2
  have hint_eq : (∫ ω, ((X ω + Y ω) - (mX + mY)) ^ 2 ∂μ) =
      (∫ ω, (X ω - mX) ^ 2 ∂μ) + (∫ ω, (Y ω - mY) ^ 2 ∂μ) +
        2 * (∫ ω, (X ω - mX) * (Y ω - mY) ∂μ) := by
    simp_rw [hpt]
    rw [integral_add h12 h3_2, integral_add h1 h2, integral_const_mul]
  rw [hmXY, hint_eq]
  ring

/-- Exact polarization identity for the **signed** mixed third central moment (cumulant):
`6 E[X̃ Ỹ Z̃] = E[(X̃+Ỹ+Z̃)³] - E[(X̃+Ỹ)³] - E[(X̃+Z̃)³] - E[(Ỹ+Z̃)³] + E[X̃³] + E[Ỹ³] + E[Z̃³]`.
Covers all index combinations including repeated indices (`X = Y = Z` and `X = Y ≠ Z`). -/
theorem cum3_eq_polarize {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y Z : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hZ : Integrable Z μ)
    (hX3 : Integrable (fun ω => (X ω - ∫ z, X z ∂μ) ^ 3) μ)
    (hY3 : Integrable (fun ω => (Y ω - ∫ z, Y z ∂μ) ^ 3) μ)
    (hZ3 : Integrable (fun ω => (Z ω - ∫ z, Z z ∂μ) ^ 3) μ)
    (hXY3 : Integrable (fun ω => ((X ω + Y ω) - ∫ z, (X z + Y z) ∂μ) ^ 3) μ)
    (hXZ3 : Integrable (fun ω => ((X ω + Z ω) - ∫ z, (X z + Z z) ∂μ) ^ 3) μ)
    (hYZ3 : Integrable (fun ω => ((Y ω + Z ω) - ∫ z, (Y z + Z z) ∂μ) ^ 3) μ)
    (hXYZ3 : Integrable (fun ω => ((X ω + Y ω + Z ω) - ∫ z, (X z + Y z + Z z) ∂μ) ^ 3) μ) :
    let mX := ∫ ω, X ω ∂μ
    let mY := ∫ ω, Y ω ∂μ
    let mZ := ∫ ω, Z ω ∂μ
    (∫ ω, (X ω - mX) * (Y ω - mY) * (Z ω - mZ) ∂μ) =
      ((∫ ω, ((X ω + Y ω + Z ω) - ∫ z, (X z + Y z + Z z) ∂μ) ^ 3 ∂μ) -
        (∫ ω, ((X ω + Y ω) - ∫ z, (X z + Y z) ∂μ) ^ 3 ∂μ) -
        (∫ ω, ((X ω + Z ω) - ∫ z, (X z + Z z) ∂μ) ^ 3 ∂μ) -
        (∫ ω, ((Y ω + Z ω) - ∫ z, (Y z + Z z) ∂μ) ^ 3 ∂μ) +
        (∫ ω, (X ω - mX) ^ 3 ∂μ) +
        (∫ ω, (Y ω - mY) ^ 3 ∂μ) +
        (∫ ω, (Z ω - mZ) ^ 3 ∂μ)) / 6 := by
  intro mX mY mZ
  have hmXY : (∫ z, (X z + Y z) ∂μ) = mX + mY := integral_add hX hY
  have hmXZ : (∫ z, (X z + Z z) ∂μ) = mX + mZ := integral_add hX hZ
  have hmYZ : (∫ z, (Y z + Z z) ∂μ) = mY + mZ := integral_add hY hZ
  have hmXYZ : (∫ z, (X z + Y z + Z z) ∂μ) = mX + mY + mZ := by
    have hXY : Integrable (fun z => X z + Y z) μ := hX.add hY
    rw [integral_add hXY hZ, integral_add hX hY]
  have hpt : ∀ ω, (X ω - mX) * (Y ω - mY) * (Z ω - mZ) =
      ((((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3 -
        ((X ω + Y ω) - (mX + mY)) ^ 3 -
        ((X ω + Z ω) - (mX + mZ)) ^ 3 -
        ((Y ω + Z ω) - (mY + mZ)) ^ 3 +
        (X ω - mX) ^ 3 + (Y ω - mY) ^ 3 + (Z ω - mZ) ^ 3) / 6) := fun ω => by ring
  have hA1 : Integrable (fun ω => ((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3) μ := by simpa only [← hmXYZ] using hXYZ3
  have hA2 : Integrable (fun ω => ((X ω + Y ω) - (mX + mY)) ^ 3) μ := by simpa only [← hmXY] using hXY3
  have hA3 : Integrable (fun ω => ((X ω + Z ω) - (mX + mZ)) ^ 3) μ := by simpa only [← hmXZ] using hXZ3
  have hA4 : Integrable (fun ω => ((Y ω + Z ω) - (mY + mZ)) ^ 3) μ := by simpa only [← hmYZ] using hYZ3
  have hS1 : Integrable (fun ω => ((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3 - ((X ω + Y ω) - (mX + mY)) ^ 3) μ := hA1.sub hA2
  have hS2 : Integrable (fun ω => ((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3 - ((X ω + Y ω) - (mX + mY)) ^ 3 -
      ((X ω + Z ω) - (mX + mZ)) ^ 3) μ := hS1.sub hA3
  have hS3 : Integrable (fun ω => ((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3 - ((X ω + Y ω) - (mX + mY)) ^ 3 -
      ((X ω + Z ω) - (mX + mZ)) ^ 3 - ((Y ω + Z ω) - (mY + mZ)) ^ 3) μ := hS2.sub hA4
  have hS4 : Integrable (fun ω => ((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3 - ((X ω + Y ω) - (mX + mY)) ^ 3 -
      ((X ω + Z ω) - (mX + mZ)) ^ 3 - ((Y ω + Z ω) - (mY + mZ)) ^ 3 + (X ω - mX) ^ 3) μ := hS3.add hX3
  have hS5 : Integrable (fun ω => ((X ω + Y ω + Z ω) - (mX + mY + mZ)) ^ 3 - ((X ω + Y ω) - (mX + mY)) ^ 3 -
      ((X ω + Z ω) - (mX + mZ)) ^ 3 - ((Y ω + Z ω) - (mY + mZ)) ^ 3 + (X ω - mX) ^ 3 + (Y ω - mY) ^ 3) μ := hS4.add hY3
  simp_rw [hpt]
  rw [integral_div, integral_add hS5 hZ3, integral_add hS4 hY3, integral_add hS3 hX3,
    integral_sub hS2 hA4, integral_sub hS1 hA3, integral_sub hA1 hA2,
    ← hmXYZ, ← hmXY, ← hmXZ, ← hmYZ]

end SixBirdsBH.Replica.Gravitational.PacketEuler
