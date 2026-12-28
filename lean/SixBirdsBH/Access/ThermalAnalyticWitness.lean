import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Real-analytic body witness and locally finite recovery zeros for `prop:thermal` (iv).

For any lower-bounded self-adjoint Hamiltonian `H = E₀ + K_H` (`K_H ≥ 0`) realized in spectral
`L²(Ω, μ; ℂ)` form (multiplication by `k : Ω → ℝ`, `0 ≤ k` a.e.), two encoded logical inputs
`Ψ₀ = C₀ Ω₀`, `Ψ₁ = C₁ Ω₀` prepared from a unit Hartle–Hawking vector `Ω₀` by orthogonal
isometries `C₀, C₁` (`Cᵢ* Cⱼ = δᵢⱼ I`), exponential analytic-vector regularity
`‖e^{a K_H} Ψᵢ‖₂ < ∞` (`a > 0`), and the body observable `A = C₀ C₀* - C₁ C₁*`:

1. `t ↦ ⟨e^{-itH} Ψᵢ, A e^{-itH} Ψᵢ⟩` extends holomorphically (`DifferentiableOn ℂ`) to the open
   horizontal strip `S_a = {z : ℂ | |z.im| < a}` (with the lower-bound energy `E₀` cancelling);
2. the difference witness `W(t) = ⟨e^{-itH} Ψ₀, A e^{-itH} Ψ₀⟩ - ⟨e^{-itH} Ψ₁, A e^{-itH} Ψ₁⟩` is
   real-valued and real-analytic (`AnalyticOnNhd ℝ`) on all of `ℝ`, with initial value `W(0) = 2`;
3. exact deterministic coherent radiation-only recovery (Stinespring decoupling of the body
   algebra from the logical qubit, proved both abstractly for any body-commuting radiation isometry
   and concretely on finite/bipartite matrix spaces `ℋ_B ⊗ ℋ_R`) forces `W(t) = 0`;
4. by the identity principle for real-analytic functions, every zero of `W` is isolated and the
   zero set (hence the set of exact deterministic radiation-only recovery times) is locally finite
   (`(K ∩ {t | W(t) = 0}).Finite` for every compact `K ⊆ ℝ`). -/
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal ComplexInnerProductSpace Matrix Kronecker

namespace SixBirdsBH.Access.ThermalAnalyticWitness

/-! ### 1. Elementary complex-exponential Taylor and uniform decay bounds -/

/-- Elementary complex-exponential quadratic remainder bound:
`‖exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖` for all `w : ℂ`. -/
theorem thermal_exp_taylor_bound (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  have hsum : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp w
  have htail : HasSum (fun n : ℕ => w ^ (n + 2) / ((n + 2).factorial : ℂ))
      (Complex.exp w - 1 - w) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, sub_sub] using h1
  have hbound_sum : HasSum (fun n : ℕ => ‖w‖ ^ 2 * (‖w‖ ^ n / (n.factorial : ℝ)))
      (‖w‖ ^ 2 * Real.exp ‖w‖) := by
    have hre : HasSum (fun n : ℕ => ‖w‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖w‖) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ‖w‖
    exact hre.mul_left (‖w‖ ^ 2)
  have hnorm_le : ∀ n : ℕ,
      ‖w ^ (n + 2) / ((n + 2).factorial : ℂ)‖ ≤ ‖w‖ ^ 2 * (‖w‖ ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hpow : ‖w‖ ^ (n + 2) = ‖w‖ ^ 2 * ‖w‖ ^ n := by rw [pow_add, mul_comm]
    rw [hpow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg w) n) hfac_pos hfac)
      (sq_nonneg ‖w‖)
  have hsumm_norm : Summable (fun n : ℕ => ‖w ^ (n + 2) / ((n + 2).factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hbound_sum.summable
  calc
    ‖Complex.exp w - 1 - w‖
      = ‖∑' n : ℕ, w ^ (n + 2) / ((n + 2).factorial : ℂ)‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖w ^ (n + 2) / ((n + 2).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, ‖w‖ ^ 2 * (‖w‖ ^ n / (n.factorial : ℝ)) :=
        hsumm_norm.tsum_le_tsum hnorm_le hbound_sum.summable
    _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := hbound_sum.tsum_eq

/-- Uniform quadratic-exponential decay bound on `[0, ∞)`: `k² e^{-δ k} ≤ 2 / δ²`. -/
theorem thermal_quad_exp_decay_bound {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) :
    k ^ 2 * Real.exp (-δ * k) ≤ 2 / δ ^ 2 := by
  have hx : 0 ≤ δ * k := mul_nonneg hδ.le hk
  have hexp : (δ * k) ^ 2 / 2 ≤ Real.exp (δ * k) := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpos : 0 < Real.exp (δ * k) := Real.exp_pos _
  have hneg : -δ * k = -(δ * k) := by ring
  rw [hneg, Real.exp_neg]
  have hmul : k ^ 2 * (Real.exp (δ * k))⁻¹ ≤ (2 / δ ^ 2) := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    have h1 : k ^ 2 * δ ^ 2 ≤ 2 * Real.exp (δ * k) := by
      have : (δ * k) ^ 2 = k ^ 2 * δ ^ 2 := by ring
      linarith
    calc
      k ^ 2 * (Real.exp (δ * k))⁻¹ * δ ^ 2
        = (k ^ 2 * δ ^ 2) * (Real.exp (δ * k))⁻¹ := by ring
      _ ≤ (2 * Real.exp (δ * k)) * (Real.exp (δ * k))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos.le)
      _ = 2 := by field_simp [hpos.ne']
  exact hmul

/-- Uniform linear-exponential decay bound on `[0, ∞)`: `k e^{-δ k} ≤ 1 / δ`. -/
theorem thermal_lin_exp_decay_bound {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k) :
    k * Real.exp (-δ * k) ≤ 1 / δ := by
  have hx : 0 ≤ δ * k := mul_nonneg hδ.le hk
  have hexp : δ * k ≤ Real.exp (δ * k) := by linarith [Real.add_one_le_exp (δ * k)]
  have hpos : 0 < Real.exp (δ * k) := Real.exp_pos _
  have hneg : -δ * k = -(δ * k) := by ring
  rw [hneg, Real.exp_neg, le_div_iff₀ hδ]
  calc
    k * (Real.exp (δ * k))⁻¹ * δ = (δ * k) * (Real.exp (δ * k))⁻¹ := by ring
    _ ≤ Real.exp (δ * k) * (Real.exp (δ * k))⁻¹ :=
        mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-! ### 2. Complex strip evolution in `Lp ℂ 2 μ` and Banach-space holomorphicity -/

/-- Open horizontal strip `{z : ℂ | |z.im| < a}` around the real axis. -/
def thermalStrip (a : ℝ) : Set ℂ := {z : ℂ | |z.im| < a}

theorem isOpen_thermalStrip (a : ℝ) : IsOpen (thermalStrip a) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem convex_thermalStrip (a : ℝ) : Convex ℝ (thermalStrip a) := by
  intro x hx y hy u v hu hv huv
  have hx' : |x.im| < a := hx
  have hy' : |y.im| < a := hy
  show |((u • x + v • y) : ℂ).im| < a
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  calc
    |u * x.im + v * y.im| ≤ |u * x.im| + |v * y.im| := abs_add_le _ _
    _ = u * |x.im| + v * |y.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    _ < u * a + v * a := by
      by_cases hu0 : u = 0
      · subst hu0; simp at huv; subst huv; simpa using hy'
      · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' hup)
          (mul_le_mul_of_nonneg_left (le_of_lt hy') hv)
    _ = a := by rw [← add_mul, huv, one_mul]

theorem real_mem_thermalStrip {a : ℝ} (ha : 0 < a) (t : ℝ) : (t : ℂ) ∈ thermalStrip a := by
  simpa [thermalStrip] using ha

/-- Pointwise multiplier `ω ↦ exp(-i z k(ω)) * ψ(ω)` for `z ∈ ℂ`. -/
def thermalStripFun {Ω : Type*} (k : Ω → ℝ) (ψ : Ω → ℂ) (z : ℂ) (ω : Ω) : ℂ :=
  Complex.exp (-Complex.I * z * (k ω : ℂ)) * ψ ω

/-- Pointwise derivative `ω ↦ (-i k(ω)) * exp(-i z k(ω)) * ψ(ω)`. -/
def thermalStripDerivFun {Ω : Type*} (k : Ω → ℝ) (ψ : Ω → ℂ) (z : ℂ) (ω : Ω) : ℂ :=
  (-Complex.I * (k ω : ℂ)) * Complex.exp (-Complex.I * z * (k ω : ℂ)) * ψ ω

private theorem norm_exp_neg_I_mul_real (z : ℂ) (k : ℝ) :
    ‖Complex.exp (-Complex.I * z * (k : ℂ))‖ = Real.exp (z.im * k) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Analytic-vector regularity `‖e^{a K_H} ψ‖₂ < ∞` places `thermalStripFun k ψ z` and its
`z`-derivative inside `Lp ℂ 2 μ` for every `z ∈ thermalStrip a`. -/
theorem thermal_stripEvol_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ}
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    {z : ℂ} (hz : z ∈ thermalStrip a) :
    MemLp (thermalStripFun k ψ z) 2 μ ∧ MemLp (thermalStripDerivFun k ψ z) 2 μ := by
  have hψ_meas : AEStronglyMeasurable ψ μ := by
    have hmul := hψ_exp.aestronglyMeasurable
    have hinv_meas : Measurable (fun ω => (Real.exp (-a * k ω) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul hk_meas))
    have heq : (fun ω => (Real.exp (-a * k ω) : ℂ) * ((Real.exp (a * k ω) : ℂ) * ψ ω)) = ψ := by
      funext ω
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -a * k ω + a * k ω = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [← heq]
    exact hinv_meas.aestronglyMeasurable.mul hmul
  have hexp_meas : Measurable (fun ω => Complex.exp (-Complex.I * z * (k ω : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hk_meas))
  have hz' : |z.im| < a := hz
  have hδ : 0 < a - |z.im| := sub_pos.mpr hz'
  constructor
  · refine hψ_exp.mono (hexp_meas.aestronglyMeasurable.mul hψ_meas) ?_
    filter_upwards [hk_nonneg] with ω hkw
    simp only [thermalStripFun, norm_mul, norm_exp_neg_I_mul_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : z.im * k ω ≤ a * k ω :=
      mul_le_mul_of_nonneg_right ((le_abs_self z.im).trans (le_of_lt hz')) hkw
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) (norm_nonneg _)
  · have hd_meas : AEStronglyMeasurable (thermalStripDerivFun k ψ z) μ :=
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hk_meas)).mul
        hexp_meas).aestronglyMeasurable.mul hψ_meas
    refine (hψ_exp.const_mul ((1 / (a - |z.im|) : ℝ) : ℂ)).mono hd_meas ?_
    filter_upwards [hk_nonneg] with ω hkw
    simp only [thermalStripDerivFun, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkw, norm_exp_neg_I_mul_real,
      abs_of_pos (Real.exp_pos _), abs_of_pos (one_div_pos.mpr hδ)]
    have h1 : k ω * Real.exp (z.im * k ω) ≤
        (k ω * Real.exp (-(a - |z.im|) * k ω)) * Real.exp (a * k ω) := by
      rw [mul_assoc, ← Real.exp_add]
      have hle : z.im * k ω ≤ -(a - |z.im|) * k ω + a * k ω := by
        have : -(a - |z.im|) * k ω + a * k ω = |z.im| * k ω := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_abs_self z.im) hkw
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hkw
    have h2 : k ω * Real.exp (-(a - |z.im|) * k ω) ≤ 1 / (a - |z.im|) :=
      thermal_lin_exp_decay_bound hδ hkw
    calc
      k ω * Real.exp (z.im * k ω) * ‖ψ ω‖
        ≤ (k ω * Real.exp (-(a - |z.im|) * k ω)) * Real.exp (a * k ω) * ‖ψ ω‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (1 / (a - |z.im|)) * Real.exp (a * k ω) * ‖ψ ω‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (norm_nonneg _)
      _ = 1 / (a - |z.im|) * (Real.exp (a * k ω) * ‖ψ ω‖) := by ring

/-- `Lp ℂ 2 μ`-valued complex strip evolution `z ↦ e^{-i z K_H} ψ`. -/
def thermalStripEvol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : Ω → ℝ) (ψ : Ω → ℂ) (a : ℝ)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ) (z : ℂ) :
    Lp ℂ 2 μ := by
  classical
  exact if hz : z ∈ thermalStrip a then
    (thermal_stripEvol_memLp hk_meas hk_nonneg hψ_exp hz).1.toLp (thermalStripFun k ψ z)
  else 0

/-- `Lp ℂ 2 μ`-valued complex derivative `z ↦ (-i K_H) e^{-i z K_H} ψ`. -/
def thermalStripEvolDeriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : Ω → ℝ) (ψ : Ω → ℂ) (a : ℝ)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ) (z : ℂ) :
    Lp ℂ 2 μ := by
  classical
  exact if hz : z ∈ thermalStrip a then
    (thermal_stripEvol_memLp hk_meas hk_nonneg hψ_exp hz).2.toLp (thermalStripDerivFun k ψ z)
  else 0

/-- Complex Banach-space differentiability of `z ↦ e^{-i z K_H} ψ` in `Lp ℂ 2 μ` on the open
strip `|Im z| < a`, proved directly from `thermal_exp_taylor_bound` and
`thermal_quad_exp_decay_bound`. -/
theorem thermal_stripEvol_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ}
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ thermalStrip a) :
    HasDerivAt (thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp)
      (thermalStripEvolDeriv k ψ a hk_meas hk_nonneg hψ_exp z₀) z₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hz₀' : |z₀.im| < a := hz₀
  set r : ℝ := (a - |z₀.im|) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hz₀')
  set C_dom : ℝ := (2 / r ^ 2) * ‖hψ_exp.toLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω)‖
  have hC_nonneg : 0 ≤ C_dom := mul_nonneg (by positivity) (norm_nonneg _)
  -- Show ‖f(z₀ + h) - f(z₀) - h • f'(z₀)‖ ≤ C_dom * ‖h‖ ^ 2 for all ‖h‖ < r
  have hquad : ∀ h : ℂ, ‖h‖ < r →
      ‖thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp (z₀ + h) -
        thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z₀ -
        h • thermalStripEvolDeriv k ψ a hk_meas hk_nonneg hψ_exp z₀‖ ≤
      C_dom * ‖h‖ ^ 2 := by
    intro h hh
    have hz_h : z₀ + h ∈ thermalStrip a := by
      show |(z₀ + h).im| < a
      rw [Complex.add_im]
      have him : |h.im| ≤ ‖h‖ := Complex.abs_im_le_norm h
      calc
        |z₀.im + h.im| ≤ |z₀.im| + |h.im| := abs_add_le _ _
        _ < |z₀.im| + r := by linarith
        _ < a := by dsimp [r]; linarith [sub_pos.mpr hz₀']
    set u_h := thermal_stripEvol_memLp hk_meas hk_nonneg hψ_exp hz_h
    set u_0 := thermal_stripEvol_memLp hk_meas hk_nonneg hψ_exp hz₀
    have hdiff_eq :
        thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp (z₀ + h) -
          thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z₀ -
          h • thermalStripEvolDeriv k ψ a hk_meas hk_nonneg hψ_exp z₀ =
        ((u_h.1.sub u_0.1).sub (u_0.2.const_smul h)).toLp
          (fun ω => thermalStripFun k ψ (z₀ + h) ω - thermalStripFun k ψ z₀ ω -
            h * thermalStripDerivFun k ψ z₀ ω) := by
      simp only [thermalStripEvol, thermalStripEvolDeriv, dif_pos hz_h, dif_pos hz₀]
      rw [← MemLp.toLp_sub u_h.1 u_0.1, ← MemLp.toLp_const_smul h u_0.2,
        ← MemLp.toLp_sub (u_h.1.sub u_0.1) (u_0.2.const_smul h)]
      rfl
    rw [hdiff_eq]
    have hscale_mem : MemLp
        (fun ω => (((2 / r ^ 2) * ‖h‖ ^ 2 : ℝ) : ℂ) * ((Real.exp (a * k ω) : ℂ) * ψ ω)) 2 μ :=
      hψ_exp.const_mul _
    have hnorm_le :
        ‖((u_h.1.sub u_0.1).sub (u_0.2.const_smul h)).toLp
            (fun ω => thermalStripFun k ψ (z₀ + h) ω - thermalStripFun k ψ z₀ ω -
              h * thermalStripDerivFun k ψ z₀ ω)‖ ≤
        ‖hscale_mem.toLp
            (fun ω => (((2 / r ^ 2) * ‖h‖ ^ 2 : ℝ) : ℂ) *
              ((Real.exp (a * k ω) : ℂ) * ψ ω))‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      apply ENNReal.toReal_mono hscale_mem.eLpNorm_lt_top.ne
      apply eLpNorm_mono_ae
      filter_upwards [hk_nonneg] with ω hkw
      -- Factor out exp(-i z₀ k ω) * ψ ω
      have hfac :
          thermalStripFun k ψ (z₀ + h) ω - thermalStripFun k ψ z₀ ω -
            h * thermalStripDerivFun k ψ z₀ ω =
          (Complex.exp (-Complex.I * h * (k ω : ℂ)) - 1 - (-Complex.I * h * (k ω : ℂ))) *
            (Complex.exp (-Complex.I * z₀ * (k ω : ℂ)) * ψ ω) := by
        unfold thermalStripFun thermalStripDerivFun
        have hexp_add :
            Complex.exp (-Complex.I * (z₀ + h) * (k ω : ℂ)) =
              Complex.exp (-Complex.I * h * (k ω : ℂ)) *
                Complex.exp (-Complex.I * z₀ * (k ω : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; ring
        rw [hexp_add]
        ring
      rw [hfac, norm_mul, norm_mul, norm_exp_neg_I_mul_real]
      have hw_norm : ‖-Complex.I * h * (k ω : ℂ)‖ = ‖h‖ * k ω := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hkw]
      have htaylor :
          ‖Complex.exp (-Complex.I * h * (k ω : ℂ)) - 1 - (-Complex.I * h * (k ω : ℂ))‖ ≤
            (‖h‖ * k ω) ^ 2 * Real.exp (‖h‖ * k ω) := by
        simpa only [hw_norm] using thermal_exp_taylor_bound (-Complex.I * h * (k ω : ℂ))
      have hexp_combine :
          Real.exp (‖h‖ * k ω) * Real.exp (z₀.im * k ω) ≤
            Real.exp (-r * k ω) * Real.exp (a * k ω) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hle1 : ‖h‖ + z₀.im ≤ r + |z₀.im| := add_le_add hh.le (le_abs_self _)
        have hle2 : r + |z₀.im| = -r + a := by dsimp [r]; ring
        have hle3 : ‖h‖ + z₀.im ≤ -r + a := hle1.trans_eq hle2
        nlinarith [mul_le_mul_of_nonneg_right hle3 hkw]
      have hquad_dec : k ω ^ 2 * Real.exp (-r * k ω) ≤ 2 / r ^ 2 :=
        thermal_quad_exp_decay_bound hr hkw
      have hRHS_norm :
          ‖(((2 / r ^ 2) * ‖h‖ ^ 2 : ℝ) : ℂ) * ((Real.exp (a * k ω) : ℂ) * ψ ω)‖ =
            ((2 / r ^ 2) * ‖h‖ ^ 2) * (Real.exp (a * k ω) * ‖ψ ω‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
      rw [hRHS_norm]
      calc
        ‖Complex.exp (-Complex.I * h * (k ω : ℂ)) - 1 - (-Complex.I * h * (k ω : ℂ))‖ *
            (Real.exp (z₀.im * k ω) * ‖ψ ω‖)
          ≤ ((‖h‖ * k ω) ^ 2 * Real.exp (‖h‖ * k ω)) * (Real.exp (z₀.im * k ω) * ‖ψ ω‖) :=
            mul_le_mul_of_nonneg_right htaylor (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        _ = ‖h‖ ^ 2 * k ω ^ 2 * (Real.exp (‖h‖ * k ω) * Real.exp (z₀.im * k ω)) * ‖ψ ω‖ := by ring
        _ ≤ ‖h‖ ^ 2 * k ω ^ 2 * (Real.exp (-r * k ω) * Real.exp (a * k ω)) * ‖ψ ω‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hexp_combine (by positivity)
        _ = ‖h‖ ^ 2 * (k ω ^ 2 * Real.exp (-r * k ω)) * (Real.exp (a * k ω) * ‖ψ ω‖) := by ring
        _ ≤ ‖h‖ ^ 2 * (2 / r ^ 2) * (Real.exp (a * k ω) * ‖ψ ω‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            exact mul_le_mul_of_nonneg_left hquad_dec (sq_nonneg _)
        _ = (2 / r ^ 2) * ‖h‖ ^ 2 * (Real.exp (a * k ω) * ‖ψ ω‖) := by ring
    have hscale_norm :
        ‖hscale_mem.toLp
            (fun ω => (((2 / r ^ 2) * ‖h‖ ^ 2 : ℝ) : ℂ) *
              ((Real.exp (a * k ω) : ℂ) * ψ ω))‖ = C_dom * ‖h‖ ^ 2 := by
      have hsmul : hscale_mem.toLp
            (fun ω => (((2 / r ^ 2) * ‖h‖ ^ 2 : ℝ) : ℂ) *
              ((Real.exp (a * k ω) : ℂ) * ψ ω)) =
          (((2 / r ^ 2) * ‖h‖ ^ 2 : ℝ) : ℂ) •
            hψ_exp.toLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) := by
        rw [← MemLp.toLp_const_smul]
        rfl
      rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [C_dom]; ring
    exact hnorm_le.trans_eq hscale_norm
  -- Conclude o(h) as h → 0
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set ρ : ℝ := min r (c / (C_dom + 1))
  have hρ : 0 < ρ := lt_min hr (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with h hh
  have hh_lt : ‖h‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_r : ‖h‖ < r := hh_lt.trans_le (min_le_left _ _)
  have hh_c : ‖h‖ ≤ c / (C_dom + 1) := hh_lt.le.trans (min_le_right _ _)
  have hC1 : 0 < C_dom + 1 := by linarith
  have hCh : C_dom * ‖h‖ ≤ c := by
    calc
      C_dom * ‖h‖ ≤ (C_dom + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ ≤ (C_dom + 1) * (c / (C_dom + 1)) := mul_le_mul_of_nonneg_left hh_c hC1.le
      _ = c := mul_div_cancel₀ c hC1.ne'
  calc
    ‖thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp (z₀ + h) -
        thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z₀ -
        h • thermalStripEvolDeriv k ψ a hk_meas hk_nonneg hψ_exp z₀‖
      ≤ C_dom * ‖h‖ ^ 2 := hquad h hh_r
    _ = (C_dom * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hCh (norm_nonneg h)

/-! ### 3. Holomorphic strip extension of expectation values & `E₀` phase cancellation -/

/-- Continuous `ℂ`-bilinear pairing `(f, g) ↦ ∫ ω, f(ω) * g(ω) dμ(ω)` on `Lp ℂ 2 μ`.
Built via the real-linear conjugation isometry on `Lp ℂ 2 μ` so that `thermalBilinearPairing`
is complex-linear in BOTH slots and equals `⟪star f, g⟫`! -/
def thermalConjLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (MemLp.mono (Lp.memLp f) (continuous_star.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun ω => by simp)).toLp
    (fun ω => star (f ω))

private theorem thermalConjLp_coeFn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Lp ℂ 2 μ) : (thermalConjLp f : Ω → ℂ) =ᵐ[μ] fun ω => star (f ω) :=
  MemLp.coeFn_toLp _

private theorem thermalConjLp_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Lp ℂ 2 μ) : thermalConjLp (f + g) = thermalConjLp f + thermalConjLp g := by
  apply Lp.ext
  filter_upwards [thermalConjLp_coeFn (f + g), thermalConjLp_coeFn f, thermalConjLp_coeFn g,
    Lp.coeFn_add f g, Lp.coeFn_add (thermalConjLp f) (thermalConjLp g)] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h4 h5
  rw [h1, h5, h2, h3, h4, star_add]

private theorem thermalConjLp_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℂ) (f : Lp ℂ 2 μ) : thermalConjLp (c • f) = star c • thermalConjLp f := by
  apply Lp.ext
  filter_upwards [thermalConjLp_coeFn (c • f), thermalConjLp_coeFn f,
    Lp.coeFn_smul c f, Lp.coeFn_smul (star c) (thermalConjLp f)] with ω h1 h2 h3 h4
  simp only [Pi.smul_apply, smul_eq_mul] at h3 h4
  rw [h1, h4, h2, h3, star_mul']

private theorem thermalConjLp_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Lp ℂ 2 μ) : ‖thermalConjLp f‖ = ‖f‖ := by
  rw [thermalConjLp, Lp.norm_toLp, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ω => by simp)

/-- Continuous `ℂ`-bilinear `L²` pairing `B f g = ⟪thermalConjLp f, g⟫ = ∫ f * g dμ`. -/
def thermalBilinearPairing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun g => ⟪thermalConjLp f, g⟫
          map_add' := fun g₁ g₂ => inner_add_right _ _ _
          map_smul' := fun c g => by simp [inner_smul_right] }
      map_add' := fun f₁ f₂ => by
        ext g
        simp [thermalConjLp_add, inner_add_left]
      map_smul' := fun c f => by
        ext g
        simp [thermalConjLp_smul, inner_smul_left] }
    1
    (fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_inner_le_norm (thermalConjLp f) g).trans_eq (by rw [thermalConjLp_norm]))

theorem thermalBilinearPairing_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f g : Lp ℂ 2 μ) : thermalBilinearPairing f g = ⟪thermalConjLp f, g⟫ := rfl

private theorem thermal_star_exp_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ}
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ) :
    MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * star (ψ ω)) 2 μ := by
  have heq : (fun ω => (Real.exp (a * k ω) : ℂ) * star (ψ ω)) =
      fun ω => star ((Real.exp (a * k ω) : ℂ) * ψ ω) := by
    funext ω; rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [heq]
  exact hψ_exp.mono (continuous_star.comp_aestronglyMeasurable
    hψ_exp.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => by simp)

/-- Holomorphic strip extension of `t ↦ ⟨e^{-i t (E₀ + K_H)} ψ, A (e^{-i t (E₀ + K_H)} ψ)⟩`
on `S_a = {z : ℂ | |z.im| < a}` for ANY bounded operator `A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`. -/
def thermalExpectationStrip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : Ω → ℝ) (ψ : Ω → ℂ) (a : ℝ)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (z : ℂ) : ℂ :=
  thermalBilinearPairing
    (thermalStripEvol k (fun ω => star (ψ ω)) a hk_meas hk_nonneg
      (thermal_star_exp_memLp hψ_exp) (-z))
    (A (thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z))

/-- `thermalExpectationStrip` is holomorphic (`DifferentiableOn ℂ`) and complex-analytic
(`AnalyticOnNhd ℂ`) on the open strip `thermalStrip a`. -/
theorem thermal_expectation_holomorphic_strip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ}
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    DifferentiableOn ℂ (thermalExpectationStrip k ψ a hk_meas hk_nonneg hψ_exp A) (thermalStrip a) ∧
    AnalyticOnNhd ℂ (thermalExpectationStrip k ψ a hk_meas hk_nonneg hψ_exp A) (thermalStrip a) := by
  have hdiff : DifferentiableOn ℂ
      (thermalExpectationStrip k ψ a hk_meas hk_nonneg hψ_exp A) (thermalStrip a) := by
    intro z₀ hz₀
    have hneg_mem : -z₀ ∈ thermalStrip a := by
      simpa [thermalStrip, Complex.neg_im, abs_neg] using hz₀
    have hL : DifferentiableAt ℂ
        (fun z => thermalStripEvol k (fun ω => star (ψ ω)) a hk_meas hk_nonneg
          (thermal_star_exp_memLp hψ_exp) (-z)) z₀ :=
      (thermal_stripEvol_hasDerivAt hk_meas hk_nonneg (thermal_star_exp_memLp hψ_exp) hneg_mem).differentiableAt.comp
        z₀ differentiableAt_id.neg
    have hR : DifferentiableAt ℂ
        (fun z => A (thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z)) z₀ :=
      A.differentiableAt.comp z₀
        (thermal_stripEvol_hasDerivAt hk_meas hk_nonneg hψ_exp hz₀).differentiableAt
    have hpair : DifferentiableAt ℂ
        (fun z => (thermalStripEvol k (fun ω => star (ψ ω)) a hk_meas hk_nonneg
          (thermal_star_exp_memLp hψ_exp) (-z),
          A (thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z))) z₀ :=
      hL.prodMk hR
    have hbil : DifferentiableAt ℂ (fun p : Lp ℂ 2 μ × Lp ℂ 2 μ => thermalBilinearPairing p.1 p.2)
        (thermalStripEvol k (fun ω => star (ψ ω)) a hk_meas hk_nonneg
          (thermal_star_exp_memLp hψ_exp) (-z₀),
          A (thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp z₀)) :=
      (thermalBilinearPairing.isBoundedBilinearMap.differentiableAt _)
    exact (hbil.comp z₀ hpair).differentiableWithinAt
  exact ⟨hdiff, hdiff.analyticOnNhd (isOpen_thermalStrip a)⟩

/-- Real-time unitary evolution `U_H(t) ψ = e^{-i t (E₀ + K_H)} ψ` in `Lp ℂ 2 μ`. -/
def thermalRealEvol {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (E₀ : ℝ) (k : Ω → ℝ) (ψ : Ω → ℂ) (a : ℝ)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ) (t : ℝ) : Lp ℂ 2 μ :=
  Complex.exp (-Complex.I * (t : ℂ) * (E₀ : ℂ)) •
    thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp (t : ℂ)

/-- On the real axis `z = t ∈ ℝ`, `thermalExpectationStrip` equals the physical expectation
`⟪U_H(t) ψ, A (U_H(t) ψ)⟫` for EVERY energy lower bound `E₀ : ℝ` (the global phase `e^{-it E₀}`
cancels identically). -/
theorem thermal_expectation_real_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ} (ha : 0 < a)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (E₀ t : ℝ) :
    thermalExpectationStrip k ψ a hk_meas hk_nonneg hψ_exp A (t : ℂ) =
      ⟪thermalRealEvol E₀ k ψ a hk_meas hk_nonneg hψ_exp t,
        A (thermalRealEvol E₀ k ψ a hk_meas hk_nonneg hψ_exp t)⟫ := by
  have ht : (t : ℂ) ∈ thermalStrip a := real_mem_thermalStrip ha t
  have hnt : -(t : ℂ) ∈ thermalStrip a := by
    simpa [thermalStrip, abs_neg] using ht
  -- Show thermalConjLp (stripEvol (star ∘ ψ) (-t)) = stripEvol ψ t
  have hconj_eq :
      thermalConjLp (thermalStripEvol k (fun ω => star (ψ ω)) a hk_meas hk_nonneg
        (thermal_star_exp_memLp hψ_exp) (-(t : ℂ))) =
      thermalStripEvol k ψ a hk_meas hk_nonneg hψ_exp (t : ℂ) := by
    apply Lp.ext
    simp only [thermalStripEvol, dif_pos ht, dif_pos hnt]
    set m1 := (thermal_stripEvol_memLp hk_meas hk_nonneg (thermal_star_exp_memLp hψ_exp) hnt).1
    set m2 := (thermal_stripEvol_memLp hk_meas hk_nonneg hψ_exp ht).1
    filter_upwards [thermalConjLp_coeFn (m1.toLp _), MemLp.coeFn_toLp m1,
      MemLp.coeFn_toLp m2] with ω h1 h2 h3
    rw [h1, h2, h3]
    unfold thermalStripFun
    rw [star_mul', star_star, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  -- Cancel global phase e^{-i t E₀}
  have hphase_norm : ‖Complex.exp (-Complex.I * (t : ℂ) * (E₀ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-Complex.I * (t : ℂ) * (E₀ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hphase_mul :
      (starRingEnd ℂ) (Complex.exp (-Complex.I * (t : ℂ) * (E₀ : ℂ))) *
        Complex.exp (-Complex.I * (t : ℂ) * (E₀ : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hphase_norm]
    norm_num
  unfold thermalExpectationStrip thermalRealEvol
  rw [thermalBilinearPairing_apply, hconj_eq, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, hphase_mul, one_mul]

/-- Real-time evolution `U_H(t)` is norm-preserving (unitary) on `Lp ℂ 2 μ`. -/
theorem thermal_realEvol_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ} (ha : 0 < a)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    (hψ_mem : MemLp ψ 2 μ) (E₀ t : ℝ) :
    ‖thermalRealEvol E₀ k ψ a hk_meas hk_nonneg hψ_exp t‖ = ‖hψ_mem.toLp ψ‖ := by
  have ht : (t : ℂ) ∈ thermalStrip a := real_mem_thermalStrip ha t
  have hphase_norm : ‖Complex.exp (-Complex.I * (t : ℂ) * (E₀ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-Complex.I * (t : ℂ) * (E₀ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  unfold thermalRealEvol thermalStripEvol
  rw [norm_smul, hphase_norm, one_mul, dif_pos ht, Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  refine eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [thermalStripFun, norm_mul, norm_exp_neg_I_mul_real, Complex.ofReal_im, zero_mul,
    Real.exp_zero, one_mul]

/-- At `t = 0`, `thermalRealEvol E₀ k ψ a ... 0` equals the un-evolved `L²` vector `ψ`. -/
theorem thermal_realEvol_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → ℝ} {ψ : Ω → ℂ} {a : ℝ} (ha : 0 < a)
    (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (hψ_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ ω) 2 μ)
    (hψ_mem : MemLp ψ 2 μ) (E₀ : ℝ) :
    thermalRealEvol E₀ k ψ a hk_meas hk_nonneg hψ_exp 0 = hψ_mem.toLp ψ := by
  have h0 : (0 : ℂ) ∈ thermalStrip a := by simpa [thermalStrip] using ha
  unfold thermalRealEvol thermalStripEvol
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, dif_pos h0]
  apply Lp.ext
  set m0 := (thermal_stripEvol_memLp hk_meas hk_nonneg hψ_exp h0).1
  filter_upwards [MemLp.coeFn_toLp m0, MemLp.coeFn_toLp hψ_mem] with ω h1 h2
  rw [h1, h2]
  simp [thermalStripFun]

/-! ### 4. Body observable `A = C₀ C₀* - C₁ C₁*` and initial witness value `2` -/

/-- For any two orthogonal isometries `C₀, C₁ : ℋ₀ →L[ℂ] ℋ` (`Cᵢ* Cⱼ = δᵢⱼ I`), the body
observable `A = C₀ C₀* - C₁ C₁*` is self-adjoint, fixes `Ψ₀ = C₀ Ω₀`, negates `Ψ₁ = C₁ Ω₀`,
and evaluates the initial witness difference to `2` for any unit vector `Ω₀`. -/
theorem thermal_body_witness_initial_value_two
    {ℋ₀ ℋ : Type*} [NormedAddCommGroup ℋ₀] [InnerProductSpace ℂ ℋ₀] [CompleteSpace ℋ₀]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (C₀ C₁ : ℋ₀ →L[ℂ] ℋ)
    (hC₀ : ContinuousLinearMap.adjoint C₀ ∘L C₀ = ContinuousLinearMap.id ℂ ℋ₀)
    (hC₁ : ContinuousLinearMap.adjoint C₁ ∘L C₁ = ContinuousLinearMap.id ℂ ℋ₀)
    (hC₀₁ : ContinuousLinearMap.adjoint C₀ ∘L C₁ = 0)
    (Ω₀ : ℋ₀) (hΩ₀ : ‖Ω₀‖ = 1) :
    let A : ℋ →L[ℂ] ℋ :=
      C₀ ∘L ContinuousLinearMap.adjoint C₀ - C₁ ∘L ContinuousLinearMap.adjoint C₁
    let Ψ₀ : ℋ := C₀ Ω₀
    let Ψ₁ : ℋ := C₁ Ω₀
    ContinuousLinearMap.adjoint A = A ∧
    A Ψ₀ = Ψ₀ ∧
    A Ψ₁ = -Ψ₁ ∧
    ⟪Ψ₀, A Ψ₀⟫ - ⟪Ψ₁, A Ψ₁⟫ = (2 : ℂ) := by
  dsimp only
  set A : ℋ →L[ℂ] ℋ :=
    C₀ ∘L ContinuousLinearMap.adjoint C₀ - C₁ ∘L ContinuousLinearMap.adjoint C₁
  have hC₁₀ : ContinuousLinearMap.adjoint C₁ ∘L C₀ = 0 := by
    have h := congrArg ContinuousLinearMap.adjoint hC₀₁
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using h
  have hAsa : ContinuousLinearMap.adjoint A = A := by
    simp [A, map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hA₀ : A (C₀ Ω₀) = C₀ Ω₀ := by
    have h1 : (C₀ ∘L ContinuousLinearMap.adjoint C₀) (C₀ Ω₀) = C₀ Ω₀ := by
      have := congrArg (fun T : ℋ₀ →L[ℂ] ℋ₀ => C₀ (T Ω₀)) hC₀
      simpa [ContinuousLinearMap.comp_apply] using this
    have h2 : (C₁ ∘L ContinuousLinearMap.adjoint C₁) (C₀ Ω₀) = 0 := by
      have := congrArg (fun T : ℋ₀ →L[ℂ] ℋ₀ => C₁ (T Ω₀)) hC₁₀
      simpa [ContinuousLinearMap.comp_apply] using this
    simp only [A, ContinuousLinearMap.sub_apply, h1, h2, sub_zero]
  have hA₁ : A (C₁ Ω₀) = -(C₁ Ω₀) := by
    have h1 : (C₀ ∘L ContinuousLinearMap.adjoint C₀) (C₁ Ω₀) = 0 := by
      have := congrArg (fun T : ℋ₀ →L[ℂ] ℋ₀ => C₀ (T Ω₀)) hC₀₁
      simpa [ContinuousLinearMap.comp_apply] using this
    have h2 : (C₁ ∘L ContinuousLinearMap.adjoint C₁) (C₁ Ω₀) = C₁ Ω₀ := by
      have := congrArg (fun T : ℋ₀ →L[ℂ] ℋ₀ => C₁ (T Ω₀)) hC₁
      simpa [ContinuousLinearMap.comp_apply] using this
    simp only [A, ContinuousLinearMap.sub_apply, h1, h2, zero_sub]
  have hnorm₀ : ⟪C₀ Ω₀, C₀ Ω₀⟫ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have h1 : (ContinuousLinearMap.adjoint C₀) (C₀ Ω₀) = Ω₀ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T Ω₀) hC₀
    rw [h1, inner_self_eq_norm_sq_to_K, hΩ₀]
    norm_num
  have hnorm₁ : ⟪C₁ Ω₀, C₁ Ω₀⟫ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have h1 : (ContinuousLinearMap.adjoint C₁) (C₁ Ω₀) = Ω₀ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T Ω₀) hC₁
    rw [h1, inner_self_eq_norm_sq_to_K, hΩ₀]
    norm_num
  refine ⟨hAsa, hA₀, hA₁, ?_⟩
  rw [hA₀, hA₁, inner_neg_right, hnorm₀, hnorm₁]
  norm_num

/-- Expectation value of any self-adjoint bounded operator is real (`Im ⟪x, A x⟫ = 0`). -/
theorem selfAdjoint_expectation_im_zero
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (A : ℋ →L[ℂ] ℋ) (hA : ContinuousLinearMap.adjoint A = A) (x : ℋ) :
    ⟪x, A x⟫.im = 0 := by
  have hconj : starRingEnd ℂ ⟪x, A x⟫ = ⟪x, A x⟫ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hA]
  exact Complex.conj_eq_iff_im.mp hconj

/-! ### 5. Exact deterministic coherent radiation-only recovery forces `W(t) = 0` -/

/-- Abstract Hilbert-space Stinespring decoupling theorem (valid in infinite dimension):
if a radiation-only Stinespring isometry `V : ℋ →L[ℂ] ℋ_out` intertwines the body observable
`A` (`V ∘ A = A_out ∘ V`) and maps both evolved inputs `Ψ₀(t), Ψ₁(t)` to states having the same
body expectation (e.g. `|0⟩_D ⊗ χ` and `|1⟩_D ⊗ χ` for a common body-environment vector `χ`, so
that the logical qubit is coherently decoupled onto the radiation output `D`), then the body
witness vanishes identically at time `t`: `⟪Ψ₀(t), A Ψ₀(t)⟫ - ⟪Ψ₁(t), A Ψ₁(t)⟫ = 0`. -/
theorem thermal_exact_recovery_forces_witness_zero_hilbert
    {ℋ ℋ_out : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    [NormedAddCommGroup ℋ_out] [InnerProductSpace ℂ ℋ_out] [CompleteSpace ℋ_out]
    (A : ℋ →L[ℂ] ℋ) (A_out : ℋ_out →L[ℂ] ℋ_out)
    (V : ℋ →L[ℂ] ℋ_out) (hV_iso : ContinuousLinearMap.adjoint V ∘L V = ContinuousLinearMap.id ℂ ℋ)
    (hV_comm : V ∘L A = A_out ∘L V)
    (ψ₀ ψ₁ : ℋ)
    (hdec : ⟪V ψ₀, A_out (V ψ₀)⟫ = ⟪V ψ₁, A_out (V ψ₁)⟫) :
    ⟪ψ₀, A ψ₀⟫ - ⟪ψ₁, A ψ₁⟫ = 0 := by
  have heq (ψ : ℋ) : ⟪ψ, A ψ⟫ = ⟪V ψ, A_out (V ψ)⟫ := by
    have h1 : V (A ψ) = A_out (V ψ) := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T ψ) hV_comm
    have h2 : ContinuousLinearMap.adjoint V (V ψ) = ψ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T ψ) hV_iso
    symm
    rw [← h1, ← ContinuousLinearMap.adjoint_inner_left, h2]
  rw [heq ψ₀, heq ψ₁, hdec, sub_self]

private theorem isometry_norm_eq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E →L[ℂ] F) (hU : ContinuousLinearMap.adjoint U ∘L U = ContinuousLinearMap.id ℂ E)
    (x : E) : ‖U x‖ = ‖x‖ := by
  have hinner : ⟪U x, U x⟫ = ⟪x, x⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have h1 : ContinuousLinearMap.adjoint U (U x) = x := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hU
    rw [h1]
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  nlinarith [norm_nonneg (U x), norm_nonneg x]

/-- Exact unit-Bell-overlap Stinespring decoupling theorem (valid in arbitrary infinite-dimensional
Hilbert spaces): for any radiation-only Stinespring isometry `V : ℋ →L[ℂ] ℋ_out` intertwining
the body observable `A` (`V ∘ A = A_out ∘ V`), orthogonal output-qubit projections `P₀, P₁` on
`ℋ_out` (`Pᵢ* = Pᵢ`, `Pᵢ² = Pᵢ`), and output-qubit flip isometry `S_D` (`S_D* ∘ S_D = id`)
commuting with `A_out` (`S_D ∘ A_out = A_out ∘ S_D`), if unit-norm states `ψ₀, ψ₁` achieve unit
Bell-state overlap `‖((1/2 : ℂ) • (P₀ (V ψ₀) + S_D (P₁ (V ψ₁))))‖ ^ 2 = 1` with the reference
Bell pair `(|0⟩_Ref |0⟩_D + |1⟩_Ref |1⟩_D) / √2`, then `V ψ₀ = S_D (V ψ₁)` and hence the body
witness vanishes identically: `⟪ψ₀, A ψ₀⟫ - ⟪ψ₁, A ψ₁⟫ = 0`. -/
theorem thermal_exact_bell_recovery_forces_witness_zero
    {ℋ ℋ_out : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    [NormedAddCommGroup ℋ_out] [InnerProductSpace ℂ ℋ_out] [CompleteSpace ℋ_out]
    (A : ℋ →L[ℂ] ℋ) (A_out : ℋ_out →L[ℂ] ℋ_out)
    (V : ℋ →L[ℂ] ℋ_out) (hV_iso : ContinuousLinearMap.adjoint V ∘L V = ContinuousLinearMap.id ℂ ℋ)
    (hV_comm : V ∘L A = A_out ∘L V)
    (P₀ P₁ : ℋ_out →L[ℂ] ℋ_out)
    (hP₀_sa : ContinuousLinearMap.adjoint P₀ = P₀) (hP₀_idem : P₀ ∘L P₀ = P₀)
    (hP₁_sa : ContinuousLinearMap.adjoint P₁ = P₁) (hP₁_idem : P₁ ∘L P₁ = P₁)
    (S_D : ℋ_out →L[ℂ] ℋ_out)
    (hS_iso : ContinuousLinearMap.adjoint S_D ∘L S_D = ContinuousLinearMap.id ℂ ℋ_out)
    (hS_comm : S_D ∘L A_out = A_out ∘L S_D)
    (ψ₀ ψ₁ : ℋ) (hψ₀ : ‖ψ₀‖ = 1) (hψ₁ : ‖ψ₁‖ = 1)
    (hBell : ‖((1 / 2 : ℂ) • (P₀ (V ψ₀) + S_D (P₁ (V ψ₁))))‖ ^ 2 = 1) :
    ⟪ψ₀, A ψ₀⟫ - ⟪ψ₁, A ψ₁⟫ = 0 := by
  have hproj_pyth (P : ℋ_out →L[ℂ] ℋ_out)
      (hsa : ContinuousLinearMap.adjoint P = P) (hid : P ∘L P = P) (x : ℋ_out) :
      ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
    have horth : ⟪P x, x - P x⟫ = 0 := by
      rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hsa]
      have h1 : P (P x) = P x := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T x) hid
      rw [h1, sub_self]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) horth
    rw [sq, sq, sq]
    simpa [add_sub_cancel] using h.symm
  have hV0 : ‖V ψ₀‖ = 1 := (isometry_norm_eq V hV_iso ψ₀).trans hψ₀
  have hV1 : ‖V ψ₁‖ = 1 := (isometry_norm_eq V hV_iso ψ₁).trans hψ₁
  have hpy0 := hproj_pyth P₀ hP₀_sa hP₀_idem (V ψ₀)
  have hpy1 := hproj_pyth P₁ hP₁_sa hP₁_idem (V ψ₁)
  rw [hV0, one_pow] at hpy0
  rw [hV1, one_pow] at hpy1
  have hP0_le : ‖P₀ (V ψ₀)‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖V ψ₀ - P₀ (V ψ₀)‖]
  have hP1_le : ‖P₁ (V ψ₁)‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖V ψ₁ - P₁ (V ψ₁)‖]
  have hS1_norm : ‖S_D (P₁ (V ψ₁))‖ = ‖P₁ (V ψ₁)‖ := isometry_norm_eq S_D hS_iso (P₁ (V ψ₁))
  have hsum4 : ‖P₀ (V ψ₀) + S_D (P₁ (V ψ₁))‖ ^ 2 = 4 := by
    rw [norm_smul, mul_pow] at hBell
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hhalf] at hBell
    linarith
  have hpara := parallelogram_law_with_norm ℂ (P₀ (V ψ₀)) (S_D (P₁ (V ψ₁)))
  -- ‖a+b‖² + ‖a-b‖² = 2‖a‖² + 2‖b‖² (written as a*a in Mathlib)
  have hpara_sq :
      ‖P₀ (V ψ₀) + S_D (P₁ (V ψ₁))‖ ^ 2 + ‖P₀ (V ψ₀) - S_D (P₁ (V ψ₁))‖ ^ 2 =
      2 * ‖P₀ (V ψ₀)‖ ^ 2 + 2 * ‖P₁ (V ψ₁)‖ ^ 2 := by
    rw [sq, sq, sq, sq, ← hS1_norm]
    linarith
  have hdiff0 : ‖P₀ (V ψ₀) - S_D (P₁ (V ψ₁))‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖P₀ (V ψ₀) - S_D (P₁ (V ψ₁))‖]
  have hP0_eq1 : ‖P₀ (V ψ₀)‖ ^ 2 = 1 := by
    linarith [sq_nonneg ‖P₀ (V ψ₀) - S_D (P₁ (V ψ₁))‖]
  have hP1_eq1 : ‖P₁ (V ψ₁)‖ ^ 2 = 1 := by
    linarith [sq_nonneg ‖P₀ (V ψ₀) - S_D (P₁ (V ψ₁))‖]
  have hV0_P0 : V ψ₀ = P₀ (V ψ₀) := by
    have h0 : ‖V ψ₀ - P₀ (V ψ₀)‖ = 0 := by
      have : ‖V ψ₀ - P₀ (V ψ₀)‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hV1_P1 : V ψ₁ = P₁ (V ψ₁) := by
    have h0 : ‖V ψ₁ - P₁ (V ψ₁)‖ = 0 := by
      have : ‖V ψ₁ - P₁ (V ψ₁)‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hmatch : V ψ₀ = S_D (V ψ₁) := by
    have h0 : P₀ (V ψ₀) = S_D (P₁ (V ψ₁)) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
    rw [hV0_P0, h0, ← hV1_P1]
  have hdec : ⟪V ψ₀, A_out (V ψ₀)⟫ = ⟪V ψ₁, A_out (V ψ₁)⟫ := by
    rw [hmatch]
    have h1 : A_out (S_D (V ψ₁)) = S_D (A_out (V ψ₁)) := by
      simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun T => T (V ψ₁)) hS_comm).symm
    have h2 : ContinuousLinearMap.adjoint S_D (S_D (V ψ₁)) = V ψ₁ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T => T (V ψ₁)) hS_iso
    rw [h1, ← ContinuousLinearMap.adjoint_inner_left, h2]
  exact thermal_exact_recovery_forces_witness_zero_hilbert A A_out V hV_iso hV_comm ψ₀ ψ₁ hdec

/-- Concrete bipartite matrix / Stinespring-decoupling instantiation: on `ℋ_B ⊗ ℋ_R` (any finite
body index `B`, radiation index `R`, output diary `Fin 2`, environment `E`), if a radiation-only
Stinespring isometry `V_R : ℋ_R → ℋ_D ⊗ ℋ_E` (`V_Rᴴ * V_R = 1`) achieves exact coherent recovery
`(1_B ⊗ V_R) |Ψ_i⟩ = |i⟩_D ⊗ |χ⟩_{B,E}` with a common decoupled body-environment vector `χ`
independent of `i ∈ {0, 1}`, then EVERY body observable `A_B ⊗ 1_R` has identical expectation on
`Ψ₀` and `Ψ₁`, hence the witness vanishes! -/
theorem thermal_exact_coherent_recovery_forces_witness_zero_bipartite
    {B R E : Type*} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    [Fintype E] [DecidableEq E]
    (A_B : Matrix B B ℂ)
    (V_R : Matrix (Fin 2 × E) R ℂ) (hV_iso : V_Rᴴ * V_R = 1)
    (ψ₀ ψ₁ : B × R → ℂ) (χ : B × E → ℂ)
    (hrec₀ : ∀ b d e, (∑ r : R, V_R (d, e) r * ψ₀ (b, r)) = if d = 0 then χ (b, e) else 0)
    (hrec₁ : ∀ b d e, (∑ r : R, V_R (d, e) r * ψ₁ (b, r)) = if d = 1 then χ (b, e) else 0) :
    (∑ p : B × R, star (ψ₀ p) * ((A_B ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ₀) p) -
    (∑ p : B × R, star (ψ₁ p) * ((A_B ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ₁) p) = 0 := by
  have hexp (i : Fin 2) (ψ : B × R → ℂ)
      (hrec : ∀ b d e, (∑ r : R, V_R (d, e) r * ψ (b, r)) = if d = i then χ (b, e) else 0) :
      (∑ p : B × R, star (ψ p) * ((A_B ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) p) =
      ∑ b₁ : B, ∑ b₂ : B, A_B b₁ b₂ * ∑ e : E, star (χ (b₁, e)) * χ (b₂, e) := by
    have hL :
        (∑ p : B × R, star (ψ p) * ((A_B ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) p) =
        ∑ b₁ : B, ∑ b₂ : B, A_B b₁ b₂ * ∑ r : R, star (ψ (b₁, r)) * ψ (b₂, r) := by
      rw [Fintype.sum_prod_type]
      have hmul (b₁ : B) (r : R) :
          ((A_B ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (b₁, r) = ∑ b₂ : B, A_B b₁ b₂ * ψ (b₂, r) := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
          Matrix.one_apply]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [Ne.symm hr']
        · simp
      simp_rw [hmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hL]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1
    -- Use V_Rᴴ * V_R = 1: ∑_r star(ψ(b₁,r)) ψ(b₂,r) = ∑_{d,e} star(∑_r V_R(d,e,r) ψ(b₁,r)) (∑_r' V_R(d,e,r') ψ(b₂,r'))
    have hiso :
        ∑ d : Fin 2, ∑ e : E,
          star (∑ r : R, V_R (d, e) r * ψ (b₁, r)) * (∑ r' : R, V_R (d, e) r' * ψ (b₂, r')) =
        ∑ r : R, star (ψ (b₁, r)) * ψ (b₂, r) := by
      have hexpand (d : Fin 2) (e : E) :
          star (∑ r : R, V_R (d, e) r * ψ (b₁, r)) * (∑ r' : R, V_R (d, e) r' * ψ (b₂, r')) =
          ∑ r : R, ∑ r' : R,
            (V_Rᴴ r (d, e) * V_R (d, e) r') * (star (ψ (b₁, r)) * ψ (b₂, r')) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [star_mul', Matrix.conjTranspose_apply]
        ring
      simp_rw [hexpand]
      rw [← Fintype.sum_prod_type (f := fun de : Fin 2 × E =>
        ∑ r : R, ∑ r' : R, (V_Rᴴ r de * V_R de r') * (star (ψ (b₁, r)) * ψ (b₂, r')))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      have hinner (r' : R) :
          (∑ de : Fin 2 × E, (V_Rᴴ r de * V_R de r') * (star (ψ (b₁, r)) * ψ (b₂, r'))) =
          (if r = r' then 1 else 0) * (star (ψ (b₁, r)) * ψ (b₂, r')) := by
        rw [← Finset.sum_mul]
        congr 1
        have h1 := congrFun (congrFun hV_iso r) r'
        simpa [Matrix.mul_apply, Matrix.one_apply] using h1
      simp_rw [hinner]
      rw [Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [Ne.symm hr']
      · simp
    rw [← hiso]
    simp_rw [hrec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  rw [hexp 0 ψ₀ hrec₀, hexp 1 ψ₁ hrec₁, sub_self]

/-! ### 6. Real-analyticity and locally finite zeros (`prop:thermal` (iv) master return) -/

/-- Every non-identically-zero real-analytic function on `ℝ` has isolated, locally finite zeros:
its zero set has finite intersection with every compact set `K ⊆ ℝ` (and hence every closed
interval `[a₀, b₀]`). -/
theorem real_analytic_zeros_locally_finite {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) {t_nz : ℝ} (hnz : f t_nz ≠ 0) :
    (∀ t₀ : ℝ, ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, t ≠ t₀ → f t ≠ 0) ∧
    (∀ K : Set ℝ, IsCompact K → (K ∩ {t : ℝ | f t = 0}).Finite) := by
  have hno_acc : ∀ t₀ : ℝ, ¬ AccPt t₀ (𝓟 {t : ℝ | f t = 0}) := by
    intro t₀ hacc
    have hfreq : ∃ᶠ t in 𝓝[≠] t₀, f t = 0 := by
      simpa only [Set.mem_setOf_eq] using accPt_iff_frequently_nhdsNE.mp hacc
    have hzero := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ t₀) hfreq
    exact hnz (hzero (Set.mem_univ t_nz))
  constructor
  · intro t₀
    have hnot : ¬ (∃ᶠ t in 𝓝[≠] t₀, f t = 0) :=
      fun h => hno_acc t₀ (accPt_iff_frequently_nhdsNE.mpr (by simpa only [Set.mem_setOf_eq] using h))
    rw [Filter.not_frequently] at hnot
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot
    obtain ⟨ε, hε, hball⟩ := hnot
    exact ⟨ε, hε, fun t ht hne => hball ht hne⟩
  · intro K hK
    by_contra hinf
    have hinf' : (K ∩ {t : ℝ | f t = 0}).Infinite := hinf
    obtain ⟨t₀, _, hacc⟩ := hinf'.exists_accPt_of_subset_isCompact hK Set.inter_subset_left
    have haccZ : AccPt t₀ (𝓟 {t : ℝ | f t = 0}) :=
      hacc.mono (Filter.principal_mono.mpr Set.inter_subset_right)
    exact hno_acc t₀ haccZ

/-- Full `prop:thermal` (iv) theorem on any spectral `L²(Ω, μ; ℂ)` realization of a lower-bounded
Hamiltonian `H = E₀ + K_H` (`K_H ≥ 0`):
- Given orthogonal isometries `C₀, C₁ : ℋ₀ →L[ℂ] Lp ℂ 2 μ`, a unit Hartle–Hawking vector `Ω₀`,
  encoded inputs `Ψᵢ = Cᵢ Ω₀` represented by functions `ψ₀, ψ₁ : Ω → ℂ` satisfying exponential
  analytic-vector regularity `‖e^{a K_H} ψᵢ‖₂ < ∞` (`a > 0`), and the body observable
  `A = C₀ C₀* - C₁ C₁*`:
  1. the complexified witness `W_ℂ` is holomorphic on the strip `|Im z| < a`;
  2. on `ℝ`, `W_ℂ(t)` is real-valued and equals
     `⟪e^{-itH} Ψ₀, A e^{-itH} Ψ₀⟫ - ⟪e^{-itH} Ψ₁, A e^{-itH} Ψ₁⟫`;
  3. its real part `W_ℝ : ℝ → ℝ` is real-analytic (`AnalyticOnNhd ℝ W_ℝ univ`) with `W_ℝ 0 = 2`;
  4. every zero of `W_ℝ` is isolated and `{t : ℝ | W_ℝ t = 0}` is locally finite (finite on every
     compact set `K ⊆ ℝ` and every bounded interval `[a₀, b₀]`);
  5. any time `t : ℝ` admitting exact deterministic coherent radiation-only recovery (in the sense
     of `thermal_exact_bell_recovery_forces_witness_zero`, with output space `ℋ_out : Type`)
     must lie in `{t : ℝ | W_ℝ t = 0}`, so exact deterministic radiation-only recovery times
     are locally finite. -/
theorem thermal_analytic_witness_locally_finite_zeros
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℋ₀ : Type*} [NormedAddCommGroup ℋ₀] [InnerProductSpace ℂ ℋ₀] [CompleteSpace ℋ₀]
    (E₀ a : ℝ) (ha : 0 < a)
    (k : Ω → ℝ) (hk_meas : Measurable k) (hk_nonneg : ∀ᵐ ω ∂μ, 0 ≤ k ω)
    (C₀ C₁ : ℋ₀ →L[ℂ] Lp ℂ 2 μ)
    (hC₀ : ContinuousLinearMap.adjoint C₀ ∘L C₀ = ContinuousLinearMap.id ℂ ℋ₀)
    (hC₁ : ContinuousLinearMap.adjoint C₁ ∘L C₁ = ContinuousLinearMap.id ℂ ℋ₀)
    (hC₀₁ : ContinuousLinearMap.adjoint C₀ ∘L C₁ = 0)
    (Ω₀ : ℋ₀) (hΩ₀ : ‖Ω₀‖ = 1)
    (ψ₀ ψ₁ : Ω → ℂ)
    (hψ₀_mem : MemLp ψ₀ 2 μ) (hψ₁_mem : MemLp ψ₁ 2 μ)
    (hψ₀_eq : hψ₀_mem.toLp ψ₀ = C₀ Ω₀) (hψ₁_eq : hψ₁_mem.toLp ψ₁ = C₁ Ω₀)
    (hψ₀_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ₀ ω) 2 μ)
    (hψ₁_exp : MemLp (fun ω => (Real.exp (a * k ω) : ℂ) * ψ₁ ω) 2 μ) :
    let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      C₀ ∘L ContinuousLinearMap.adjoint C₀ - C₁ ∘L ContinuousLinearMap.adjoint C₁
    let W_C : ℂ → ℂ := fun z =>
      thermalExpectationStrip k ψ₀ a hk_meas hk_nonneg hψ₀_exp A z -
      thermalExpectationStrip k ψ₁ a hk_meas hk_nonneg hψ₁_exp A z
    let W_R : ℝ → ℝ := fun t => (W_C (t : ℂ)).re
    DifferentiableOn ℂ W_C (thermalStrip a) ∧
    AnalyticOnNhd ℝ W_R Set.univ ∧
    W_R 0 = 2 ∧
    (∀ t : ℝ,
      W_C (t : ℂ) =
        ⟪thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t,
          A (thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t)⟫ -
        ⟪thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t,
          A (thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t)⟫ ∧
      (W_C (t : ℂ)).im = 0) ∧
    (∀ t₀ : ℝ, ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, t ≠ t₀ → W_R t ≠ 0) ∧
    (∀ K : Set ℝ, IsCompact K → (K ∩ {t : ℝ | W_R t = 0}).Finite) ∧
    (∀ t : ℝ,
      (∃ (ℋ_out : Type) (_ : NormedAddCommGroup ℋ_out) (_ : InnerProductSpace ℂ ℋ_out)
        (_ : CompleteSpace ℋ_out) (A_out : ℋ_out →L[ℂ] ℋ_out) (V : Lp ℂ 2 μ →L[ℂ] ℋ_out)
        (P₀ P₁ S_D : ℋ_out →L[ℂ] ℋ_out),
        ContinuousLinearMap.adjoint V ∘L V = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) ∧
        V ∘L A = A_out ∘L V ∧
        ContinuousLinearMap.adjoint P₀ = P₀ ∧ P₀ ∘L P₀ = P₀ ∧
        ContinuousLinearMap.adjoint P₁ = P₁ ∧ P₁ ∘L P₁ = P₁ ∧
        ContinuousLinearMap.adjoint S_D ∘L S_D = ContinuousLinearMap.id ℂ ℋ_out ∧
        S_D ∘L A_out = A_out ∘L S_D ∧
        ‖((1 / 2 : ℂ) • (P₀ (V (thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t)) +
          S_D (P₁ (V (thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t)))))‖ ^ 2 = 1) →
      W_R t = 0) := by
  dsimp only
  set A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
    C₀ ∘L ContinuousLinearMap.adjoint C₀ - C₁ ∘L ContinuousLinearMap.adjoint C₁
  set W_C : ℂ → ℂ := fun z =>
    thermalExpectationStrip k ψ₀ a hk_meas hk_nonneg hψ₀_exp A z -
    thermalExpectationStrip k ψ₁ a hk_meas hk_nonneg hψ₁_exp A z
  set W_R : ℝ → ℝ := fun t => (W_C (t : ℂ)).re
  obtain ⟨hdiff₀, han₀⟩ := thermal_expectation_holomorphic_strip hk_meas hk_nonneg hψ₀_exp A
  obtain ⟨hdiff₁, han₁⟩ := thermal_expectation_holomorphic_strip hk_meas hk_nonneg hψ₁_exp A
  have hdiffW : DifferentiableOn ℂ W_C (thermalStrip a) := hdiff₀.sub hdiff₁
  have hanW_C : AnalyticOnNhd ℂ W_C (thermalStrip a) := han₀.sub han₁
  have hanW_R : AnalyticOnNhd ℝ W_R Set.univ := by
    intro t _
    have hAtC : AnalyticAt ℂ W_C (t : ℂ) := hanW_C (t : ℂ) (real_mem_thermalStrip ha t)
    have hAtR : AnalyticAt ℝ W_C (t : ℂ) := hAtC.restrictScalars
    have hreC : AnalyticAt ℝ (fun z : ℂ => Complex.reCLM (W_C z)) (t : ℂ) :=
      (Complex.reCLM.analyticAt (W_C (t : ℂ))).comp hAtR
    exact hreC.comp (Complex.ofRealCLM.analyticAt t)
  obtain ⟨hAsa, _, _, hinit⟩ :=
    thermal_body_witness_initial_value_two C₀ C₁ hC₀ hC₁ hC₀₁ Ω₀ hΩ₀
  have hreal (t : ℝ) :
      W_C (t : ℂ) =
        ⟪thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t,
          A (thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t)⟫ -
        ⟪thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t,
          A (thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t)⟫ ∧
      (W_C (t : ℂ)).im = 0 := by
    have heq : W_C (t : ℂ) =
        ⟪thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t,
          A (thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t)⟫ -
        ⟪thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t,
          A (thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t)⟫ := by
      dsimp only [W_C]
      rw [thermal_expectation_real_eq ha hk_meas hk_nonneg hψ₀_exp A E₀ t,
          thermal_expectation_real_eq ha hk_meas hk_nonneg hψ₁_exp A E₀ t]
    refine ⟨heq, ?_⟩
    rw [heq, Complex.sub_im, selfAdjoint_expectation_im_zero A hAsa _,
        selfAdjoint_expectation_im_zero A hAsa _, sub_self]
  have hW0 : W_R 0 = 2 := by
    have h0 := (hreal 0).1
    rw [thermal_realEvol_zero ha hk_meas hk_nonneg hψ₀_exp hψ₀_mem E₀,
        thermal_realEvol_zero ha hk_meas hk_nonneg hψ₁_exp hψ₁_mem E₀,
        hψ₀_eq, hψ₁_eq, hinit] at h0
    change (W_C ((0 : ℝ) : ℂ)).re = 2
    rw [h0]
    norm_num
  obtain ⟨hiso, hfin⟩ :=
    real_analytic_zeros_locally_finite hanW_R (t_nz := 0) (by rw [hW0]; norm_num)
  refine ⟨hdiffW, hanW_R, hW0, hreal, hiso, hfin, ?_⟩
  rintro t ⟨ℋ_out, _, _, _, A_out, V, P₀, P₁, S_D, hV_iso, hV_comm,
    hP₀_sa, hP₀_idem, hP₁_sa, hP₁_idem, hS_iso, hS_comm, hBell⟩
  have hnorm₀ : ‖thermalRealEvol E₀ k ψ₀ a hk_meas hk_nonneg hψ₀_exp t‖ = 1 := by
    rw [thermal_realEvol_norm ha hk_meas hk_nonneg hψ₀_exp hψ₀_mem E₀ t, hψ₀_eq]
    exact (isometry_norm_eq C₀ hC₀ Ω₀).trans hΩ₀
  have hnorm₁ : ‖thermalRealEvol E₀ k ψ₁ a hk_meas hk_nonneg hψ₁_exp t‖ = 1 := by
    rw [thermal_realEvol_norm ha hk_meas hk_nonneg hψ₁_exp hψ₁_mem E₀ t, hψ₁_eq]
    exact (isometry_norm_eq C₁ hC₁ Ω₀).trans hΩ₀
  have h0 : W_C (t : ℂ) = 0 := by
    rw [(hreal t).1]
    exact thermal_exact_bell_recovery_forces_witness_zero A A_out V hV_iso hV_comm
      P₀ P₁ hP₀_sa hP₀_idem hP₁_sa hP₁_idem S_D hS_iso hS_comm _ _ hnorm₀ hnorm₁ hBell
  change (W_C (t : ℂ)).re = 0
  rw [h0]
  rfl

#print axioms thermal_exp_taylor_bound
#print axioms thermal_quad_exp_decay_bound
#print axioms thermal_lin_exp_decay_bound
#print axioms thermal_stripEvol_memLp
#print axioms thermal_stripEvol_hasDerivAt
#print axioms thermal_expectation_holomorphic_strip
#print axioms thermal_expectation_real_eq
#print axioms thermal_realEvol_norm
#print axioms thermal_body_witness_initial_value_two
#print axioms thermal_exact_recovery_forces_witness_zero_hilbert
#print axioms thermal_exact_bell_recovery_forces_witness_zero
#print axioms thermal_exact_coherent_recovery_forces_witness_zero_bipartite
#print axioms real_analytic_zeros_locally_finite
#print axioms thermal_analytic_witness_locally_finite_zeros

end SixBirdsBH.Access.ThermalAnalyticWitness
